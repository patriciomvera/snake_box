import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s37397 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 1044942872669356068) (lf 57349)) (node (lf 1466531) (lf 918836589504331834) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 8855301945472603127860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 15571083368) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13490004103) (lf 3457353) (lf 945863679390810154) (lf 13490004103)) (node (lf 64324987412517) (lf 1135039060579942512) (lf 64324987412517) (lf 64324987412517)) (node (lf 134155184144532) (lf 9298167929425630068808) (lf 134155184144532) (lf 134155184144532)) (node (lf 68727329300533) (lf 7305739390291907379208) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12013756563) (lf 3178869) (lf 108863999754296) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 7600896313666168111132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890977949) (lf 1564684) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284712) (lf 1098979471933243404) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 1080971123422527516) (lf 13556711498) (lf 14698111123)) (node (lf 47834058006599) (lf 138550679928886) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 1826858) (lf 7047258181) (lf 7047258181)) (node (lf 2105473) (lf 8560172037099036901396) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597575) (lf 3309867) (lf 720932) (lf 1597575)) (node (lf 1035923583015338118) (lf 1135012670153392192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758972100) (lf 8265123228703135580212) (lf 13758972100) (lf 13758972100)) (node (lf 7449927727) (lf 1099000919389798492) (lf 7449927727) (lf 7449927727))) (node (node (lf 42333143965709) (lf 3277139) (lf 7453313365971596410930) (lf 42333143965709)) (node (lf 12416622741) (lf 119856431841296) (lf 12416622741) (lf 12416622741)) (node (lf 1108007568553951382) (lf 9298167931624653324364) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 127552476479496) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312403) (lf 3441021) (lf 101162318233656) (lf 10537312403)) (node (lf 1581213) (lf 7896125283639350624284) (lf 1581213) (lf 1581213)) (node (lf 9298167940976811278492) (lf 9932890132) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980598971) (lf 14093533196) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805813397) (lf 13422362691) (lf 134154512400466) (lf 10805813397)) (node (lf 8486430125394151096454) (lf 136352327729216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927751) (lf 1004410481391730744) (lf 7449927751) (lf 7449927751)) (node (lf 17249018081) (lf 127553281785876) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3506487) (lf 134148204101668) (lf 4630814725)) (node (lf 1071961176664227982) (lf 1080976071694614604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978770998018190) (lf 7896107289032050409536) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200723052) (lf 81372987424776) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892722831) (lf 3318163) (lf 7748524321546269409330) (lf 13892722831)) (node (lf 135802102669491) (lf 7896125277042280857616) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 9150666047623862812768) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 9932275724) (lf 16712130743) (lf 16712130743))) (node (node (lf 1499287) (lf 810737552788455440) (lf 13154058308) (lf 1499287)) (node (lf 1441222253865320504) (lf 9150666010240467468316) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 12987084341976450662432) (lf 122609103093796) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 14020088513050675347548) (lf 882786895388770324) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1564833) (lf 16912449571) (lf 127550597431384) (lf 1564833)) (node (lf 12101532535098123517960) (lf 138552156323916) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66527500755017) (lf 14966882372) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 101158828195876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 127554489745446) (lf 11208351879)) (node (lf 92487031319405306755432466) (lf 1117010366271782998) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 8043699260418551283784) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 1098953083654012936) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715081) (lf 3309929) (lf 990889780731117618) (lf 10805715081)) (node (lf 11511308769138242404404) (lf 123155772080156) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 53332555817037) (lf 1004413776705437704) (lf 53332555817037) (lf 53332555817037)) (node (lf 66528305946681) (lf 344076) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101165808402580) (lf 13087506460) (lf 111063962566726) (lf 101165808402580)) (node (lf 1728707) (lf 112162266251316) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1004411579695415334) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 6789203541226405904404) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 1008905283517022260) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 138553498501216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803273) (lf 14966931530) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457297) (lf 97863783039012) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 13288128548) (lf 155655)) (node (lf 10773348927598900822020) (lf 981886984287633466) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336231399437) (lf 8043681235024925491252) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792429645) (lf 1826924) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 900799099506311300) (lf 3260747) (lf 13556596778) (lf 900799099506311300)) (node (lf 64325255864341) (lf 7379400270195359711248) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587159) (lf 8265069198701746569292) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724918087124272316468) (lf 9002839845076273135624) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1220629) (lf 3342709) (lf 7748542339243313807416) (lf 1220629)) (node (lf 16845856923) (lf 7379562406379015110684) (lf 16845856923) (lf 16845856923)) (node (lf 139103053766861) (lf 14965997580) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153058410315186360) (lf 945863679390810124) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 11678277678) (lf 134153975529546) (lf 8043618171440365453450)) (node (lf 47834057990151) (lf 113262180548666) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 134155384815658) (lf 7315693605) (lf 7315693605)) (node (lf 8658067521) (lf 108861583835156) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3457327) (lf 16375513124) (lf 1597587)) (node (lf 58827831894059) (lf 981894680869027912) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 9298167918430513791028) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 666607512983797768) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797112474035109892) (lf 3424599) (lf 8560118010396182773810) (lf 9887797112474035109892)) (node (lf 1499191) (lf 138548129792016) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 9150593980134220103758) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 990866690986934280) (lf 2023543) (lf 2023543))) (node (node (lf 1286293) (lf 3383707) (lf 7453376426261984362564) (lf 1286293)) (node (lf 2072733) (lf 9298077833243826683932) (lf 2072733) (lf 2072733)) (node (lf 778327) (lf 1004423673115541524) (lf 778327) (lf 778327)) (node (lf 16846250171) (lf 884748) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 14362632278) (lf 16375513176) (lf 270363)) (node (lf 48933166964805) (lf 117661166649416) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 12819300408) (lf 16040927463) (lf 16040927463)) (node (lf 17248821441) (lf 1044916484390453268) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1105927) (lf 3277113) (lf 97867675353126) (lf 1105927)) (node (lf 1581201) (lf 1135019267223158860) (lf 1581201) (lf 1581201)) (node (lf 50033618214931) (lf 9150485886046581620800) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952553) (lf 9002677715489687502856) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706439) (lf 3473761) (lf 7748542335944778924082) (lf 13892706439)) (node (lf 135801968418983) (lf 9150503874056812068880) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 14965792804) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781943) (lf 101158828146700) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 900809545336029200) (lf 134153572876356) (lf 12282159239)) (node (lf 17248559289) (lf 100067235512366) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564941984) (lf 1826852) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050869) (lf 81369766330388) (lf 17249050869) (lf 17249050869))) (node (node (lf 1564827) (lf 878300895061114926) (lf 1564827) (lf 1564827)) (node (lf 128106595131529) (lf 138552290541646) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820872) (lf 1044942878508122180) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227913) (lf 344100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 9003056034351061729318) (lf 13356032135)) (node (lf 102816619585683) (lf 1008926176385433690) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443400389) (lf 8043708267617806041160) (lf 16443400389) (lf 16443400389)) (node (lf 16577880243) (lf 9127149576) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 3244397) (lf 9003056040948131495986) (lf 1812111379)) (node (lf 12416639157) (lf 6641611578635998052380) (lf 12416639157) (lf 12416639157)) (node (lf 51133398229021) (lf 122604674023432) (lf 51133398229021) (lf 51133398229021)) (node (lf 113643749955258445950943288) (lf 891810587452260364) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1269787) (lf 837759151358033948) (lf 13288276038) (lf 1269787)) (node (lf 11953940561512800755778) (lf 123157382692916) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925351) (lf 122606687289382) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 97866467393556) (lf 2105535) (lf 2105535))) (node (node (lf 15100813469) (lf 1135006073083625524) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455051) (lf 6862999539014284247086) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117020816129425608) (lf 122609103372362) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195157) (lf 945857082320945188) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1044943972181000228) (lf 1106053)) (node (lf 56628540203047) (lf 1135014320964337722) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468997) (lf 7896125296833490157620) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 122609640079442) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 2885902347) (lf 3359055) (lf 15570108458) (lf 2885902347)) (node (lf 11363716797751741530132) (lf 98965710602256) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 47834326425623) (lf 9150548943038434689100) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114419) (lf 882780301003620360) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243008891726479364) (lf 3449251) (lf 115461069619256) (lf 1243008891726479364)) (node (lf 1581243) (lf 7527172387765978988572) (lf 1581243) (lf 1581243)) (node (lf 16980386013) (lf 122605478903828) (lf 16980386013) (lf 16980386013)) (node (lf 8389615707) (lf 909835981346619404) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069837) (lf 12215148598) (lf 111057922883658) (lf 51129237069837)) (node (lf 118211393167559) (lf 136351925076026) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 11946156082) (lf 16443580645) (lf 16443580645)) (node (lf 8657969249) (lf 9002902902068126203924) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3195187) (lf 120952453791780) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 1135017068199903304) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322848423038629232654) (lf 8043708257722201391158) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911055) (lf 882780298318807048) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973575) (lf 3277145) (lf 107764085456946) (lf 1140973575)) (node (lf 65424767508503) (lf 8264952072126085890064) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549304248486510664) (lf 9298140915524447191126) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 7986896983) (lf 1044909887589253128) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537312389) (lf 3539327) (lf 891820485607211076) (lf 10537312389)) (node (lf 516151) (lf 9150548916650155622428) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 122606686879780) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 7248478220) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 15033720928) (lf 15570141288) (lf 221199)) (node (lf 48933166964745) (lf 136352864600136) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1044940129259290680) (lf 16040911047) (lf 16040911047)) (node (lf 3195139) (lf 1044916484659019796) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 107763280150566) (lf 4764803079)) (node (lf 131954281660560) (lf 1008919577168183374) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512451469747699730) (lf 8855355995265201438784) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255348851) (lf 828737101985251336) (lf 8255348851) (lf 8255348851))) (node (node (lf 9346855575561) (lf 3162467) (lf 11946098738) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 100066027552796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 1004384089891045384) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528440393833) (lf 294924) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416376981) (lf 963877532305375248) (lf 990899676335767620) (lf 12416376981)) (node (lf 1597507) (lf 123156980039726) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 122610311200804) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 91269397528596) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 900827139937992756) (lf 1826967) (lf 1826967)) (node (lf 127556839325832) (lf 136353804124246) (lf 127556839325832) (lf 127556839325832)) (node (lf 13282196226605860044872) (lf 13289119814) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178765) (lf 828760191729549348) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133315338245) (lf 3342661) (lf 891813885987192874) (lf 40133315338245)) (node (lf 8929043885775664726162) (lf 1135026965952036954) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832672917) (lf 9150548940839411433544) (lf 14832672917) (lf 14832672917)) (node (lf 9224480056519836713138) (lf 7231925392399170682888) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 3285391) (lf 107764488110136) (lf 5570256915)) (node (lf 16711622839) (lf 7527082315773431414812) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 1098983321566609416) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955257345633878072) (lf 882806686598234124) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959644179) (lf 918841536836894748) (lf 134153707094086) (lf 3959644179)) (node (lf 11953940561512599404548) (lf 102266795671606) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 122607492284458) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 801722104780570644) (lf 2056383) (lf 2056383))) (node (node (lf 15100813457) (lf 963870386754863158) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 8043600166933097791534) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976939) (lf 14093639762) (lf 7449976939) (lf 7449976939)) (node (lf 3375389) (lf 101162317971492) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 945866977925742628) (lf 1597573)) (node (lf 100617059360903) (lf 927847087293972544) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124504285601153092) (lf 9298077846437966217268) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584211051) (lf 122610311200856) (lf 7584211051) (lf 7584211051))) (node (node (lf 111061010333835) (lf 3490127) (lf 134148203937834) (lf 111061010333835)) (node (lf 134702591025331) (lf 109960827043856) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 9150566957436944203852) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 9002902895471056437256) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243022086335799300) (lf 3219847) (lf 12348915768) (lf 1243022086335799300)) (node (lf 1532061) (lf 8265042150715703230492) (lf 1532061) (lf 1532061)) (node (lf 139103322218653) (lf 1004410478975811604) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255135803) (lf 13556596748) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478164982626875818004) (lf 12885450816) (lf 14093582418) (lf 10478164982626875818004)) (node (lf 118210990497927) (lf 117660629778496) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 1004423675128807474) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 909808495837659156) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 1044956066809085988) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 963882483530252364) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 113813078204559) (lf 7527172404258653405242) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 666607514057605128) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 3539291) (lf 882803390747803698) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 7527172381168909221904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 9298167939321234718810) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986667575) (lf 801722100888010764) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659591) (lf 112161125400643) (lf 909834882774548548) (lf 5838659591)) (node (lf 1564855) (lf 9150566931048665137180) (lf 1564855) (lf 1564855)) (node (lf 53332555800609) (lf 122607492284452) (lf 53332555800609) (lf 53332555800609)) (node (lf 114852675792889672658419804) (lf 134148204101644) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664369572614215221262) (lf 16107462768) (lf 1044950569250914386) (lf 86441664369572614215221262)) (node (lf 57729259970569) (lf 119860458373196) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1004413780731969604) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 891803990382395428) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 108862791794726) (lf 9597689991)) (node (lf 32439150206995) (lf 981902379597906006) (lf 32439150206995) (lf 32439150206995)) (node (lf 14430134419) (lf 8855446067257749012544) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 74772696563720) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971784716) (lf 3178857) (lf 134152364916786) (lf 1224996691971784716)) (node (lf 66524279136309) (lf 112160655638556) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 860285394489851912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440164409) (lf 127550328438796) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12416360585) (lf 1134996725959720976) (lf 990899677409542212) (lf 12416360585)) (node (lf 680003) (lf 100067638165556) (lf 680003) (lf 680003)) (node (lf 942187) (lf 134155384815652) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 891794094777778196) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 927848737702264884) (lf 2214830097) (lf 2214830097)) (node (lf 58829979623499) (lf 136354072559706) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835915977) (lf 1004423676470984774) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293453) (lf 11945787428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188989884648439812) (lf 3260743) (lf 1044936275599491114) (lf 1188989884648439812)) (node (lf 31339638579237) (lf 1135030262339436640) (lf 31339638579237) (lf 31339638579237)) (node (lf 120960373522580) (lf 9150566955237920948296) (lf 120960373522580) (lf 120960373522580)) (node (lf 68727329415221) (lf 8560090965708674318344) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013707411) (lf 3457393) (lf 8560172056890246201400) (lf 12013707411)) (node (lf 1116998273120780468) (lf 8264952078723155656732) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12839492372788972978204) (lf 122607492284428) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 141303956283625) (lf 945857082320945164) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361555) (lf 981891931620196380) (lf 1098987168514900038) (lf 10537361555)) (node (lf 15369609413) (lf 117659958689846) (lf 15369609413) (lf 15369609413)) (node (lf 8929278100447367282850) (lf 122609103093802) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 7305793440084505690132) (lf 1958111) (lf 1958111))) (node (node (lf 319523) (lf 1008913531129298998) (lf 319523) (lf 319523)) (node (lf 8634058124478226456770) (lf 7379562419573154644020) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7181262891) (lf 14765514844) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 13153894436) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 107759387836452) (lf 90117)) (node (lf 1315079680977813508) (lf 918841538850160698) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1679437) (lf 9298023803242437673012) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 884799) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731907717) (lf 3162443) (lf 107759387836458) (lf 9731907717)) (node (lf 64324987412501) (lf 1135043458626453624) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 9150666034429723279432) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681444) (lf 101164197019656) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161240211) (lf 3228021) (lf 891813887195267128) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 7896044218846057807900) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832853197) (lf 778252) (lf 14832853197) (lf 14832853197)) (node (lf 9445854497302812360888) (lf 891820483057057804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627467) (lf 1116999920441557020) (lf 120959835799626) (lf 12550627467)) (node (lf 56630687899719) (lf 105565599039546) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258149) (lf 14965997610) (lf 7047258149) (lf 7047258149)) (node (lf 8658067577) (lf 882786898073387028) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1204363) (lf 3326251) (lf 14764703780) (lf 1204363)) (node (lf 1035927981061849222) (lf 918844286085726280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14765629642) (lf 8855419039062914973748) (lf 14765629642) (lf 14765629642)) (node (lf 7449731119) (lf 127556167499880) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887580933094851559428) (lf 3293523) (lf 101167015591986) (lf 9887580933094851559428)) (node (lf 16443187381) (lf 123154966773776) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568553853078) (lf 9298239989218691383372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549813) (lf 9127690248) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 3506557) (lf 1098979471933505592) (lf 12147925139)) (node (lf 2072769) (lf 8043699236229295472668) (lf 2072769) (lf 2072769)) (node (lf 1826911) (lf 14966489108) (lf 1826911) (lf 1826911)) (node (lf 16846315739) (lf 720908) (lf 16846315739) (lf 16846315739))) (node (node (lf 14832378013) (lf 13423370312) (lf 14764703832) (lf 14832378013)) (node (lf 8486466154191170060422) (lf 138551351017536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 891817741928415288) (lf 7986798663) (lf 7986798663)) (node (lf 17249018049) (lf 9932996628) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 882796790993469478) (lf 10000343173)) (node (lf 1581231) (lf 1080976073842098252) (lf 1581231) (lf 1581231)) (node (lf 8781650092016033906830) (lf 8043681241621995257920) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723048) (lf 666607517547266056) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222795) (lf 3375457) (lf 891810588660383794) (lf 11745222795)) (node (lf 101717107859607) (lf 8043699229632225706000) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 9298240000213807661152) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 945837291111350284) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 878300893047848976) (lf 120959433146436) (lf 1761431)) (node (lf 11806492703664705568800) (lf 9298239962830412316700) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 140752589668572) (lf 516132) (lf 140752589668572) (lf 140752589668572)) (node (lf 14020102025498824900700) (lf 891794094777729044) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1826977) (lf 16912769148) (lf 1099005860212703320) (lf 1826977)) (node (lf 128106595147973) (lf 117661569302606) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642341) (lf 1004418178778546244) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490055) (lf 107756703268900) (lf 3490055) (lf 3490055)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 11140956198) (lf 13355835527)) (node (lf 92487031319406406267060242) (lf 1117010368419266646) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14832787653) (lf 8265060189303468556360) (lf 14832787653) (lf 14832787653)) (node (lf 16443662547) (lf 91268592222216) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170760) (lf 3342697) (lf 1044932977064869938) (lf 87970662170760)) (node (lf 11511308769138242404404) (lf 131951865233436) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 68725987057755) (lf 12818907144) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926621024345) (lf 134148203560972) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 101165137297544) (lf 810737553593761820) (lf 909835983628353606) (lf 101165137297544)) (node (lf 1613893) (lf 113261777895476) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 12819152934) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 7231925398996240449556) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 1008913530995081268) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233316286277107722) (lf 136355548954736) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9150666052579048063176) (lf 1004418179181199434) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490065) (lf 882806686598234148) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 945864778902454308) (lf 548871)) (node (lf 10773348927598900822020) (lf 1080966176089964602) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625469003) (lf 8265042163909842763828) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 16376127604) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1138699) (lf 3293515) (lf 14093533226) (lf 1138699)) (node (lf 64324987297813) (lf 7895909104260166680592) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 8855365009061525962828) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798452) (lf 7305793433487435923464) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004465171) (lf 3252619) (lf 909828285704781880) (lf 29139004465171)) (node (lf 138001260109979) (lf 7527136358968959959068) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733389981) (lf 127556167467020) (lf 121510733389981) (lf 121510733389981)) (node (lf 1153058410180968632) (lf 990899676335603724) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1286173) (lf 12080021539) (lf 945866979670638666) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 119859250413626) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564549) (lf 1004410480989077554) (lf 7852564549) (lf 7852564549)) (node (lf 8658034801) (lf 7748524305053594992660) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 990907372917112868) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 1008916278633300040) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 61028197556295) (lf 9298239976024551850036) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 74769206706184) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797112474236461060) (lf 3473751) (lf 828760195219259442) (lf 9887797112474236461060)) (node (lf 31339772796967) (lf 7084360451406527102992) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882121) (lf 9298167932724164952142) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147507) (lf 1044909887320686600) (lf 8121147507) (lf 8121147507))) (node (node (lf 12147925125) (lf 3408255) (lf 108864805060676) (lf 12147925125)) (node (lf 1135012671697354908) (lf 9150512887853136592924) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 778319) (lf 1044940126843371540) (lf 778319) (lf 778319)) (node (lf 16846119099) (lf 16375513100) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 14362894422) (lf 127558113624156) (lf 270359)) (node (lf 57729259987013) (lf 119860189937736) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 14966784056) (lf 16577798375) (lf 16577798375)) (node (lf 9482761497348356702400) (lf 81371108933652) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1006706695) (lf 3309881) (lf 7231952430489609371686) (lf 1006706695)) (node (lf 1974465) (lf 1135019264605519939) (lf 1974465) (lf 1974465)) (node (lf 63227757748243) (lf 7896125303430559924288) (lf 63227757748243) (lf 63227757748243)) (node (lf 140753663541480) (lf 747672307484622856) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892968591) (lf 3490145) (lf 909824987169898546) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 9298122862643030704144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 122607492390962) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577650871) (lf 107756703219724) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 918841536031588368) (lf 945863679793578052) (lf 14429642887)) (node (lf 1581217) (lf 102266258800686) (lf 1581217) (lf 1581217)) (node (lf 140752589668512) (lf 115461539381284) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050845) (lf 1044916484390027284) (lf 17249050845) (lf 17249050845))) (node (node (lf 1826971) (lf 918841538044854318) (lf 1826971) (lf 1826971)) (node (lf 127556839325892) (lf 119861129461846) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282196226605860044900) (lf 122608700719172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260681) (lf 115454224187428) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 11945787434) (lf 7305658333200028598407)) (node (lf 133603213631667) (lf 1080983768276009050) (lf 133603213631667) (lf 133603213631667)) (node (lf 14161584277) (lf 9150512912042392404040) (lf 14161584277) (lf 14161584277)) (node (lf 16846315731) (lf 74772696612872) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 3260781) (lf 1098976173398786098) (lf 3422724115)) (node (lf 136901614297269) (lf 6862972507520915324956) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605853) (lf 1004423672310235144) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950812216) (lf 11945787404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1946378259) (lf 864780749122306076) (lf 120959567364166) (lf 1946378259)) (node (lf 11953832472922519257092) (lf 131953475846196) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 1004423674323501094) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 7748434233061047418900) (lf 2056439) (lf 2056439))) (node (node (lf 1319057) (lf 1135014320561684532) (lf 1319057) (lf 1319057)) (node (lf 129207314784459) (lf 7084360467899201519662) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465800) (lf 1099000918181838922) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277077) (lf 101160975794212) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 108858899480612) (lf 1138821)) (node (lf 10847144912193109418018) (lf 900825489529700416) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132458639373) (lf 8043699249423435006004) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 1004423677276291154) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5033517067) (lf 3408207) (lf 884778) (lf 5033517067)) (node (lf 11363716797751741415444) (lf 100065222246416) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 103367511432038939215151126) (lf 9298122895628379537484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641320629) (lf 9002893888271801679880) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1243022086335799314) (lf 3473785) (lf 12348751928) (lf 1243022086335799314)) (node (lf 12953542813) (lf 7600959364060951412764) (lf 12953542813) (lf 12953542813)) (node (lf 15101304989) (lf 1004393986301149204) (lf 15101304989) (lf 15101304989)) (node (lf 8389615675) (lf 13288128524) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521685) (lf 12483584058) (lf 1098989367538155594) (lf 51129505521685)) (node (lf 127007486189767) (lf 109964048269376) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 14966734898) (lf 15638241477) (lf 15638241477)) (node (lf 8657969217) (lf 111060607123476) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 127550328864804) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1135017070347386952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12322920488879339945998) (lf 8043744286519220420662) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 9126903816) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3359067) (lf 7748515314347014651954) (lf 3154255887)) (node (lf 65424633258023) (lf 7379562399781945344016) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 9298167937122211463254) (lf 1794139) (lf 1794139)) (node (lf 7986896951) (lf 9003056017858387312648) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147990677) (lf 1335363) (lf 9002902928456405270596) (lf 12147990677)) (node (lf 516143) (lf 9298122869240100470812) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 12818137124) (lf 1827023) (lf 1827023)) (node (lf 68727732019293) (lf 134148203937804) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 188431) (lf 15033172035) (lf 134155988795496) (lf 188431)) (node (lf 57729259986953) (lf 138551887888456) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 105015709368376) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 9003056024455457079316) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3506491) (lf 882796792335859750) (lf 2617434119)) (node (lf 1466419) (lf 1080977171206242382) (lf 1466419) (lf 1466419)) (node (lf 12470512453668770955282) (lf 9150503900445091135552) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679251) (lf 882780298319003656) (lf 7852679251) (lf 7852679251))) (node (node (lf 18143082815497) (lf 3195235) (lf 120958225186866) (lf 18143082815497)) (node (lf 9076653868811560468630) (lf 102265050841116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 105012487553032) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528440393817) (lf 115454224138252) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12416376969) (lf 981874338628845584) (lf 1044942872669519940) (lf 12416376969)) (node (lf 565315) (lf 131953073193006) (lf 565315) (lf 565315)) (node (lf 876647) (lf 127556167467044) (lf 876647) (lf 876647)) (node (lf 1056887) (lf 747678907909849108) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 918833285130780707) (lf 1564815) (lf 1564815)) (node (lf 127556839309448) (lf 138552827412566) (lf 127556839309448) (lf 127556839309448)) (node (lf 13282196226605860028488) (lf 14966898758) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195149) (lf 882803388063301668) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188959098322862084) (lf 3162439) (lf 12348489770) (lf 1188959098322862084)) (node (lf 8929061900174174208146) (lf 1080987066810892384) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443482261) (lf 9298122893429356281928) (lf 16443482261) (lf 16443482261)) (node (lf 2007157) (lf 7305712368694143107080) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 3375473) (lf 7748515317645549535288) (lf 5570453523)) (node (lf 12953526453) (lf 7600869292068403839004) (lf 12953526453) (lf 12953526453)) (node (lf 68725718491165) (lf 1099000913752653832) (lf 68725718491165) (lf 68725718491165)) (node (lf 136905775554793) (lf 891813885987192844) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107127827) (lf 927831143905607708) (lf 945864780647383110) (lf 6107127827)) (node (lf 13758963909) (lf 105565330604086) (lf 13758963909) (lf 13758963909)) (node (lf 1925283) (lf 105015708942378) (lf 1925283) (lf 1925283)) (node (lf 2023663) (lf 101165002326036) (lf 2023663) (lf 2023663))) (node (node (lf 15101075617) (lf 963877534855512118) (lf 15101075617) (lf 15101075617)) (node (lf 120410416439435) (lf 8043618181331607306286) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255283307) (lf 14966997074) (lf 8255283307) (lf 8255283307)) (node (lf 3391773) (lf 1098979471933243428) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 111057922768932) (lf 1138823)) (node (lf 127005875364007) (lf 981890282822516800) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 8043708256622689763380) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211047) (lf 14966161496) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559947) (lf 3539279) (lf 134148204101674) (lf 15944059559947)) (node (lf 12148170901) (lf 112159850332176) (lf 12148170901) (lf 12148170901)) (node (lf 135804116066455) (lf 9298140910026889052236) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114405) (lf 115457848393736) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312403) (lf 3375485) (lf 134152767569976) (lf 10537312403)) (node (lf 2072763) (lf 8855337961075482624028) (lf 2072763) (lf 2072763)) (node (lf 16980353229) (lf 1004411578487455764) (lf 16980353229) (lf 16980353229)) (node (lf 16980599027) (lf 945866977925742604) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164982626875817996) (lf 13087801408) (lf 120960372670546) (lf 10478164982626875817996)) (node (lf 127008023109831) (lf 119859653066816) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 1044940128856637490) (lf 7449944167) (lf 7449944167)) (node (lf 17249050849) (lf 115458653700116) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 120953527566372) (lf 4630618117)) (node (lf 11745419407) (lf 981896879892283468) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998051014) (lf 8265060181606887161914) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 6567707497755597504520) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956875) (lf 3178845) (lf 9002893911361545863218) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 8043681215233716191248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 9150666044325327929434) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130803) (lf 882786895388639244) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 131952334995523) (lf 8117477227315245695044) (lf 5838921751)) (node (lf 1564847) (lf 9298140883638609985564) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517664) (lf 107764957872164) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14020102025499227619436) (lf 81366679322644) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1319067) (lf 16107044931) (lf 115455969394770) (lf 1319067)) (node (lf 57730333745161) (lf 123158993305676) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 13153894463) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293443) (lf 11140382756) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 115459861659686) (lf 10134560903)) (node (lf 32439284424723) (lf 1008923975214694486) (lf 32439284424723) (lf 32439284424723)) (node (lf 16309248211) (lf 9298167925027583557696) (lf 16309248211) (lf 16309248211)) (node (lf 8255332435) (lf 990866690986508296) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224996691971784712) (lf 3211625) (lf 945853784188928050) (lf 1224996691971784712)) (node (lf 66524816023607) (lf 113260167282716) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 1004400582565707784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926621122649) (lf 7248052236) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12416458889) (lf 10469269532) (lf 1044942872938086468) (lf 12416458889)) (node (lf 1614019) (lf 102266661453876) (lf 1614019) (lf 1614019)) (node (lf 942115) (lf 1004400584578973734) (lf 942115) (lf 942115)) (node (lf 1007679) (lf 9932455956) (lf 1007679) (lf 1007679))) (node (node (lf 4362346525) (lf 963877534721294388) (lf 4362346525) (lf 4362346525)) (node (lf 50032947060747) (lf 138553095848026) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803301) (lf 122608834936902) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326221) (lf 945853783786012708) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188989885118226438) (lf 3293511) (lf 1098979471933243434) (lf 1188989885118226438)) (node (lf 31339638579221) (lf 1135030264486920288) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184259220) (lf 9298140907827865796680) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727597867109) (lf 801715507710803976) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161191059) (lf 3482023) (lf 882806689282687032) (lf 14161191059)) (node (lf 1531963) (lf 8855247889082935050268) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 122607894986764) (lf 15101305051) (lf 15101305051)) (node (lf 141303956283577) (lf 101160975794188) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 1008895937198424092) (lf 9003056051943247773766) (lf 10537361547)) (node (lf 13758931077) (lf 123157516910646) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 516138) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 107762072190996) (lf 1958079) (lf 1958079))) (node (node (lf 352291) (lf 1080963977066709046) (lf 352291) (lf 352291)) (node (lf 8043708269824413548682) (lf 7527136372163099492404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 14764728412) (lf 16040943819) (lf 16040943819)) (node (lf 3359007) (lf 945863679390810148) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 1098986069003108388) (lf 155653)) (node (lf 1315106070263537698) (lf 927843788759089210) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 51132458688581) (lf 7527172400960118521908) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930661) (lf 1564780) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13490004101) (lf 3195211) (lf 1098986069003108394) (lf 13490004101)) (node (lf 31339638464533) (lf 85771570872336) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 9298276015816687157320) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187077582389300) (lf 828737104132898824) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161436819) (lf 3277173) (lf 8560181064089500958776) (lf 14161436819)) (node (lf 12550824091) (lf 8264979100320919928860) (lf 12550824091) (lf 12550824091)) (node (lf 16980353243) (lf 1826828) (lf 16980353243) (lf 16980353243)) (node (lf 1153058410315284664) (lf 909834881834975244) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 1134996726765027356) (lf 127556905664586) (lf 14698111115)) (node (lf 47833655336967) (lf 109963645616186) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852630117) (lf 122610311200810) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 9002893894868871446548) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335435) (lf 3359023) (lf 15570108452) (lf 1335435)) (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960038027460) (lf 9298140896832749518900) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194347) (lf 1099005865245966440) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797105876965343236) (lf 3342675) (lf 7748461271151486107698) (lf 9887797105876965343236)) (node (lf 16443154581) (lf 131951059927056) (lf 16443154581) (lf 16443154581)) (node (lf 9076798001593970114710) (lf 9298276018015710412876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 134149546344456) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537312389) (lf 3539325) (lf 1044936275868319800) (lf 10537312389)) (node (lf 1482909) (lf 8265060165114212745244) (lf 1482909) (lf 1482909)) (node (lf 794719) (lf 1004418175557320724) (lf 794719) (lf 794719)) (node (lf 16846315707) (lf 14764703756) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832345237) (lf 13691543628) (lf 15570108504) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 112163608428616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798631) (lf 1004411580903374904) (lf 7986798631) (lf 7986798631)) (node (lf 17248952545) (lf 134150351650836) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3178809) (lf 6789203551122010554406) (lf 13221568645)) (node (lf 1433745) (lf 1117004870861127756) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 8265042170506912530496) (lf 1728595) (lf 1728595)) (node (lf 1657395039200706664) (lf 8559955857719852957704) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892706443) (lf 3408225) (lf 8560181060790966075442) (lf 13892706443)) (node (lf 135802102669479) (lf 8265060158517142978576) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 9298276029010826690656) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 91262015537164) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 837759150552727568) (lf 127556503011396) (lf 12282159251)) (node (lf 1441222253865320480) (lf 9298275991627431346204) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 123709958095008) (lf 1564708) (lf 123709958095008) (lf 123709958095008)) (node (lf 16980599029) (lf 9932406804) (lf 16980599029) (lf 16980599029))) (node (node (lf 1269911) (lf 16912449603) (lf 134148204101720) (lf 1269911)) (node (lf 110514274869385) (lf 123159127523406) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738633) (lf 122608700555332) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178761) (lf 108856349114404) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 134151559610406) (lf 11208417415)) (node (lf 102816619602099) (lf 1135024766928781398) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443482323) (lf 9150503904843137646664) (lf 16443482323) (lf 16443482323)) (node (lf 16443662515) (lf 9002758780282980319240) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 3178861) (lf 1098976173398622258) (lf 1204243)) (node (lf 1405189058262908980) (lf 136349911810076) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 53332555816989) (lf 14966390792) (lf 53332555816989) (lf 53332555816989)) (node (lf 66527500640313) (lf 828760191729549324) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101165808402568) (lf 878300893853155356) (lf 9002920943954426413126) (lf 101165808402568)) (node (lf 55530505183301) (lf 117659824472116) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876163) (lf 14966636582) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 7305712375291212873748) (lf 2105583) (lf 2105583))) (node (node (lf 1319069) (lf 1080962877555081268) (lf 1319069) (lf 1319069)) (node (lf 120410416455883) (lf 138554572243056) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465828) (lf 122609103208522) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522833) (lf 891813885987192868) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 108857557303332) (lf 155659)) (node (lf 1368103) (lf 1116999922454822970) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 9298059832039456702516) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408036) (lf 16375513183) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3342667) (lf 720938) (lf 2885787659)) (node (lf 11363446580124630417428) (lf 8855139796094808195088) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106488855) (lf 8043744298613848326220) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936103172250566708) (lf 107761266884616) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 29139004465157) (lf 3375481) (lf 909828287046959160) (lf 29139004465157)) (node (lf 1126004372998078618) (lf 7896071240443822080028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766813) (lf 134155384815628) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056315) (lf 107759387836428) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 12080930868) (lf 9002956974950468698186) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 123157785346106) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 1004411580500721714) (lf 7852564517) (lf 7852564517)) (node (lf 8658034785) (lf 8560181044298291658772) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3522863) (lf 115455969345572) (lf 1089541)) (node (lf 10994736881380318601250) (lf 1080973872671359048) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 43435743043599) (lf 7527136373262611120182) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 801715503818178568) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3178841) (lf 9002839868166017318962) (lf 1171471)) (node (lf 31339772796951) (lf 7527082309176361648144) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769417) (lf 8265123247394833252438) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147479) (lf 74774039166984) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220741) (lf 3473791) (lf 7748524331441874059332) (lf 1220741)) (node (lf 532543) (lf 8043744272225569259548) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 105013293449236) (lf 1843423) (lf 1843423)) (node (lf 9298289549712696230074) (lf 115455969345548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 14631067738) (lf 14764834908) (lf 270351)) (node (lf 40136939708425) (lf 123158724870216) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1004418177973239864) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 1098959680724205588) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 101166210285606) (lf 1543577607)) (node (lf 1974417) (lf 1135019269370642508) (lf 1974417) (lf 1974417)) (node (lf 12470512453668972421186) (lf 8043699256020504772672) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1990771) (lf 74769609555976) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 9002920932959310135346) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 95667980976156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 122608700391487) (lf 138003407855819) (lf 138003407855819)) (node (lf 9150697582724241866934) (lf 108856349065228) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 927831143100301328) (lf 945863681135755332) (lf 14429905047)) (node (lf 2105537) (lf 105564793733166) (lf 2105537) (lf 2105537)) (node (lf 843877) (lf 122609640030244) (lf 843877) (lf 843877)) (node (lf 16980549853) (lf 81371108507668) (lf 16980549853) (lf 16980549853))) (node (node (lf 1237135) (lf 837768497676632116) (lf 1237135) (lf 1237135)) (node (lf 110514207752328) (lf 123159664394326) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282160193960349040712) (lf 1099000917779185732) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293449) (lf 7248101412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1098976173398310954) (lf 1122313)) (node (lf 6863008549520194945170) (lf 1117012567442522202) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443400341) (lf 8043744296414825070664) (lf 16443400341) (lf 16443400341)) (node (lf 16846315699) (lf 1098953083654062088) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 3309933) (lf 7305793459875714990136) (lf 5570207763)) (node (lf 12953526455) (lf 7084360458003596869660) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057741) (lf 1044940126038065160) (lf 68725987057741) (lf 68725987057741)) (node (lf 113643491687329514818043960) (lf 97862440861708) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959660571) (lf 900809546141335580) (lf 127556637229126) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 136351522422836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 122606687453222) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 801722103438393364) (lf 2056431) (lf 2056431))) (node (node (lf 1581217) (lf 878304194132918326) (lf 1581217) (lf 1581217)) (node (lf 120410282221707) (lf 7527082325669036064814) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117024664621449416) (lf 14093533247) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3293461) (lf 990893079265738788) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1098987168514752548) (lf 1204357)) (node (lf 10847144907794593103878) (lf 918839888039215168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551661581) (lf 8265060178308352278580) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314358860) (lf 122609640243282) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624270987) (lf 3440975) (lf 16375513130) (lf 13624270987)) (node (lf 12416622771) (lf 102264245534736) (lf 12416622771) (lf 12416622771)) (node (lf 103367511432038939215052822) (lf 8265123241897275113548) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549875) (lf 108860778528776) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243022085866012676) (lf 3539321) (lf 120958627840056) (lf 1243022085866012676)) (node (lf 1532085) (lf 7896107269240841109532) (lf 1532085) (lf 1532085)) (node (lf 139103322218701) (lf 105013292908564) (lf 139103322218701) (lf 139103322218701)) (node (lf 8255332443) (lf 108858899480588) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129237020685) (lf 12885426211) (lf 990902975944425546) (lf 51129237020685)) (node (lf 113812943986823) (lf 112163071557696) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547845) (lf 1004418177570586674) (lf 16443547845) (lf 16443547845)) (node (lf 8657838145) (lf 7748542319452104507412) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 7248478244) (lf 4630585349)) (node (lf 1433647) (lf 927853684363739212) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339913230) (lf 9150566945342316298294) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 74772696367112) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 3391835) (lf 882803389405626418) (lf 5301739535)) (node (lf 65424633159703) (lf 7527136352371890192400) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 9298276023513268551766) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986798679) (lf 1098953083654602760) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 107214463729699) (lf 111063828348996) (lf 1237015)) (node (lf 1581247) (lf 8265123215508996046876) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 14965620772) (lf 1843297) (lf 1843297)) (node (lf 70926889558125) (lf 120953527566348) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 516119) (lf 15033983072) (lf 16375513196) (lf 516119)) (node (lf 57730333745221) (lf 113263388508236) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 1099000916973879352) (lf 16577781959) (lf 16577781959)) (node (lf 3227907) (lf 1098959680724369428) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 8560172046994641551398) (lf 4765048839)) (node (lf 32439284441139) (lf 1135020366734786638) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698602707) (lf 9298077853035035983936) (lf 14698602707) (lf 14698602707)) (node (lf 7852679219) (lf 891787497707962376) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035172900632860393480) (lf 3309923) (lf 127555295051826) (lf 10035172900632860393480)) (node (lf 1515577) (lf 105563585773596) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 122604673597448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440295513) (lf 5905874956) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10805747849) (lf 1008895936393117712) (lf 107759388000324) (lf 10805747849)) (node (lf 581699) (lf 136351119769646) (lf 581699) (lf 581699)) (node (lf 942183) (lf 12818677796) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 801722100888190996) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 918833285130903604) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 123159932829786) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 1004418178912763974) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244301) (lf 891810587452260388) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3211591) (lf 945857082320945194) (lf 9740205138888510980100)) (node (lf 8929061901273685835922) (lf 1117015863829921888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443285653) (lf 8265123239698251857992) (lf 16443285653) (lf 16443285653)) (node (lf 68727597867123) (lf 97865662087176) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 3408241) (lf 882806687940509752) (lf 10134659219)) (node (lf 16711622837) (lf 7896017197248293535772) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861196) (lf 14965571596) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 136905775554745) (lf 909828284765110284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107127819) (lf 963877533110681628) (lf 1044943972181147718) (lf 6107127819)) (node (lf 15369576645) (lf 109963377180726) (lf 15369576645) (lf 15369576645)) (node (lf 1990851) (lf 122608700391466) (lf 1990851) (lf 1990851)) (node (lf 2023647) (lf 828743701202665492) (lf 2023647) (lf 2023647))) (node (node (lf 1335331) (lf 981884785264377910) (lf 1335331) (lf 1335331)) (node (lf 129206509461643) (lf 8265069182209072152622) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 1564760) (lf 7315742795) (lf 7315742795)) (node (lf 3473693) (lf 891820483057057828) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1098989367538040868) (lf 1204359)) (node (lf 819750800901554310) (lf 1008911880586788928) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120960038027460) (lf 9298086853637220974644) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211023) (lf 134155384815704) (lf 7584211023) (lf 7584211023))) (node (node (lf 42332338626571) (lf 3162451) (lf 7231952437086679138354) (lf 42332338626571)) (node (lf 16443154611) (lf 113259361976336) (lf 16443154611) (lf 16443154611)) (node (lf 1108007568553951430) (lf 8855446073854818779212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641205941) (lf 9127526408) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147925139) (lf 3391869) (lf 945857082723811384) (lf 12147925139)) (node (lf 1581237) (lf 9150485866255372320796) (lf 1581237) (lf 1581237)) (node (lf 14832738461) (lf 1004413777510744084) (lf 14832738461) (lf 14832738461)) (node (lf 16980599019) (lf 990902974870536204) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361557) (lf 13422362659) (lf 127557442535506) (lf 10537361557)) (node (lf 8486466157489772093634) (lf 123158187999296) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274567) (lf 122607492759602) (lf 7047274567) (lf 7047274567)) (node (lf 17249050817) (lf 9932832788) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 127550597431332) (lf 2483200005)) (node (lf 16040452263) (lf 981896882039767116) (lf 16040452263) (lf 16040452263)) (node (lf 999912930287337614) (lf 9150503897146556252218) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926084186217) (lf 7231790284410349322248) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956871) (lf 3244381) (lf 7453376416366379712562) (lf 9731956871)) (node (lf 101717107957927) (lf 9150485859658302554128) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 9298239996915272777818) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130791) (lf 891794094777597964) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237139) (lf 734172510832263184) (lf 909834884116725828) (lf 1237139)) (node (lf 1581121) (lf 9150593952646429409308) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537184) (lf 122608700391460) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 14020102025499227619420) (lf 801722100888141844) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1319063) (lf 16644333688) (lf 1098993765584830546) (lf 1319063)) (node (lf 12101532535098123534404) (lf 131955086458956) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1908841) (lf 13154902084) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 945847186716147748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11140792358) (lf 11208302727)) (node (lf 63225878437907) (lf 1008923977362178134) (lf 63225878437907) (lf 63225878437907)) (node (lf 14698569875) (lf 9298239982621621616704) (lf 14698569875) (lf 14698569875)) (node (lf 7718199347) (lf 1044909887320260616) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971768328) (lf 3228009) (lf 945853785531105330) (lf 1224996691971768328)) (node (lf 66524816023605) (lf 117658213859356) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 1004410478170505224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077785) (lf 134148203511820) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 828750302433935496) (lf 10940022812) (lf 9003056050843736145988) (lf 828750302433935496)) (node (lf 1630403) (lf 105565196386356) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1004403883113906214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974959) (lf 945837291111530516) (lf 974959) (lf 974959))) (node (node (lf 6509830173) (lf 981883685752750132) (lf 6509830173) (lf 6509830173)) (node (lf 58829979639883) (lf 131956428636256) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789388489) (lf 1099000917913403462) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375377) (lf 97862440861732) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188989885118226436) (lf 3342663) (lf 891820483057057834) (lf 1188989885118226436)) (node (lf 64325255864371) (lf 1117024659922944112) (lf 64325255864371) (lf 64325255864371)) (node (lf 134154513055892) (lf 8855446071655795523656) (lf 134154513055892) (lf 134154513055892)) (node (lf 68727597867061) (lf 9002812823478508863496) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 3506545) (lf 9002893914660080746552) (lf 12013723795)) (node (lf 32439015923739) (lf 9297969746852769595420) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977997) (lf 122608700391436) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905641238713) (lf 1044936275599491084) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698127515) (lf 1008913529384468508) (lf 1098987168515063878) (lf 14698127515)) (node (lf 8412634141899923931268) (lf 131953610063926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1564714) (lf 7315726437) (lf 7315726437)) (node (lf 1827007) (lf 7748515297854340235284) (lf 1827007) (lf 1827007))) (node (node (lf 417827) (lf 1135014320695902262) (lf 417827) (lf 417827)) (node (lf 8634004080183119200394) (lf 7600923348458071916596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 14967079004) (lf 16846250187) (lf 16846250187)) (node (lf 3408159) (lf 107758045659172) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 909835981346619428) (lf 286725)) (node (lf 1315106069256880132) (lf 963877535123947578) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928551710789) (lf 7896107282434980642868) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 884831) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13490069641) (lf 3244363) (lf 1098987168514752554) (lf 13490069641)) (node (lf 64325255864357) (lf 6641530507245635469328) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254355) (lf 8043708269816829296716) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724936103172250681396) (lf 8560117987306438590472) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 111063023042616) (lf 7748434236364146507923)) (node (lf 16845856947) (lf 8855274910680699322396) (lf 16845856947) (lf 16845856947)) (node (lf 14832853149) (lf 122609640030220) (lf 14832853149) (lf 14832853149)) (node (lf 1121531563521933496) (lf 13153894412) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698373275) (lf 1135014318951071772) (lf 13556875338) (lf 14698373275)) (node (lf 56630687948871) (lf 112162668904506) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 14966161450) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 7453376399873705295892) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3440943) (lf 884772) (lf 1335443)) (node (lf 32438747488267) (lf 963880282359513160) (lf 32438747488267) (lf 32438747488267)) (node (lf 14765629636) (lf 8855446060660679245876) (lf 14765629636) (lf 14765629636)) (node (lf 16175194343) (lf 134155384815724) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797112474236461066) (lf 3359063) (lf 828760193877082162) (lf 9887797112474236461066)) (node (lf 1098979476296319124) (lf 136349106503696) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348809) (lf 9150548944137946316878) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040563618513076) (lf 9002956938666584981512) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147990677) (lf 3359103) (lf 1098979471933669432) (lf 12147990677)) (node (lf 2072757) (lf 9150503880653881835548) (lf 2072757) (lf 2072757)) (node (lf 778331) (lf 122605479329812) (lf 778331) (lf 778331)) (node (lf 16846250203) (lf 15570108428) (lf 16846250203) (lf 16846250203))) (node (node (lf 990879889489084564) (lf 13825761358) (lf 884824) (lf 990879889489084564)) (node (lf 1646665) (lf 113263120072776) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1004413779926663224) (lf 6912794663) (lf 6912794663)) (node (lf 17248952513) (lf 990873288056700948) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3211577) (lf 7231925408891845099558) (lf 13221666949)) (node (lf 1974447) (lf 1135019264605519907) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 8855337980866691924032) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194345) (lf 666607518889443336) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222791) (lf 3440993) (lf 9002902918560800620594) (lf 11745222791)) (node (lf 100617327796375) (lf 8855355968876922372112) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 9298276037806919712880) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 97859890610188) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 864780748316999696) (lf 13154222148) (lf 14429642899)) (node (lf 1581241) (lf 98967723868206) (lf 1581241) (lf 1581241)) (node (lf 1153045214564941984) (lf 778276) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16980599005) (lf 945837291111481364) (lf 16980599005) (lf 16980599005))) (node (node (lf 1269903) (lf 16913031292) (lf 1099005860212736104) (lf 1269903)) (node (lf 128106595147913) (lf 136353267253326) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 1004423676336767044) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211529) (lf 111055640805412) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 1098969576328855590) (lf 13355901063)) (node (lf 133602945179827) (lf 1008926174237950042) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832787605) (lf 9298077857433082495048) (lf 14832787605) (lf 14832787605)) (node (lf 16577880275) (lf 882780298319052808) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 3195245) (lf 990889781804892210) (lf 1543675923)) (node (lf 1405189058732695604) (lf 138548935098396) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 68725718605901) (lf 1004418174752014344) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643749955258445950943320) (lf 882803388063301644) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 101165808386184) (lf 878301993364799516) (lf 115462009143366) (lf 101165808386184)) (node (lf 42336097181701) (lf 119858847760436) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876131) (lf 1004418176765280294) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 7453286327881157722132) (lf 2105567) (lf 2105567))) (node (node (lf 10805813393) (lf 1080971125033140276) (lf 10805813393) (lf 10805813393)) (node (lf 129206509478091) (lf 138555109113976) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080992019110461640) (lf 1004423676739420234) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178773) (lf 12348489764) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 990900775847247908) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 1135009371618508858) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551710733) (lf 7600977391653600460852) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 16376389748) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033271307) (lf 3391821) (lf 14764703786) (lf 5033271307)) (node (lf 11363716797751741530148) (lf 9297861653864642740240) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 65426915254295) (lf 8265105227498765598796) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028083) (lf 882780299661443080) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836931262867980292) (lf 3424633) (lf 9002920936257845018680) (lf 10182836931262867980292)) (node (lf 12953542837) (lf 9150449837458353291292) (lf 12953542837) (lf 12953542837)) (node (lf 15101305037) (lf 105013292859412) (lf 15101305037) (lf 15101305037)) (node (lf 8389615731) (lf 1098986069003108364) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237069845) (lf 12080144436) (lf 990902974870650954) (lf 51129237069845)) (node (lf 98531217821732469624815622) (lf 131953878499386) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 12819251250) (lf 6778560549) (lf 6778560549)) (node (lf 8658034753) (lf 891794097328144404) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3162419) (lf 1098993765584617508) (lf 872488965)) (node (lf 10994736874783047434250) (lf 1117002669690388552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12322920488879339946054) (lf 8265060179407863906358) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943791) (lf 828737101985054728) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973579) (lf 3211609) (lf 7305793456577180106802) (lf 1140973579)) (node (lf 65424767508531) (lf 7896017190651223769104) (lf 65424767508531) (lf 65424767508531)) (node (lf 1549291054346977352) (lf 9150566962934502342742) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8121147447) (lf 1098953083654438920) (lf 8121147447) (lf 8121147447))) (node (node (lf 1482901) (lf 3506559) (lf 891820484265033796) (lf 1482901)) (node (lf 516155) (lf 8265105201110486532124) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 1099000914557960212) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 1098993765584617484) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 15033172003) (lf 134155183489116) (lf 221207)) (node (lf 57730333745223) (lf 131954818023496) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 122607895248952) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 990873289130475540) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 828753596807315494) (lf 2617319431)) (node (lf 16174817425) (lf 981897979403911246) (lf 16174817425) (lf 16174817425)) (node (lf 12470404365078690807826) (lf 8265060184905422045248) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986913395) (lf 801715503818375176) (lf 7986913395) (lf 7986913395))) (node (node (lf 1187857) (lf 3539297) (lf 115460666966066) (lf 1187857)) (node (lf 9076653869361651925142) (lf 98966515908636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 122604673400840) (lf 120410684874907) (lf 120410684874907)) (node (lf 2039929) (lf 111055640756236) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 963859940119330832) (lf 9002956971651933814852) (lf 10134659209)) (node (lf 17248559289) (lf 112161863598126) (lf 17248559289) (lf 17248559289)) (node (lf 876645) (lf 14965997604) (lf 876645) (lf 876645)) (node (lf 1153060609606975708) (lf 7231871355800711905300) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564823) (lf 864790095440904244) (lf 1564823) (lf 1564823)) (node (lf 1044945627757707400) (lf 131955757547606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282196222757368004680) (lf 1004413780866187334) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326217) (lf 134148203560996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133315338247) (lf 3293509) (lf 882806686598234154) (lf 40133315338247)) (node (lf 8929061901273753084066) (lf 1135026963804553306) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443482309) (lf 8265105225299742343240) (lf 16443482309) (lf 16443482309)) (node (lf 16309182643) (lf 6789203534629336137736) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570224147) (lf 3342701) (lf 7453367412465659838520) (lf 5570224147)) (node (lf 136902151184567) (lf 7379508363183486566428) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555702301) (lf 122604674187272) (lf 53332555702301) (lf 53332555702301)) (node (lf 113643749955258445145505848) (lf 1098976173398310924) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107144219) (lf 918823944650850332) (lf 13288439878) (lf 6107144219)) (node (lf 11953940559313576148996) (lf 138550545711156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 1099000915765919782) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 8560090972305744085012) (lf 2056415) (lf 2056415))) (node (node (lf 1843361) (lf 918841538581725238) (lf 1843361) (lf 1843361)) (node (lf 129206375243915) (lf 8264952088618760306734) (lf 129206375243915) (lf 129206375243915)) (node (lf 1925227) (lf 14094426194) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 1044936275599491108) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 13556596772) (lf 1335429)) (node (lf 10847144912192639614982) (lf 918841539252813888) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625468941) (lf 8855355988668131672116) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 1099000918718709842) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3457359) (lf 1098993765584617514) (lf 13624369291)) (node (lf 101716973740181) (lf 105562780467216) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 8855419052257054507084) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 891787498916200456) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182836931262867980292) (lf 3187075) (lf 127555697705016) (lf 10182836931262867980292)) (node (lf 16980074677) (lf 8043681221830785957916) (lf 16980074677) (lf 16980074677)) (node (lf 123709890863261) (lf 1004400583371014164) (lf 123709890863261) (lf 123709890863261)) (node (lf 8255332411) (lf 1098987168514752524) (lf 8255332411) (lf 8255332411))) (node (node (lf 10477894764999764770828) (lf 12886237248) (lf 1098989367538319434) (lf 10477894764999764770828)) (node (lf 127008023060679) (lf 113262583201856) (lf 127008023060679) (lf 127008023060679)) (node (lf 134155989721284) (lf 122607492595762) (lf 134155989721284) (lf 134155989721284)) (node (lf 17249050873) (lf 909808494495481876) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 134148203937828) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 927853686511222860) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532717255) (lf 7379562422871689527354) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 1098953083653816328) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239495) (lf 3490139) (lf 8560172053591711318066) (lf 3154239495)) (node (lf 93696104730989123407855654) (lf 8265006115321614434320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626206978123) (lf 9150593986731289870426) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986798647) (lf 81366276538380) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175955) (lf 105564055560256) (lf 7748542345840383574084) (lf 3691175955)) (node (lf 1564859) (lf 8855419025868775440412) (lf 1564859) (lf 1564859)) (node (lf 70925010313305) (lf 105015306240036) (lf 70925010313305) (lf 70925010313305)) (node (lf 68727329366109) (lf 127550597431308) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778263) (lf 16107044899) (lf 990907372917162066) (lf 778263)) (node (lf 48933166948361) (lf 117661435084876) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 1004411581708681284) (lf 16577781927) (lf 16577781927)) (node (lf 3260675) (lf 801731996492808228) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79187223900077411688054791) (lf 3350935) (lf 9002893904764476096550) (lf 79187223900077411688054791)) (node (lf 30240126951443) (lf 981902377450422358) (lf 30240126951443) (lf 30240126951443)) (node (lf 16309215443) (lf 9150566950839874437184) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 9127100424) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224988445433233416) (lf 3342691) (lf 11946262578) (lf 1224988445433233416)) (node (lf 35737953558581) (lf 109961632350236) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 1004393985495842824) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440295481) (lf 120952453365772) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416458901) (lf 1080953530431176720) (lf 1098986069003272260) (lf 12416458901)) (node (lf 614467) (lf 138550143057966) (lf 614467) (lf 614467)) (node (lf 843843) (lf 14966161444) (lf 843843) (lf 843843)) (node (lf 1007735) (lf 882786895388819476) (lf 1007735) (lf 1007735))) (node (node (lf 1318945) (lf 918841538447507508) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 131956025983066) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404873) (lf 122608834773062) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260685) (lf 909824986230177828) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205138888510980100) (lf 3227975) (lf 101160975794218) (lf 9740205138888510980100)) (node (lf 1482805) (lf 1117015865977405536) (lf 1482805) (lf 1482805)) (node (lf 134155184259268) (lf 8855419050058031251528) (lf 134155184259268) (lf 134155184259268)) (node (lf 66528306159669) (lf 801715506368626696) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10403094675) (lf 3441009) (lf 8117450199120411656248) (lf 10403094675)) (node (lf 16711688377) (lf 8043591149838238384156) (lf 16711688377) (lf 16711688377)) (node (lf 12839366271999406604316) (lf 122606686879756) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 136905775456441) (lf 12348489740) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107389979) (lf 981874339434151964) (lf 108858899628102) (lf 6107389979)) (node (lf 13490495621) (lf 112162400469046) (lf 13490495621) (lf 13490495621)) (node (lf 1990819) (lf 122608834625578) (lf 1990819) (lf 1990819)) (node (lf 2023615) (lf 8560117993903508357140) (lf 2023615) (lf 2023615))) (node (node (lf 303139) (lf 981891933365026870) (lf 303139) (lf 303139)) (node (lf 129207314768011) (lf 7896026217641687826484) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742763) (lf 1826904) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 909834881834975268) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 14093533220) (lf 1335431)) (node (lf 1035927981531652258) (lf 1080969474624847936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960038027460) (lf 8265105214304626065460) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584210991) (lf 122610311331932) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559941) (lf 3227987) (lf 7305739413381651562546) (lf 15944059559941)) (node (lf 134702322573461) (lf 117657408552976) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 9150593979034708475980) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712114357) (lf 120955406614536) (lf 16712114357) (lf 16712114357))) (node (node (lf 1220755) (lf 3416479) (lf 1044936275599753272) (lf 1220755)) (node (lf 16980123829) (lf 9298059818845317169180) (lf 16980123829) (lf 16980123829)) (node (lf 16980353181) (lf 12819005460) (lf 16980353181) (lf 16980353181)) (node (lf 16980599003) (lf 111057922768908) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345243) (lf 13423108168) (lf 14093746258) (lf 14832345243)) (node (lf 7896134315035445444742) (lf 131954281152576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274535) (lf 1099000916571226162) (lf 7047274535) (lf 7047274535)) (node (lf 17249018097) (lf 120956211920916) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 1099005860212703268) (lf 4630683653)) (node (lf 16040452239) (lf 1008918479804039244) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770998050958) (lf 7527172407557188288576) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657386792662171752) (lf 7305577260705321746440) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745239183) (lf 3277149) (lf 108863597101106) (lf 11745239183)) (node (lf 101717107957911) (lf 9298059812248247402512) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 9298276025712291807322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 909808493555515404) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237127) (lf 10939924496) (lf 115461874925636) (lf 1237127)) (node (lf 1441187619047669792) (lf 9298167905236374257692) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 12987084341976450695200) (lf 122608834625572) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14020102025499227553884) (lf 828743699055018004) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1319055) (lf 16644595832) (lf 1044956066809086040) (lf 1319055)) (node (lf 12101460469257547055112) (lf 136353133035596) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66528037642343) (lf 13154115652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326211) (lf 97859890659364) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 120957419880486) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 1080981571400237142) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 7896125307828606435400) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 74774038741000) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956873) (lf 3260777) (lf 9002956961756329164850) (lf 9731956873)) (node (lf 1405158271937331252) (lf 119857237147676) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810525) (lf 1004411577682149384) (lf 1810525) (lf 1810525)) (node (lf 66528306077753) (lf 11140382732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 87970997764232) (lf 10469531676) (lf 1098986069003436100) (lf 87970997764232)) (node (lf 1663171) (lf 109963242962996) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1004410480183771174) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 1098959680723828756) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 981891933230809140) (lf 4362346513) (lf 4362346513)) (node (lf 50033081278475) (lf 136354475212896) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835899593) (lf 13557555274) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408145) (lf 1044932977064558628) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9731907719) (lf 3424585) (lf 13153894442) (lf 9731907719)) (node (lf 29140480991253) (lf 1135039058432458864) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269451923604) (lf 9150593976835685220424) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528306044981) (lf 7231952413996934955016) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14161207443) (lf 3539313) (lf 7453376419664914595896) (lf 14161207443)) (node (lf 67623924949035) (lf 8264961085922410414108) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 122608834625548) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956185273) (lf 101162317971468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 1080953531236483100) (lf 115462277578826) (lf 12550627475)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 778282) (lf 7852597349) (lf 7852597349)) (node (lf 9445859000902036996286) (lf 882786896731209748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1368227) (lf 864793393975787578) (lf 1368227) (lf 1368227)) (node (lf 8634058123378647646346) (lf 8265006135112823734324) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 137454927306954) (lf 15570821224) (lf 137454927306954) (lf 137454927306954)) (node (lf 3473695) (lf 990899676335603748) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p37397 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7fc30a53258b221a9a991d1d5044616bc1e7532182824c7e094815ea63b00fc1b7531ba5620dba98cc0ed25d14c5e2c885e5262b15ac353531382864b940af483f922220fa988d30d0d114c3e344836f261b21bc483530b81d64ba2984c7ed120d4c1e2db85af0e054c1602e8069079d4c0e03485b907494c0606380c300550dbe1a9836ea5ff15b40108220a5fb0ce43608141059d4bee29287950a79151e2888546872f050c1cb52f983b64bde0b68198a5eb061405d81d4a5e7077446781990ff321943fc52e183c64b822a0c5250a81189e2d785e88c4b189c3128578a5e30ce40a082caa5df231c487c911121d4bb62d785e4a5d71d8c3b5874ea5d30d4c01f811525620dba973c36106b611f21cbc5310d8e0e5c25152e58a62475496c86c709454b8e0f78160a5c314943ca853d24ba0d1296fc52d03de1e6c2a352dd8bee02342ae822f11ae208e42b8822a5b74b5c96cc05d04454b5e2db85b30efd097e0fe825ea5ab07940ae52558f324952969c59d00a24b462e78079259f23843e6c8c10f994b360a082d0a3f707fc2d7821e904b47ec41247c1816608e2159c5a50cb20acc2ae82170f82235a965c7830cfa1cf2964c08d0bee028c9638f0aa2eb16042e74f3583f602341154f1d8c6618bc2bc4f0d890a12c2785c1fb011a08c22a5c7a50a953c167829153076644ba782c3b9075a45d2202cf05080a3c2c2038f34880b3c1478e84051e193c7e1dc858106dd3c762058f059e3e3c742088f04a58f47dc3e852c58ed61d8438452c38f0a1cf2960c14309414566206840922b14afe01d8370a57b06ec0e2815ea57707ec049823086e3161c1b847af882a161c2fb835303f6023401d87ae90df230443752b9837607140b252b781da00f4145921b256b484c08a47ed91821fb2959c6490c8e1dfa925c35308260654910924b256321c43f7c8570fdd4abe2b4856b0e594ab62b085630e5947562dc91d4a557187c19980b3046d23d63c287110c0e139c39f8641123a247c47a52a98f120d0a953c5250f2214fa952c5890bee07ec0469237045e4a8e8fb8804a5431954075811504be4a7e41787e6a53b499c3cb877ea5370d74299853107494a563d49294a5331bdc37f877ea52f024c117482f922e20ba94ac52d03e6152a949c1eb25230304071528f82ce451c2c591b482cf16142c3914882c7058c0de8166a51b041423042b986620ae2945c7c710d1472619691c8a51300d41b6528786ba018c06583a4a50b07ec0fe906aa5070af48ea5281a28210448d1527fa2821054791527d90b249ee4948824a4f307040e980e2a4ef231493ac91f0fe549ce0f6927182860592933c71d0e3615e2110c1ff044147560ff91d4a26b49bc8a39267226949be9378409080e3ca2937d187082a3c62936c5910d321792935c5910dfa1792934c1b101b1499e20784071e0d10fe29980cb087d4996391845b09b1498e931914708263ca2931c411082e3c1a930cf25235a10548a1525f8a4a078c8e4853f24bb2184465c8cd1195496e0a081ed05da059292cc71902ee0c0292bc3370e524956312877ea4a714b42898546a4a314bc19b872b0efd493e023837ca49b19bc0828270a477157491d8612a4970a0c924c0eb022d08262c18208a48f169c02a838ea48b081c03b9243900e1f1e48c87c68e171c843bf47078e161d8c38352418f321d3a91fc8e9101148f639b84170c250da61a98368a477239448b88d0a4731cdc345420583ee081291bc1f70072082a91ac5f50c1d48ce1a98370a46317dc307522f83ca0582916c36d0c26489e43588e9921623a240cd227103148ae472860e8f731ee4482868a8f5f08c440c87af10ce0dc2914c6cb029a0b3a913c91710cd48960ca80a89107220c48b8804a44705540a781d4a443162c01f8370a43f19b43958272a43b03b408b521b8b1a0a2c10552198d960534250521786b2194c0768452a42b045c909c80b0fd723c43f547fd837222d448f87fca42302a4907c883122e1f42906c6f30df21dfa905c71f09b14826296854a8c2b16bc16180650445184630a854f0c21481e0ab920582a207528ffc5f50816184a003c007000a47fa07ac0f701ea0752901c82f122e240221fc635087d4806299863508854746100829f23a147fe32a825e902f14cc21f47c18f82205a43dc8c110f547a68f48818a3fb1d7c321892723f724a447951f9922e220a439c7af10e53f1e2fb85f51f8d47de48b8818906320c444251ef8bee47ba8fac007000617dc11751f3828607528f8c84505c922863dc88a091b716741c648758b9e1ece3d988da90631ecc43a48139026246441851ef91ca184a8f6c7bd104147ae44191e9922e23928f3c91910254796019888b805e3b423dec7bd1115206e40989191035204648b8810903b242c40e51e38b3e173a8f0c8c90fc323ec3f051df828e052c01551dd8292051401551db827e04f401551d98e3e05f426c51d78166036a8eac06904450d161968344a3a70a5c07c827096ff474c16e82d716fd474e5d082d916e5474607c866504e144360f2814102c943be8e8910d082a43ba8e8c40f081243ea74bc3ab07720ed474b420783ee081a8e7c1ff0ad609ac11251cd80c201940ea436b86a60daa714d1cb1c5200bc0198eb69c53472c71c80391c51472e0188037007a38aa8e4c1e30685) (ReplayFast.packedGroup 6 0x23429e5c141059d4f261ea93698c3a4da29e3c0b5086a0ecc32153c581664f0e1a2937701b14f0630f93bfa6fe23fc32053bd8c0e1e14279816f0e220f5c39f939109814eee45987f0a7731cfc3fcc7f912494ede34a874ea76b13c499653b382ee13029b5d36b02bd4ec61b98420a75f06fc0e6815ea75b01741105337a66e14fa934d26903354eae2d78220a7531e241a2451983d214642a453a783de151a9d2c7a50c894e8e3d2932ea74305f426d539f8b720e8a9cec51703d215129cdc1c701c54e6628781f183e215129cbc16f09d64e5638884c0a72707a42898544a723215c491538f89be4d8a9c6c51b26c54e2e91f8612a6e307749b8538987d202629c3c3e5087d4e1647e8642a707143c2a4538187ca061c39584da8c8b143c2a1463f8c8a1d5431f537f83b64df63c98344a6f707c49045379816a0d1406d93778fc621829bac79506894dce350874e885f0f541bf842ea6e34cac93b819aa6df1f9c08a532d8f2a4cb29b6c16326d7050417c5369816a10ca9b3c5910bd14d9647c8642a6c70dcc2135361833649dc29f535f8c3a0e0421a48ff90c623fa9aec1f10a914d6e0be935983ca04a40d35357a69e15029aac1e90a914d4e9908088a6a314fc9a7c8cb11f94d3644887dca697188c11c53498b5e4b629a3c0db25ba190a3fac7e10fe94d16450886ca6870c4413953418e2212fa99fc4df0252120299ec117267700340545339839a059299bc73f266b24144625333a6564cc68f080daa65f07bc9045323a6460d0a996c34526472184465853e9047208c400532180b2016c0ea53138262048401547bb8f761ffa97ac1b911a54b9606c864125bb1f9447f52db8c521102969c58b261d4b360f2931ea57f05f40d352b783ca4c82954c6290c954a861c884a2a52f02d406d52898f0e13c429e526390aa233a930c1050cde09ca92fc73d0b0a1cfa92ac1fb25b948b61a9922ca49707fc991523d83fe4c4a91cc33925990ace0fc82b2a4370ecc96951d783fe4b6a8acc1fd25413c7e0ff92e49263161491c492f8b0a48f2496c32d24bd24ae93192608a8f14b42a349298a5e4bd2493c40f22b1247e20a92be923b00d478f49198e3a49523e0c3330f81245e19692a8922307dc95b437186a60dc2485c353251123ee01f924a91b717e494b48cd86aa236a460c03d243508260fb8208840707dc1014237866608da116c1fb045908c60fd8230846707ec119422f83f608ba45bc1df23ad14fe292853e871f0d541c742bb86620aea10bc1f9042d084e0fc8212842b07e410a4239866608e21f0c35707c10ade19882b6845707ec115420b83ee082a131c1fd04c509860fe826086870cb41a14341865a0d0219fc32d067d0db61a9836c90cb00fc1b5445186b211421c5c35507150e361aa838c889b0d64226444f86b2113a260c527098110ce29584328f8721943e1486390ca218a42ac86510a9210e4328842905b219441647e590ca1f920dcc8cd0371015e46680568fef23343fb4899919a226242bc8cd116d1f8e46687e2801f215c007480f90ae203a3edc8570fb51f3e42b87ce906b215c41a47bb91821eea3ecc8c10fb1228e46088a291f323ec47c489791f6225a440c8fb110120a647d88289073244441c48a9922222a243fc91110fd241648f891c916b247c45a488f923e223a427c91f109d234649488d08f7f24a43df48b3925222ca453c929114d22464948890909b24a4426483b925220ea478c8f1120922fe47888be916323c4458484991e2212245ec90b1179221e48588868fab242c3ea48af923222ba423c919108d200e48b88028f5b245c3d6489d922e22723afc92d0ebd235e498875e91ab24ac3af48d3925e1d7a468c9270ebd1576469855c900723442ae480191ae15723ffc8d50ab906e640081b88ff71ffc0dc47c3900606e23dfc7fb0371015e3e18056801f1efc00747bb8f76003a3dbc7b7001d1ed63da800e8f631ec400747ad8f5a003a3f9c1dd0a4a14fc462891f0fe605b40cc891d0e261cf44618929109a0a0c180c32f06010c0e1978302897f149c25f44938a52124a24ac529092910c62958430885f14ac21744358a5610d21f1c35707c5114e1ac84528a7b149429e453b8a4a14ea97dc1e325f5482e297920a8a9714b42a552d983fe4b62960c53125814a0e2dc9282a657078495353298f2a472295dc5f925754a36337928ca4430d4c91052378b1248da993c1e924a5487e100921ea4b30cbc92c524786aa491a927c35b249d49962979264a3b314348ec424186760902221c53308850df61ad837c89ab14bc26a440186be10021fdc35f07f50fe61af83f8a3a708048e9443d8a6610f221dc533087511062998440859b0ce416642d186720b42169c33905a50c3619b830c844707fc111421f83fe087a112c1ff044909b6100826c84e30804138446186c2118210ec1ff04390e8e1ae83a2894b14c425244a38a62128a250c53109410b2e19c82ca859f0ce41674275840209d2137c20104dd09ce1008272874b0d741d243a186ba0e821cec35d07390e7e1ae839e87fb0d7c1fe43ff86be0ffa24ec5310939127e298849e89bb14bc26e44d98a5e136226bc52f09ad136e29784da8a8b14b42a245438a5a150a2a4c52d0a914c0e1ae9302a5fb0bc497e52198a624862926c201249948a619c92288c2b)) (q (ReplayFast.packedGroup 6 0x55f604680a4aaf71ecc2e65579808250ec1035577806a0ecc0289575901a55ce3e68078aae317dc4015553aaa6358aab7c01106f955b62fc83e0aad737e40ca8d1eaab715fc141955aaad30e3cab3c451114221e2a0cc58328320822ab2c58d0502082aab1c52b017206e2ab0c0792abf1f1c4038206aabb2034103521381d609fc909555b8caa5502aacc8a31019555e3b881c908d211bc26c55558b7201a4112555386720cec8fd54a7811e529c05453e3a7c648caaa8d4410331553e047880d0fb202a2aa6c58300820ed4aa5d43b0415552602f83a2aa8f024c2fc83e2aa8b023c0545543895231e2aa0c6dd0d1154fea8c8204aa7b0cdc19c953b820a19bc13a5539879254de022837caa6b23a430655338e6a4bd2a98c7ed022954be08a93090d1154b6332826eaa57509c0545529811a02a2a93c5f71e1554961db836eaa471b745b65213822a484c104552187661674028838eaa2300f4a88551f808252f2a8ec5ad0745546e32e80f308a15466344951791e2202aa8ac0a90e5e062c1955513aa060be2a88c1150fd6202c105550f8caa1a22a86c58d0caa542e34495099212541e407820aaa0b073c0e0815eaa071da43bb8700aa030bd4a7fc12f02c153f619c833b29f7017410e54f98c3e1902a7bc32f0e262342a7ac7932787077c9e154f380820da4a78d3e1040d5076336941ca9df1c4c39f54ed9ee6446c1458fe6840700f410154eb814207640cd54e98d2a1a8478e547b8d5a12ac373541f8172507aa02c14302bd22ae27187110f0e0774a3d9404914f02542104897816a22ac4538897118610d43aa94c0a2eb0ed48ba54e78066163414394e580f2538e921820aa9c3013c01a807925160daaa6fc1870e561362a6ec7970d321c12a3ec78728f9536e3d08704a9b302ec05e802aa9af144c3d09354a9ab05ec0bc94d3810601fc01554d1a6ee0d0aa67c16d299b1c4c180542b83e650aaa65c6c905a553263c384e30a7d531e27083d7230553163d09208a9871e54a60543f83c250faa60c1e10a8152fe35c813b05754ee627993b891ab213c46a54bd8b1e0dbaa5dd3350e8552e62718c98a96f1abc15d54b58b8e2f72a59c5c717cd52c6a5894b3095231e42718c84a9672c542788c72a96312b42538caf09c632d2a57c711266d465635686eaa2771014493913b082a4652a56c10301fe075259dc4ed09de138459d54ab88aa1272a54d3cb02820a6c0b054a789d60f8a9ffc0c90c524ffaa44c7110f2a05dc26088b91166218c42a891b2392496413e873ca63f0794a3a931ea7d714749f594890055529631a94a3819611029c4c0c5271151ce09d9472a943213c42d549fa4fa08da9bac1e326e950e638c93b2a85b07643c280a1287117b6468942c8bd717ac2af85eca4d307643f187f724d1526e050949aa93b02d4a4dc1d9280a52668f080d8a92f04ec35c81b910820ae2a4ac11f025a00aa3fdc7fb01b1524e22a84a0a923013c10b548f83ba5012a33d4670331523644b88c8a9170b2c3628272a91305e409081a6a90f095492c548584aa0c02a3cc13b28f1520e07c826ca9030534251547f8286128aa3ec53d28f74cd439e54798a520cbc35c82550572210c46b53378f0e4cdaa38d47108aa1dac26c547786c20d7c26b54758a3a07149ac54738d720ae2a38c45509ae12841f691dea863230c29f53f38c3a1f743f1889111fa50c244ad3f3112951be3e1889aa8db04ec35c92f4a8d706040ea534da69a036aa34c7f903354e062819380a8cf1fdc42953b982da1c4c9dc819a8fe713c43f9546590ae214aa31c287204551860e384daa82710d4219859d28260f8aa2fc7ed1041517622a9218a8b705c418054598fb621c29e9c10b27a5515e3d98868a8ab010c990802aa8a74cd429e54518b6a0e8aa27c7a50a8551361f285450a8606ec3b084daa897215c0b787110372122425f5449a3f647541e8538383e61ea49c15447828205829e0c7890c0e4f029ffc3950881494e45a88c483d307a43d292528a2f07a428b93fea88b0d14a21c19b28831fdc430543f816a0362a1ec51b084d50ee9f0836ea873181ca0545198f361462a1bc3d5087d50d64128640a86705e40bd802aa86310d41d78642a85f075416382408ff71f843fd4893916a224aa16c8f30c8150ae3d48548a853184ca13c7db11dd50961eb88910865508e361877ea8430f5ca0fc62308655076334877ea837188c11b54198b9e505e3d98806a82b21844658540a8271ef43ff541188aa1364a07c76b094150363d688050415151e3cd8546a81702cc30f92e4a81305b40cd54078ee60902a02c4f128071e1c29f540182da1c4c18153ff8f4a15228f9c53123e54ff63c493f8a7f70dcc20e53f9868a1cfc9fbc90510b54fd61b983d2a7e722a424a47d38152173c3d987d2a7e304a40b153ef83c64cb29abd3570c814fb622a92c0a7d704c40d353e98f66239a9f3c3d508654efe3c993bea7cb06c49e153e384164f864078870a7bf47842a053dda4f61f729edc71907ae13029ecd1dd05a14f5e05c8434a76b076c9da53d58e5613729e9c16b03314f4622a84dca79f129c1c093cd8d7204ec24a46b78e2605b419784f10f0e077429288c3118a213493a890506060c040cc819b0e7e1cf492f808d0bee195407580a10c1e23948fb882f100608bc12f86b70c42) (q (ReplayFast.packedGroup 6 0x36146db856b073915766af81d10a621dd42978a6d08ee4a346c582d302b230d41558da08a73167c0fc86dd0afe0d5c25a8dc31b0a2cac32688750ab914de6e68dc50dba15fc1ab85310a5e14cc9818db70b3a14dc25a8dc306c24a346c28d8b165619340fe880312021a241408d3c8a6f074429887750a5e29b423b928d1b0a15ac0ac82cf25b1095e7008dcd1b8a1b740478357199a1dd43b387010a5a14c4291852f0a66337401783bb04ae357c9818db7079e31ac63f8c7918e210b421585390a6e12e425b848d09164bd212bcdc50776373436e857f0a6214bc0fc859f009e173c46c88df10221eb447895e108ee0d849468d851b16193412b8688995322246538e011b3232a46c3c6dd1bed32a66c38ca89b8f14c42998d692606375a6ccce011b32167c2ce8cea9b33380470e83b500761604b0c88710f9e32a43728db508ee36142b58d9902b2561c6794d998a6214ccae78ddc9b0f16042aa859f0b3a33ac01d85310a66586443688f10d061cdc6b5cd6d2606376a675c5310a6635bc9818ddc995300ec2c083530a6214bc6758deb2c32219c8fc8d6b08ee0d849468d9f03fa200c2fa8e26965714b429983dd195213940948b2a9b0b14c429796029ad714c429785590c9a5664b018e1699d700ec2c0961910da23c467584769aa303e41394ceb8b0214c42978361251a03ec230864d0d061a2439b8d5705023672653c8891c0214c42978de71c4215fc6c28ca71b8e33ac7098361251a366470c8655076a1b7498782811aa133ae6f388891c0238846c28ca7088a11da653ce011c4215fc3b3877508d6384c3808e190dba329c1dd83af19d658b46ec4ca79af214c42998ca7090a3764981962d1ad633ac02792d0994f14c42978533195e31c4653837307ae32426c2cd790002001401d802f1b8e33ac235962d1c2638646ec8653090a0ebcab44d798a6214cc2cf859d1ad64c0c6ec48899112348a2e4c7b30b912226700847508da35e46f485f711120a7c17d8f0b0f5e20846e18db91b8e1ef4acc48898bee15f423684751b0a37846c38dc3096a566444488a12b7a362a6c3c417007648cc433887110d647e43ed958e9b0b38646e383b51c3e354214fc66501f20a7c1394d799aea35e46c2858100761024b15886710e221ac8fc87db11d2529c6c34e1f882a15f4a794de9884a38043b3852d0a621dd42978de91c3e386c70a8dcb081212d42c0803b191a325491984a910ce326444e870905e256f48e88d9ca61354a4a2c8370871b01542d3838ca43b194c984921cac7722843db56398f6a221caed5637a5de1bbab1acca10a3e2c92b19c4070bea227c450888710da0f8c0018370a537017c94d5211a4220f8ab18c7ef022158b629885332c591ee63dc886cac5f305457884e5182558b602f83c5073d58ae2049232ac530dcc2558c74ac4f15c42305625abaa21c2b11c2fb065558863328272ac3f14c42979600ac3b14c42978533073a0e7c2b4801b0801586e02094f1246558662099232ac2f03ac32a858d007a585608a9309a6121a2ab09c31904e5506e05c941a992714c42978c8d09c6324ab08c1dd2c1f4d3c29f549f8a6214bc27184f1165947269588110915f22bc43447d58f2a472405c8623293d1f263ea87c8ac1b1e4c30e81df2c174d941a156098f224cac9a7d34f0c85235638c88d5290d581e3c98340a6cb4d9442f53f783c61e5438884e3122e4fdc39e555faabe01f2b02c4ab095a2f32b01c0fb08c158061b0928c99ef33fc9818cf6abff017c1cf54458f0e1d0a9f2c4f3014207643c293e528894fe63c4871127f1569e2c395a6a73f01a49cf55fd8f3e1c22385c7990e1557eea2b85ccabf30ed42c086e50b9d4e6e0dd939aa6bb1e849ae55418afe5502afbc055042957d62d795e2ab33023c2069598909f213c1804e3b9c760a041418e389c7738ec1458e4eabe70beca9355f18b5a0e823ebc7eb0fad57be3cf87012bdb1dcc32555eb8e3e1352af4d417040d579e047840f014957962a9860eabb7023c2fa95da87c317d41f055e3857a088aaf0c59f2921577e2ce83b30b9d57760508110abb7103c1f055d9857a09c2aebc8a52bab1fbc08a55d3a56a48daae8c41506d9573e1ce83a500be0f4aae6c039006638c2ae5c5510415479e8f38806ab930ed46ff55c78f2a14faae2c58f0082082aae1c58d0caa082c12f95c1905e2012adfc1db288956f6079865d08a556eeab188d2ab730aac172491590c62452adbc8f111d520d61308835100156d648a8863068556ce3c78342ab6312d422955af8aaa097aad6c7ad0fcd56ae4088214ab5315ac2b185e8ab4f48cc913860eab4b0dbc9a28450ab47199414e826eab430cdc19c829b2905567e12685e6a5cb181c972559d8dbe1a22acdc5f7125d566625a83e2ab2f55aca945595901e0812ac9d23f0c1d56461d99586ab1f23a4a53d1ff0bea529aac6c33b066a0942ac5c08f07c1554e2ce85ccaa7b02a4a1391fe9ac7358caa994fd0ef61da419d833524f2192c1284d4b90421f64a944d3781d603b469b953d1a9501de01a836f251601da411c5f910464aea6e4d1f7046134ee6e485830b0234ea6e4cdc90b1e354a2e5c7b30b95562607987ac904b53e441287c0ab0f014403c5585807a5392ac1c5710d4d56063018802aaef55dc103557f84de09b42b5801d0449) (ReplayFast.packedGroup 6 0x11a46f9486981da56c2104c5bd0412095c68488690b7a0824691846d04ae37042c08833261e33e46838cf50cba03cc24280412b49360e242951a90d316f41048d2310664c3c12b8dc11aca474415e8d090b0214e467a8cfb00821b944349174841337042c08833261e359401f836f10e21fbc4078d831b26587c6f280ed1b5a35340858208aae30a641384de5ac3e160401f836f10da22c40848d6510664ba413b8de51e1a37ca6f2c1d1038658fa6c9c8331b824c3c2c08de525d2352413f8d929bcb0394ac796189b0737042c08833261e360c6cb80eb25d236be13f8d4e9b073594ab8805d1b8220cc9878581007e0dbc43391f70a5e14ccb0f86651c22353c07681f725d209dc1428daf057a578c10e82710ad208d401184011b06236c6f2563f8d9e35ac0b0561981da03ac6ca4dad8232044413b80e501d6563c6ca8d4d0cca09c414282bd1b591d6e25f875b0f7d580e1768160ab1f14c429786638cc61182ab8c1092abb070c0e8815eaa9719943535523807a485410554f1850a082aa18c7bf2861515e23287009b4b13ac5974d87890a2c526bcc1f711824a8c46d4d6b857a35761a382f89a5321ec4064d1d8a6214cc69445378a6214cc29b4d13806637a267bc2bd05f120ce4198dd2923b14740d348338a6214cc9818d648aaf03b408a45398b32167c2ce85572a464a6c4198d230a72344c48e81591ab914e62cc859f0b3a155ca91929b1066361c691854d1a3a357467b8ceb08ea11cc6e385391af20ed46d28d6a9a3b4a6ca2b48338b3e16742ab9523106616646b08d8704fe0a146898d1d1ab94b46230847c9b4b1044a79491d906609e46c3455780da07440e185570212057a2abc59d0b3e15346918d8700663694675955d0aae21bc48e84750a7136966c380331ad6348c968854d0aaa155c36e8da5123a14e4103880b11e24a34b0c4da58a9a53c2689c5310a66563a67bc833050e361a419c59d0b3e20cc6e345c18a9a552c2a685550b82542a419c59d0b3e20cc6758cf70a72344c6c34cf78b3a167c4198ceb1b4a33dc0978d2299ef16742cf883319d6369467b8599021207440e1815f05d258b496c8d60a8af358468ec05d2bc5344e36e854d0aaa3472419c59d0b3e1534298852f106655c423684690cc6344c29c8461076a03949744833ac0620cca2b8d86ac7b1f1c3f454578b3e1674a9183bb0a9a00cc105880d0fda1f3403c800928ad20ce67b859d0b3e15542cc962d1ac24b6402e95e3055236346c380f304be20cc3f69457a8ae58a601e8114ac0714e4aa68d8699ef167c2ce85bd2c06095c67b561988e235e268ec0411a39580e0e881c32b3304240b0558f9b1a4c0c6ad55718a6214cc6b393031ba9548e298853319be4c0c66b4da58ce616742cf87670eea16f438095231b8d357629885331b4a4c0c6ae4cf78a6214cc67b5569809e5582a72c8110f89361e29885331b0d529e29885332bfd51be02794e4a8b31214657545788ea348a9efc2bd04dd4c3e1d783ab1b894bee0fd857d2ae132f6138830c968732f45a1425784ae3522968c59f0b3a371a946c7370d05388617d87ae9c3f0ed48ba945706d936e6017921a9b43194c344425784ae38226b5c5310a66167c2ce8d6a84af348c6c082571c02368420b84151bfa11c46e04da18bee00e42c1852d0a5e387c40688090fb221bc47495291b72184c0c58dc10e5e14846d04e1f807237a26f5c7d92ab9095e12b8d811c0237ac7008da1084d32f665e84e51985368601c85831bfa387c6d088ee9c3f566c23a8e0e9c270d1c1284deb880600e42c1841b1b8253c46dc4da1901e081a670c0f304c121a6a2b836e8b931724434425784ae348c2338e0119c237ac2388da11c1217d47098e010afa119c0fb820706ae2014406886f2c56370c6e685390ca6200a6f5c2571bc711cc6914ce19c2638246a0847319c1369e1dc890a99c338042338da71bd22034437847119c1369e2338de31c0215f40ac8deb0ca638046d386df050e542a70cc59f009e0852709c039007611c469e4de98b06081a6f3c86d11623c326ecc5310a6601440278d6a9b9f0a1c5b64db986da0ed46fb4da18a6214cc69e8d591a9a350469a83530b0200ec329962b03f617e443388031b0f167c2ce8d299a624c0c69f4d1d876a4c3a670cde31b7233841ac891c9113078c3ca834324ba4bea12bc1c30396222412b8d291a3a069c6c384809a2714c4299859f0b3a344c9818d1a9b0f10346978e010ece14b43ba8d270e021b746538d8719520dcc593cb2709ca327a6c3c3bb075e3344b168d1a99532c742728c7e994f14b4298852f196e32bc64c84a706e631e212bc889194e095c6f08d87081a38043b387750e0237dc235852d1b4212d46e78ca906e6327c09484e5164d373e1dd83af19ce58b46ea4da18a5a14c42978cb7193232bc1b984a71951361e653888904ae3784206846b1c02361c29685310a5e387470b84b51b4232b4b148c949b4314c429784a9095a31b41b98c8c9b33366436f86dd1b5d366670e86e51b693336670962d1b9d32a6296852f18f231fc2728129163931c6a378432986b22642194b2b816a07842aed3df01b514e629885330b3e167429bcd5f260636da12bcca7111238043b385310eea14cc3808ca91b7237346e286dd04ae14dc6af855d096a14e46e183a7075e)))) (q (q (ReplayFast.packedGroup 6 0xb4ab8bc85306015c5622b84a08eaf1e0c0ee8756ae270dcc2405711838a0c32b87c1ff04020b323abc4f10cfa1d5c29e570da9ee1c4c48d873cae1716a42f25467a99e05b4a33564b8c62592ab84d7030af15c1e89090f5082a3beab82c4a1093a052c1d0570386c20d7424e570184020d84337857884cf099c9e54fdd85063f72b7fc71902ee12fab7ed011075a4002b7dc589040d5be6337847c8ea7477c25146f188ae4b02376c6f10ea61bb2b7bc4df08ed5bd622b849ca647078c9914757918e231448789050dd61d5c9654893a34a45041d59168886b4f6c4499420827702e409d8434ade71c440b7873d0ff20662b78c51d084d10d61c086b908695bbe88b9101075643c2b76c0ed2a45143628693a091ab149c46a56eb8f1a1502b74c023003a0332b73c2652451514e0a682d2a88b514ca2254bb8f1a19f4a5d56e581423c92b71c13b092552ee27894baadc305641e952f38eca1dcc38048d5866223527efd2f30a7d3ece3c68be29f233ecc7c88fdf207d3aae87490291e8a0a0c7ec4e3b9c763aaab6fc275054d5b767198f2707723c1a7efc28305163f7ab6dce5d050239e244ac1bb09b110d644a84348f8f1f1c81256d989e22222b31c51109011f1eb318ff88f631f1c3d8532389de4c8ab5bc7910a813e467d98f4a9e0b3e44b5b4e8f9e0a3a3ab6bc3b907663fd2aafce571ff20ee481254e3a9c601ca877c04124652206019955e878322041e04effa3ee3c2a77ad0ef1dfe3bc42038ef4adab1cc446856d3829a0b42ad5d5ab100954d6a9a8808a3eb239447791f7101e47d410356d1a3c20352afbc5a72bed5b3e0de84a2ad9b0ec48b656cb9f5209fc87156a782025a9ab64c1db122d39f634d8700916b22d442d4e498a3a4d626f5c0391bd655f271dce3b1c9209fc73e488391060f8ab63c03d040d5b1614596808fe71e1c3f956c3ad5a01a431a9664ad832e7c16d8b7cad7f137c21356bd80ca088ab5dc2f70bd55ae61418f3aad6f40547a182831fa95ad693082d2a037400c76d8409203558de3c69636ad6714243a756b1a0423fe41db8e56ad5f061c18656ad80d20882161c06505855aae2088eca9d5738ec7304e97868624543774e8f9d563a5c74756a99d323acc1d58e92ad4f0c1413956a58a06115423b4fb78f0619f4375487ba05209f47ec481b85063eda10ac81b0429205640a887b248d0b0e1618222ad470ea48044ffd9ffa5a8c72983a91ca95a8e1d883b71fe95a860a984a2ad37078cb4d4ffd9cb23ff41d6900cad3f219c439838e922700c472948819102244ab4ec0f904e15a6e3ca9415a82a4ca2b4cd4ad08c158de25680abac6e1502053c6af0ddd000e0558003014d5a5e1e3805f2be14bbe945890a9fef4bbc2a048f7921e23da767cecf1fee103c7654ecf882a101c7675197a2be465c2048f38ad2b03f4138569380be0e82130c65501d60982afdd5fb06d95a4633a8802ad1f03ac6d6565782f2041a70fc5811c3d574e01c95d290470d5c41154978a52525a916c587245956762bf959cac57077cb2b45c180821702946c5852519570e01f962aab0b0a04ae154af89c652ba909c03d2425209630f8824a9fb0a14ac254a985d252a29e2c1df2789475ea7e91d6a2b30a0c8ac5655820259526f2c1dd1bc959260f09648a2eb13948ba568d8072081aa78c03d29e15a2e01d962a965f1604597470b866e1c2aafcc59f2bf1558e1999562a84302e4a1053db82ee4f6a9b9c51b26e54cb60f0932cad0b163cb4255cd80825732b44c50f0a894ea60ed93a8ad0f07bc938491f86a6247a46dc1fb11b523060fb88c0a3b314bc8ec568580820db2b41c59d0b3e41626d3c5811b4d5a062c793e2acff02342fb822eacfb162ca92567b89860ffaa40c6cb290159e62d485ab0efd56e613c95b8aa73164ca9c56738a0e59cab3bc6af057159d629f948d086959ce22a966eace31e4430394bba976523ab37c17d09b159b62e389b8acd7019c1cf5669838a06f40d356678bf61002b32c5b10741596603181d4886302d42185657867e49f43e04e8b9d16595cb2c83b32289595eb2b8e8c9d175994b2b8e8aaccb5964895566387564022b30ce691c663a8c9528e56acbf03aca9150e9a1d2597613f828b21b143a67d282811ed13e46874828104fe3e42874cf650516431a7d9cfb321d20a2c7b74fb3850209fc7d9565ba2660a04857565987720eb48b656579d420eac74a565583960724b29d41d04e5594629980c103a93796272853c917b12a46f2489f917a227ab27c25505214f1e30e80b510c2217c3f1889911f24f1c06d564d9f3e408c14591aeac9718b42bc544d89fa5132b24c0b329324caa496c7951259591e05a861d0869591604b84cb07fd4f8e02093e2ac871d943b6874eac831e5c380546b83d624a4a69852f28d558fe34f8706ab631874b04517582de45d28cac1dd033145d60ee819a9bcb1e348ca4dad8caa097a6c9c52d0a5e31d458b84f118f5341e14582831a712cbe1d5931c841337dc1048b2f191b11bc6fe4b2f90660ebc104852d0a62070c0e5852f09be341c2428d9308ea069c5908b2d191e13a46564b2d8a6214bc27784e519192c8629685310a5e2c8459684e1165d364e24284df0a62070c0e58dad1b2611d40d34dad890a14b4298852f06e631b42728c6e9b270dcc58a4d078412) (q (ReplayFast.packedGroup 6 0x394c1d58e54b06b1b1c25158339e820a0c7e958318ad215842f4582fa83a09baa85c58d2a1560b673b8e73075239c2c15c255292d60a633586670efd1296361877f0cd61292c13c5af04456096330865f0efd04c62f0864a824304840989300a69702e49a55823a4ea216c19f54158f26078ca0a58218d7a1aec2bc581f8c3a1902a68c1df29a14d1e0ef80b50f2618749a3581d85ea17aac0dc2f12471606635f8700b02f0e4495081cd088160562f095fca9a3534406d58118bb26042c09c791298156d63c682dd2b6a22f2c08c5df24cd603e3cb874eb01b1e2ca6088c71192243c47c86e730171d7432158099d6e0a0c76356b9ad723efac03c02507fd60163479640b007429c89182811fd501f635f84a280f701f4000807aa613105498458018f42150abffc5b50efd5ff695e81a6aec7455cbb18eae824b049408d833b260207540bd9312aff7171c5b557f983fe0902bfbc017003e0222bfac1df2f5d501ea0382d28cc712043318478afe7018c1cf57f183be0d129e3c1df0f264f1c1a2578f8f165e3abf7d4d101b105760a0815cae4315bcb9057ed8c3a5ebabf5c08900b2017c22057e9873a4d861d18063102d213e02f8088835717f41fc41a9835606a442742b990ba216441f884d26c20ae2bf3c7610ed61c12bc8c5d70bba499ab5ac78b2f2105360a6948124325ab4b5a57e5867a0942bf1c6992c815f862ed85d524cd5f7ea0d941f113220aa08cc2091c01044e0f794c4800b04640028112afbb16b41e385e6ac231e44b085179a3860ecc8bc57db81da03ac8594c5d8f221e1c62e57d997c213ac570552580625492bd5c58f2f55316e3c68c5aae2b1b0cb8a4c598f163162b7ac6c32de94f5e31193d6acfb00d4b3e57978f424dea133c6c504cd143638f850c8de31b0c37856d38d965b4ab56c5b92d59512e293944a98e314ac638483583fa20d2b98c0ed2a6151c6a3b9470a85f0ceca1756c3af2e5ada2d9c5b32d8531f6097848098ef5814b984b1b98fa31dc2728b1aafaf446477b841521e15f569138368964f2c9c64c57d38b52164c2f35429807250a2b96d72d243145b68b6912b075e4512b32c05f2cc945b61d483b522d95f467919181081245026f5d0211e4642348d285831bd55f3e1c89480af9b139462157cb8b6210dcb4957c980ba5e9abe3c1c509b1133e04b84cf03115f1601f80411e895f0e2d9821ea6a31e449a88640af832e4c5d882db16e95efe23883d2af7b2e4c4968bacaf7704bc0b157b9977e2e5416d8b769cd74a9473557b7972a24b45dd57afaf5e4df2bdacb9d16f60b6c5ef57b383c6077456a57b187720eb48bd57af91fe5e22ab6c0932ad95eb602a87baa87757142c7804128754f86ae293e12d09207e478881ea38f160c8e357ab8b0e160481e57a98b0616242c7915aaf4f16cc11057a58caa1a2abd1c6530d155b06b608be2ac1f1e44b07573197622eb42548ba8ac0b5814b9857a1a1e23a0c1dc9116af3f15f42c39152af3b00f471e579b8b12082aa14c5f7011a50a4052579980a2013c82c57978f224d3a9b2c79326ca4dfabcad48d283d5e4e0b695beaf235adc2e3934eaf1f171c321578d82de13948ca578b8b1e53cabc4c7930c814d5e3c89356a4bb078c3ca854124ba4dd2bc3c8ff26f95e160de81cd01c55e0e1ae835b07995e06082847ca723139c9c8577f8e2205bc27584bea4c7523c9319400aefb524c290577b8cfa46a2b84c6f12e115de6276853e9fef1e342548ff711795dde0e281cd0132476a427c84f2ced210e19786af05b2095446b884310aa5dd6b3b9361835e0c0289dc5050e9d249e0f09360880b101489d8927082e104c89e53db916a4f6a9c8c78927b64e44a775335a66a4b2a61acc3510c14d8605084ef26c15dce48a8fb6aee3015410b484f909e20f29d0c5012741238e3f788e298b71e3c62d4bf5816a02cc5fa576fa22e1b7488d576da2265dae8d486df23495da64828738a6471e5499156d1ada214fa055c78d0d5a12a405556df862a5b7ab67d6cf24115d9e35782db1d2d5d963c39674aec70eb48bc52d18a064b42bb0c0fb08ed48b62fb922c99c3195467053b78eda1d949db4c5b8f06316ab7dc0392df55d7e3c983428c6f15bc2b98636aebb1394626575b8b620e92bacc607266d5d5e7a682831fc15d563328270aea7030421e4c598f1a1e3c62c4c5789ca315aba8c2811ee13a5e3c78e96a48b00cc922574f88b21282ba6ce9d22d20ecc8d24c0d981a302c2718c08ad975b2c819574b95ee2be42718afcae933a748a083ad22d15d1e74e91410772469265dc4e519755d162d8839cae83157cba04753ae061d4ab80c6652e015d0e2c4888099071e3c3c98c829663129c5984c41895a12a462057418ac218dab9fc4f309d63252b9ec6a12c855cee0ed971f2882065ab9cc30d0655465e3039196ae6f17ec1fe573582020c1413645098a12590ab99c25528e55cc65ef84a717a15a86b4996a08eaf12b43ab572f86c20d6c23b5701ae0211f2b96c14d2e020b4ab95c20114365abc4ff57298a061352b8dc71109d605bcb8d572789da138c60955cfab9e0f2ab92c89910c15c8e2d485e6ae43007c1d0571f83b60d0a133c2e904cd5c762b585710c6d5c6e0cc87f98ff24b2ab8cc6952e31052616782cd02920882b8cc76d0eca146c3a75711ae22) (ReplayFast.packedGroup 6 0xd6c1af8421142d121e4698487091e1ff425f4a17942e642e1ad835f226964262fa8842b20f0b14111590583c24d424cdc2431335640e1af83612bd564060509408ad6b12b4b5a58ff86ba0d84c7ec143093d5c0e35f9702a79f1a64b9744438c6a110a44bc381279e129c44b444386ba0d7c0658442b1f7056438358f982fa51da9eed43f27ba506a900c0cb24014c1eb1092610202482a166c6c1059a4c1c0a458f785e2511ab6cc60726a1406eb6c8bba9d9f3b3c80d52bf83ca4afac7ad68121e163ce0bb84c0b1e3610493092fcb16705b4c5958ef895a63b616e969aadb32b64b6c8bc0b1d716d43659548b1d3060c04c58e795ae1fcc5c258e5970a05c45d958e383ba388e2728fde9a17388c20a8d0aa7a34f44290533789e2077499b572d812e1002b7ec5b50d7e55227c2d6fd1f0951c62819470aaf3163cabc4fad8d965cb27a4cfad1e920a047b658e18d825372b2ac43f2ca9637ec6786dd3111560e2b09582b1bb0a14a1d58db828e62e2bd4c0950bfd5d3e35f974ea0071dcc3b2870887eb03141fa5001af525eac801857d2001636634786970af155ee40385532af5635e81986df206d62463d19890824b07940928160b1ab0cec061809703a9634e22c847cb1a31ecca0b58cfb10e3c9ac66c4c30a41632e36e9056b1931484261847cb18f023c0524c4b989e12a462558c5818202ec1fe58c3807657ee2c0859f2bf563067f786dd1fe562fe54b82db152562f65ce82db16f50fd61fa8816b17718a4bad58b98d7e1282c5bc71124a705bc929535f816a129c9af948d302562d60ee84e50a7d62ce38c9252b0bb1e5cc2e56eb83c25baac58d39f294962be0a096bca6374c6c00254538d96514a7c2cf852009352e6a59526b15b1ca418658ab809e01e2225c05106b221cc3d6844b2a415956b2a9302914b105445290b0b153006c0098088b14f17f426483feb13f176cc10589b899206aa452c417114a434c2388f68914b105cc4f846321a5156e0768359006e01441d88485114a156c2aa838f10fa1fbc3e7800f0222026c03a48a581da00dc028848508a2626c452589f882e434cc4f90ceb14b0d6402884853147003c4528450b1431fb4002589f88de03b40848fd91d56574ac4ec28b2ba5626e3f787cf0222028403a5899839a06fc042812d02bd606e360981aab2b4ddc06b47438cfa1d0a929c1dd09ca4a9c92984be9213565448453e790c2226430e80b527ce108aa11c5312845625ea0e8274a5cb1e149725895890259ec23e552f8ca603b4a9741ad88120daa07dc23b0441037602180fa81af035c0d680dcb0171e2c42e885f121e23e4c0586ee8e7319ec3028738ab7f1e240b784eb2b7d624e05a94f4a69b02d49a69646898314fc92984c080ef0ee403b589185de1b04384534f8c3e1e449a79812b11f15a42b8827302916226c448f2a942b285c50a802a84bf03cc12f588d81e6570412f588b8b060812c44d149082a46d2c43d145082a46c2c42c7732f920b427c2d6fd217609fc7c257ad882a409abbad1a72302103c79156778ad215842f25655a4324752b27d4812d5a5b4aaefc2dd0cfa0a42ad5c6c1059d53ce2c985ad078617a2a22c5892b265beaa0bc59f0b993ede19b8339052e09b2486c14106721dfc91c82d305d20c2cb2a413b8c4604ea471c5f70c2521460fd808d0f591f5e3eb8114908707e4bd648378a6214cc1e198788f4f361423b473b8b1a5424bd1454f8f0e511215bc041007e3cf210ac58f076e53ca0d4c08d035106060c08106835306a42a7854d042a08ba0d4c207035220142a991f7045d06de2c18d13282e577a0d4d5ab040d05c616c82550d5e1c4c3c1867d2eea20dc486891b2c9e0a3c374873b0afa06a442894cf060205c401e8207101a1fb408841a98cfa1c4c3c1825505b25dd448d873b0e7a137c357890d0dd215f42de88372c9e3edc147803d02120ae40d4891704ee0aa4367883f056e59dc2cf8135036e04dc42186170c76238c3d3942b05f24b8a471c4f1095a044447185cc8f4f2f745ce87a70c9506a616c825503515dd641d884d2ee9620e27881dd28f9620634d86910af161fe19d86330efd38de7168e37050238aac3ec2a505460582c3dc29d245161e62d6839cb0cf0614c335877828661d60f2815ea8d351a439e58738a1e60dac38c24b06554ad6101803d01d64ad2c37c92510c60d12c36c5ad2a914a8635f92a0b0d7245437458178eca1d8cc0b586985ee0942c33c1810055619617a8162ae530facb9458638f3e1dfcbfb8722b0c318a4b915441a8820d0ac03d8070af1617e3cd93a6b0bb18a4bf0877ea8c310ec21e876d28c14f560c393d48e471c8c3938578b0b718a440b585981821102c2bc5ab0d8615e2c2ac62930a71e7c32558518f426062c27c4fb306d613602283c5109d48ae2fa922a913f149c294865309ea227c22644f58a4e149427a584b900a081ac24c5270a52194cc24837089eb1cdc27a5849a68a1132c23c89d1159611602283c90111610e293852901da113a07dc0fb0055610635f92c0b07f1e949544091a3ee024411881710f59097e32e825eb07b1b941dd85d287c717d41f1583b86721b043bf583980d260e2c1bc1ef0a8960ce2ed85d50af147368e68224adfb60cc14582811ec54eee9dd8198adaf60dcb6b96fcb07316e41d058379cba))) (q (ReplayFast.packedGroup 6 0x8cc3ad8ffb1e8e40647698fcb075210241a888648eb70d6c1af8361050a3b0c7be8f950e823d72221c57504ee00a413982fb06b60d7c1b084430eb612148c68f2f205e425c3a0914e8eb70d6c1ae835f22ca3c5c8999015210e1d0604784090072163c2fc89352465110e1ad835d06be1d6c3a0858d050e43fc7799071088643b249acdc910cd1d061ad835d06be3fd48038fc50e823b323adc35b06be0d842428233050e3fec80c8ed31f961d062c58443ad160d46c8f886684670d6c1af836122123fa477c907521e6023c20485f904620ea440c9684835b015c1ae8361035a08cc1a8847309120a1c221448986ba0d8486f8485218d06b6189805706b60d7c53181ad08e6122428d8a391dea3b3c14390cd1dde102485d448980ae0c4c53181ad08e64bf44f9835b06ba0d7c1b08a650912123c16b90ad213a3b94850909f214a1a04b4583a91bcd122653281ad021225d426f83110492281c4a881d928cd06b60d6811314b906b6973874d14ca19cc4ba827709be07743c384890a062964388816f035a51a2244c5350e9a2994339897509be0d7c1b0852114724f54b38832b0496297a189c05704ee137c2ba8565034a068c28985070a3e4b9c3538673091208cc5328a5d14b21e1cc7b871113e61cf448d884d290e281c189848f05ae4fda244c5750052584a119c35d06c208cc1a882850887427c24290a486a30d741b08fdb090a3f52119c35d06c23dac2428f64835b0d6c1af81ad114a108451c41ada15643ac7f0828508e63dc202bc1ad00ae069426f8233025e63fc4ed42338aea00a41af836104660a6c4b2827104e64f544ef83510956129c5b689e305e21b04a6d43518eb605bc294810906b60d741b089d12f06021c4a181d9088606643f883510f7e12243a0912c8eb70cb4199899b13911d061ae83612876402a1a8c8b30a521214246875a856f1e54c71423386c208cc15b8351090a1d021a8c35d06a11d06a1d8fda86a350ec7ea42b784660d741af836109560ea485e8fd521823ba4863858f0ca64c44b45423386b60d741b090b3090a42ba0d6c05725cd02dea5094ce80af15d401485650ce61d342398f7f0d4e0adc138827305e227ac1b0835f27aa277c38882fb2e06276c49a84df06a20d740d68485091211244f38fd71d9a3d0c8038fc50076023c3d785f90aae1d043f381633036248c8fb87ad00da083402b80b704653f5eb8189db090a008400c835d0b1e3f5c75e92e902c663dc1d381eb01113f5ec7b81eb03ca250c4b280a12d01279e1ad835d06be3c0c7fa907d22523de401c811528be4aea0d6c9eb06c20d7c9ea89df0e220bec26f835b035a44dc8408f091ff64aec18891f731ee123c40281d7246e4ff20d6c9eb0e221b0426f835f06c23f5c4e8981513ce4b0ca1d89231da640647a38857007606b425f887102e657527ebc35d06c20ea48b34f7f853a0ade1ad8361224644e424282b71fa63b9c7b180392fb6155c3f387eb113a202cae58450856f448c89c82b707523dfca1d8f3c9eff0ea41af8f7f1d8e3f5c2ab92b1035944e61ad835d06be42f48578fd51eca3ba415b858f2b864ac42ab512386b60d741b090b31fb643047bfc3a9287537960e5877e8a9f04bc23e441f883e0d6c1ae854f1125268e2c7968a8a9f107c1d389a3004215942b680190a9d0b7e198832d05bd27660fb8039011e50322a7d59f011112f62c7961a888702d4ba989d90886272220fc41f06b60d7cbe8441fa042648c4d1857500520d6c1b0841f13ae12f44b88f7f0ce6448c51f913908f204242a78159149a0c6c1398de4a27328fc339897106be0d843a68a4d0a42620c9ea87131405448e7bf85750aca0d6c1b0912308f2144408986a6a24715d42b2847321334b7cc0086a69eff275c4d1835b06c23dfc0ac847c897b0ca425e8a3f21320d6c1b0851308ed42662ba856520ef535c35344bd8652293418c8a030e260c8424781e3097a19cca3e84df09c663e451e44bd8642123c4eb835b06c23dfc16a96f71111107e25e835b06be147420f44bda042648c1ad835f321e12f26f2c35b2f1643d413c90b4897b12f41ad84268a9f07741ad835f06c213c43c398830a9e45448db918f2de614f432d963308a6231493a93d2897b268c2ba856506b60d84281850f097a1a9c23e810902b23dfc4b289eb13be278c3c3978d24ee37927bfc57500520d6c1af8f7f050e09e4872919322ae09ccb4282fb10ce647c84c4f7f8aea00a41ad835f221643d4139968505f6219c8fb9076897b143c28184df0aea00a41ad835f06c25e2c89c914b097a19cc2398f7f224609fc14290b521ea4dc61788270a24725944f589df13c612ecc4144bd86c20d6c8a5835f22721b3c4d1915708fa194c0ac90f50e0e0a1c4e8896513be278ca8580870bc212f401c894326e2279a885d0a70502448a83bd10b257641daba9c0b30172250cba989d8b247648c13b943b2041648e1ad9140835300e40d4592180661624ac9820693470d6c1ae97491345647e8fb92bab23b11f43a6847893475e0c4d1591b90e264663e79586b22f0a0496959158b1e081ac89c61f0c3a28de4e58443146d64462c3860f244e242a977d2ef00f15dc62d39770886b138421a575386ba0d7cba9590f8a361072c86c0b303c20362a4cc1a508f9285e2f083ca8ffb0784a4c853e891f) (q (ReplayFast.packedGroup 6 0x3cc421496592c6278427289dc929308044b28e351cb23abc73b80391291259610091a923ca408486889498502542a4a1d7f70806250c20d91a31292258674f83b122d5250ebfb8201128625247fe894b305a2544b4083a9050245c24a8ce8d12970ec41db912a92932524509896d1462289c51481d90051250eba48a2b25c2284a49ac83b0c52032406281d30a66615494c85e10baa0e8c21d85fd07fd249617b832a924307740ed81d9156d22f6100872b061922be22a984090cb076c0ec8946826318a43cf80c9087604c41d1483b8c521e7c0e9853310764a64325483d83ba13bc05096d090770bdc17a871f0e560caa3ddc7932c151ec61d990ec8eb73a041d58e868aeb0eb41dc91048abb02d42ae456d908e201a2b2d1e1116d153e36082d08a7b1e1c29e4493806a4bba247c493035e4d021adc52b06b511263d88078870f0e1c22487ba883f0b5445e440783c656d21b0c51b08ed0d7e79d8f5505023d7a1aec1e126610d6e31195ba86a35da44624019883e63fc00c856d136900662b284a9137e153c4b08565094e00641ad836106a20d7c23b84790ce604242038a3306a200641b0835b08ee19cc23c8109080e13940b7919524ea23141af81dd06ba4a9c50b8a80880f13940ee87872de50d7e00c93ce86a30d7c1a887950f0e1e44247869904962a021afc0192e5d0d46203869900320d6c1b0847906a215d427889c686a3159400c835b06be10941a88a3c8aeb0424339835f06c24f54a3b84d5053e05a438692fd232a1fc43fb884d12461cf44f58a11290a27f22b2c54f00320d6c1af836112ea11dc23c8673021204bc4ed856d14ba07742b2869914ca13c43c396f314b24f54503829f28ce4bf412a89f28acb153c4ba856d14ba07741b0801906b611e4097810908ee15d42b28a630d4e1e34c818a5902de388a2b6c36100320d6c23c812f08ee15d42b290988a9f00641ad8361025211e2244c4730e09121e0e2816088873c3424280f30cba611c228436b915e0daa204c78929a1101e1ad83610911006641e8351003106b63c986428033110c0d6883d0a52006412984df06b60d8451f84a9094e291451292fd13de1ae4203872f0d32141441d847d147a0774084816f0812178452187911fbd10261ad835d31f60f3a203c35b06ba101c50b8a42880f28fc526878704a64bf44f79913080e14843ad89d704aa0c64501440789be0d6c1af836127aa280c12a970d13ae19cc2a741ad907a110c1a889210a2220f449a844327460d4452681ad1296290cc89878509f628f438884070a52137c289897103b205bca258486880f02d40598a3686a30d6c1ae83610812101c1a8840f10ca3c22204c35d06c224942b684091e5a121478a4935907a642c49a84ab0a1e044c52249358a1e2892432c4851e050d461ad835d06be0d841a84407882a101c432492586b60d741b0914d090a44c2490c32d0666266c4e5486586ba0d7c1b08f11090a3c6a41ed8ff135520ee41d851d0a3e293241dc9710a36261a3adc1330d3e4b9a2b6c35d06be0d848c5848522c5122634f854e88870d6c1af842086a344dc2429128835b021cbc140a5aaa25fc2014c32d289600a202bc0a12c9100a643093a8803363fc00c40218d821c1200cc05704ee15d42b280190d9e0084973874d0d4d008600c805706b60d7c23981a5004225d4254897d0a1e14440f7854b12e2261c4c0867d232d008602b8473003200842b680a5067a266c0d68225068e15d413b802904e20d6c1ae835f06c20d443709045213a3b94850909f214a3f4402a85a70752268c242969e86a315d413b802904e242b424482d913e506b613b80290aea4d0c176833d13364bfc97840a584ee069408484df091e0b743c781db0686217443088390fee577c189875b0952110c0d68a708033015c26f835f06c2006416a80a5021206941a3848f06a20bc44c1883b10c21fdc97c8313141a4f54536483ba6525b24b8f8a7715061e049d3435184ee06941a3848f02120b5426f835112ea076cc11875b86be0d8497c8313140e4f5452c4351891e137c1af836106a251cc4b381db067e21843fb92f9062627b49ea89f686a3123c26f884110761fdc42c932908860d4418989870f120d02221c4df0e964e9c282897d14d20c4e0ed816f0331029600c82d500ae09dc2ba856525ce1d3435380a525fa0c4c1a38351891e06b452c8a7113ee51cc41d885926525b24534851312f10c4e02b801925ce19cc3a682770aea159435380a525fa0b5417b848f06a2110c532831328e5110e26f93f704662484492883f10c651ccb648a5d0a2625d21a8c4df13fa4fdc11989f9124a144c43196c912cd0c4e26f883d1076241442c9329046629ec289898703b60cfa119c7110f121cf20d6c35f06c24f54283832a814b09dc97385750aca1d34353802926e1006602b82770aea00a41af8361062606b4138827327aa0064531897531c21b0453280a531ee07bc0f68a5d276a123a052c35b06be11cca6d84210a4100662ba8277005209cc17d835d088611cc1198019014a0d443ad87411de60a1475e475b86ba0d7c7c3828521fd0d4683882851eb102961ad835d21da0a147bc401980420d6c00c835d06be3d0c7fa90071f8a3b3401f808f081217e411888210fb221bc052836b019e0e9c0448ffc84670d6c1af8361090a) (ReplayFast.packedGroup 6 0x477a015c019005515e600c85789c6f602476e466b8cd613142304e238e6e1842497c68b0ab224ba6f3c31b065225a26f2c6531b93566cadb928c98bb00f4514481b840207fc145881a98770c741284a7588ea109a530c941063a251a517c24d011125ee194897a9457482c1954a2794b628bc51584a9144d296e52d84ad094e298252dca750956296a61ac4f12c112ade075865510692a0e2198235040207fc2b782cb029207143b5830c9503021ca9b4a7b8a3a4d8a51cca39084129de34f82a694e307246f24a458ac62912536c7892fe106b630f81ac94d31c7c89d413b894e04ea4cdc17f1335299e020991494cb160ca784a638d76601252fc79518b90fd631683f494bb03e47db4a59803208d4219930094af4b442404a4d83ba3f7a522c56b2e01290e2c491f4947f13b4b38482383f6208a51ec331292d28e6213850b080103060608816946f1afcbf14a33846a0942518d37524fa08e2514c2812a19289630f8791286a4aaa4bbc97709e228924bbc97709c625ea512c4eb14cd288e430833e942f1c3438887132e550c0e3c497f1275224f2114c30104520c0a509c17d0a0e4d62508c24d0ace15bcbcb85e4941b218444c941e856713f4a15422984520aca286c0250ae60ff452084e109de13b4535897f0a1a29fa503d2f11321280e10081ff25e127f60a1807c93c31a6438349898916253a219c9890866091449f4433886626241218996886710cc0f0898913c21e5450193ef26ea27f44d34a03848e26e24fec85f11f2218444c87e309be1874c4993c72fda4f9c94b96470c86105c036837f0b7a0f445114433886626c24fcc7990c9527de1948a7893eb077c3dd49f3816a53424f7cfd91fce09ec7a249ed8a164d6a4f1c1df2ebd10ce4f181ff13121d9412081bf2d1210ca4f1c645086726244d28247048609142194865839a09023aac5770ace41da219c9e1272610ca280d3a10a021d849aa43d78e26139c1eb93b2886715cc01283fd10ca255c5298a1f12fe02d40ef80a101b24f0c3ee87550f12224453f843313c60f5c53548658ae600941fe886513c6279c4a68959127a251c30e8607277d279e4f38973130a25ac30389eb83be5fb24f3c0a103b2279c30e80b531264b9451049e794aa4f9450c486590ca0c6c4f689e7014207644f58a55149e56fc50c49ed929a25644a993bd127921964f6894d12a624f44a3894509d221949ed937c93db279c05081d913d6293c50c8a0509d21e4cbc949eb8c3a02d4c4980d9143650943ee49e792e625dc4b5861d016a0f5c0ef8c3526f9278e3cd84ff0e3e101426a84690e9d278606586352ff1277e30e978893b713ac18949d789c652241ea842293a313ac11949cd89de4fba4e5c201139304bc15348bd830e22f24e3c62f048126fe0658240936b1e84a2b980093571afca3f814303da093c17b927302c2010c42749a380325f8495945658aca530a4cdc2690619261e31a973693072a9c54f84a91545260600c86990ed66044b20497d8c3a1eea4bccc81163213ac63a4971a73e25b6c7592388c5718acc4249518b3e160c2e7494b934a26e430389c2923b0a2c460803d24291fc635e85ba82ef00fc07691c906dd04c600c80c1019203140e981cd038e14cc3cf86290fe204c42bb9829304a5074989810700560734c4c92cd129211f2098c177026224724a4c04501112476314879f0c96006431480c10192074c29986f7253217842ea85db074610ec2fe98073066618c00b837d133e0e6eba4895112960ea474a4131803205dc3f886290f3e03040e6864b0bc2175409883e7073660ca0bbc7f101820734950817707375fdc96641778032073403e839b08720bc417a9841249a11143cf853303a618a435f877f0fe2062c08982f705aa030406480c5037e071c32593130dfa176c41d94050e46611448e9135034e137c4a48c152c6a32546178c3b02ee521ca32934092933aac4968bfa8fe303040e681bf0fe21afcc2092a100fa10e44a4896d2fee5014233846b083925263f886bf129226944b6c0190f3e14cc0e986290efe0bdc17a864b107661741954949837e1fc431481cd254201f44a48439226925263cf864b0bb654e4927940492871484331493589e224b241dc0190e4a1ca4c1947f18032044c41d86290f3e0bc406482f705ea0b5406081d3039a06fc0568533126a192c37b92990bc21754c2e870b0e1a0e8cbfb843b02be0f54084894912ba264c3f8816d132e26c43ca89432e751fc6432816d03321fc493a88b310b64ecc19f8a1a9293258c4e689cf13c225044b2886502da1e540524943865e21940c884e513ea60ac52b49358c521e7c3258019126a100c089883b0c5218e406582f10192087417b82f50182074c05686cf0a664a6437e85e10baa04c41d183e706561c94c19802708c2250c4b289490402270c33c8967a342197486c4949afee08040fa894912ce270c4b8803312da162439b90d912f23b8c2fb992092f3468484a917120ca0d64079808d0bee25d62d3884292db08040fa90d700660a048be91bd1e7225b484d497192ea25c47f049758e6e40a24b8cedb1f9a404c816802f12db023407998a492cf08040fa8e3712da259c7268e551cbe398472583550b4e17dc39b8585247525b61008e7492cf00e41408e651d6a39b474c8ea70bee162404683550b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x234c048822882e718040f088cb0fc62264a6480db01b200bc9b4808f242102a64b983211431009e21980530c3e005c0f085d301661e442928333276a5fd4a7a93ef24ba4dd451886050e66218442c885f11a21f8c93d88f90b4a22dc95581ad005e0eec04686d50fa5005e21980530c3e089c0b980b307ae143400b8a51143a29e43c997f503be5fc49e38607004d005e28683d7086605cc0598053044e005c4b9896b13ce1e4c0ef97f1278e009e43087e311324da43e49646802f14341eb805302e64e7400b84330166187c52a8a2114921e4cbfa94f52fe2103c50640178ae6014c9ce802507fa0c64286843302e6089c30f8027003e005c0548a1511ea140450d40a98f0a10cc059861f066607d4bfa94f52fe2181c302860110c221645008a3512721f8c44c927b109a1c4c29588b726d24aac11c88d1005e013c04780a9045202443e8450d844e0c844ae43d78646089c4bd83d7065225ca1ebc43302e602cc02982270c3e0ca44b587932fea53d4bf8886111324da41ea840f12de14542114173844e014c49e832102e5089e49f843300a618e411a822705670c8c128422780a6089c21989b1138650b49c189a4844f014c0b9c4330c7228ca029c053044e05cc15983d71362143431b824b06b70784292843301660ccc49b8a1913fe188c45e831b062a286c510882302de1394a478787142e0d6ca57463788664fbc9ba84df09e213bc2728861113218dc5028a0f14122804a0f87990e3e29a41ea842508d2135231bc8bd063629ba286c9691bce22f4188898512d625dc9f7435baeca22ac4618fd731c617d4468868106b50f5e159817300a624f44aa830312890d6e33c881b07be043408585a310850c0e45e895309ca05bc188831b062a251c4ac89410f2a24b4455828931c50ace0b9822700a610cc1998303127a25344aa81dd02da092c29580b9128e49749ba93ef10c2137c27884e5113206e44ac8953283e4f5c246871f07aa0aca181c22704960c0c0b9899703c210cc059879524ba4dd49f793c510c221643f1889924f6036c017895d134e13bc27282588607014c4d842b389aa11544a741738642014c2198173129a25544a3852b0c461e5492e937527de218442c84df1132507c9eb83d506522564271895302fa22f426b894508aa2624a7b417385660c0c4fb8173065229520b9c4330f2a4f149ba88610fc622dc017885924f622649f7925d0c46507c9eb941b269610340478173096e09620b9c3b100a20d5c036937510c621643ca81e10a4a10cc059833303ea235c245924710fa21dc00788872a8e05cc3df813525990c0e1948a20856726c42198787132e49749ba93ef278a218442c84ed09c61f8c44c927b116e00bc12c8a3513da293a12cd41f27ae506c1d8954732322232113c053044e25fc12c8321143d0966539832914fe4fbc28684e313da29aa113c43312ae014c5398a53044e29fc1918a1f24ba4dd49f7886109be14343f18899116e507c9eb83b107aa4fec516422789e24fbc50f831d062227943f98a0a80a700942198235003e03341eb93a30c6e294cc2f8053086608d461d405394fe255c4bf81d90a5610cc059893b0a5a0ccc2bb8027004a15cc4f28303066a07cc3d4831114161c4c0b68053014229041598a6b03121cb40ea877f026a1aa40dc835b10a61e0ca438a7d307627ea029c16d03b214ac21980b3066607d406c87fb0fba1f7c93d884d112249d4a0d934b299e507ca048197044e014c12c84eb09e604343da88872a8d0c0e4f28a7f12ae25fc0ec84330c4614ac49d83330656287c45e8789060629ac9e2886110b2216c38884eb0136027c3fb8857113249ec48288d10e7a1cfc9e9925f272e4f5c9a585a50c9e64224b1c1ef02bd208e21986230a56258c0ec89e906660cac4e782fb117a1e249d489dd10c2216442d871109d64fe442b889924f62344482873d0b0a4e5c9eb941b0b46193c41143d783d215cc012832906424e741fe831912ae294c5208a0b14fe287c536886110ae14041eb8a6aa13339940af450b8a1605f4822509780ce5962843c5df0bb215e2840c0a124d127d616e89f483cf079c28e90779e76069a83ac7610eda20ec3255071a6da4b32822c1e7034d405610692d70b5e0462803c0c900553fee10c94069feb0ba4a234fdf82de4d0445a96c89faf05bc0ee84c09fab078499946c3893a520436182709213163414389092b393f36000800902293f2e0768452961b12b42538b0f30822c327dbc56f0ace17a27cac06b00553e1e2ed883b0e4606227bfc31b14d206227b8c3090655205638884e311a2230c29e41bd89f615240de94928f93036c06c8051005e023c03c87c90151174e27696d88ba32054bb8454d8ba615342e84f6b806201e22d8c5b12ffd049616e9773122d006600c81249ebf0064c6c4f5d8032627a06ec01901b93d6600c98809eab0064c03472380321c8a7a3c01930ad3d0e00c9866824300640904f3b803250ca79cc01930213cbe00c97e09e3b0064c104f1b80324f6278bc0192f213c5600c98329e230064bbb4f098032592a781c01928d53be600c94e89de70064a694eef80325352774c01929b13b8e00c93129da70064a4a4ec380324faa75ec0191e393ad600c94548c4b00643124ea780324a72740c01924cd39b600c91dc9ccb00648ed4e4b8032) (ReplayFast.packedGroup 6 0x1f246508c9509d62c923e4c7b91652138c59147b989ca13c464d47a78c6e14b4297875581223062399cdaf1b2d1cb631b852d0a5e58ba38ace1705163532361c6b31a5e34441408d168d67341c6cf827f1ab11ac63d384808d5714c429784b528b11a763e68f6a8d0303ac6c54027804e30a233ccbe10cfa2f7a320c57f0b06356231bce09082e3412311cb2d1641184e28d869925d5174627c87048abb0a8cc3d452b8d725b8a28bd75705165d4228ac0870a1b04bcc32450189da24b227cc69d0d2615e225cd6ad290112de1e197152e89122e1b98c80889703140648ed286e3162c20887370f720dc2206c6c3028e127a1eec5910dfa552a048d727182a139c610402795f213ac6104017927e02444c68017064a0c9c18e831512ba270c4cb8993275221843fb8857004e26941ee93b107aa0f949cb89ac87bb02444c6832512ba0c9c4e1831d132e4ea443088cb002e10cc11a948f1362044c7db983f04a10ad60a082d281271ab42558e968123024c04882d50496265c16b82b48123024c00b80910496265c19483191386264c1ee89a5081a07a44d8440d89da4fba1eec517136214744eb842307ca26b2180cec91e020a047724091812618e404880170852092c4cb893f12ba077c19f886110b2216c42b884d120a0c044c988bd063626b44e195bf13a24e5c27593f901421a04aed91eb24690c063fb81df086602cc4ae8277066608040ff82fb02da0cac3cc83011322514c4d48529037204d416992eb09be53ac28d89a4860305b421980b304aa0f7418080a10ea24f0a1efc28b1ec10f760b68255290e0c04386874f0a3629a451d43d78e3e5aca1adc6bf0e090c0e0ef816f01490ad610081ff140d05ce68980332ae90246049824b002e024c3148277086615dc2b3893f132e05cc35389bd0e9a0ca43c7895d278a02844d2809113f105ce00b8093127e265c3cf81730f121e544e189b10e9a150a0b9c277132e077cbf8886110b6232c48281730d32270a0b9c9970ce61cbc0b9832b13261d5438989b10e7a532427684df135a26941f2842282e722f418c89ad13a22572049c093138624fc2198235056a09449c18321062226c40b9895c856b10cc4dc861f138626944a5942d2fea2574190899684b307949ac8129090d08a63c88642844f02cc7ea41f584fe3dca054c4eb1fbd024e2198235056502469b18fb680a706fc904402783b213ccc8040178866014c30f8017004e02a405980d901225fd4a7a93ef24ba4dd4518841710c2216442f87e324f623e445b92ab035a00bc027809281b3078405987910c3e226c448882d0fca230c47992ab0472036c06c98130a7e53e4321804f005e105c049c5f70afa0eec309957311d9024602980270152096400b81e108661e44292861f26d2591c049942101224d449ab84b709720c0a048c43306b60f741ef8357016607d4113932b1faa5924ad888c3005e01442be859d1166184c91d88e50e2a024422584be844f10cc1ad81e109ca12dc25c8229287e089c3f088c92d6d08a61ab81e1086602cc3c885250c3e0ccc15a934f2d6e15742be88c3005e014493d884d11a2352c1148238856b0dfc3c885250866187c199820103fe0f5c32191fd11fa23cc354848b2ac649ec09a82b504710f5e2be859d075e47fc47288ed11ce21cc3ec87b32a52173c00084a9071d0d6e1ef81e101661e4430f92ab27ba20ac93d88cb0fc623cc29f98b501b653e4321802f0afa54f2181c37f0866187c199820103fe209432085ed11fa1aa42459563026a0ad615a82d3094627c2113c1e1086602cc3c885250c3e0ccca1f87fb0fba4fcc246927b11a208e415a85d0812702a4029802704b24da400b84330f22187c113882b11fa4aaca7c86430afa024c205840f2c91015e2778056844f10cc113825994aa0c8c50c422783c202cc3f180d901b61e44465853f3026149419993692c8e023c20683b1044e12340dc819109f222ec8fc83e32a8e2892113c0b30c3e089c479927b255608e4aa38831248d089e30f94f90c860f8c41895208153009c4ac80a90646251a054c02712b2253400b843300a6187c9f7937503c65ebc430885910be226493d88f9283e506c0d6840b0afa0ca449e84e50127551c8fc91ee804f014c00b87910a4a10cc30f8333004e253404993ef24ba4dd40f197af09c61ccc430885912a6234444c86a927ae0dfc24594ab129d024e4a38321127a0c0c53087f31289009e00b8053004e07843c884330126502c059861f0c8223f43f180db005e23cc93d889926a213c4a5793570ba60964054409381260d6c1138a1886b710cc059809309e23f5430f948f118649ec11c804f109a07843c888cb0316181429283332cea0d541138a1711a60d6c0b68228844f0c4418e898d02e71fcc4c940938866187c0f085d301661e440548173270a10cc059861f03c2174c0b9882b04724aac30086050f221494049889b0fca036c06c804f1266089a049c4330166187c0f085d302e620ac11c92ab0c0218143c88525066607d49b4964706ae024c02a83d70766089ca1f96490fba138c39988d128261acc35885d087af10cc41592ab26d2024c1ab96470166187c11c859f0c0218140f085d30f22149419981f50aba3f541d784e30e66551ca0988d3110a1aac43a422790a610cc19981f5005e352ca9487130fa2)) (q (ReplayFast.packedGroup 6 0x31d4aa18c6c801f37cc31c8623080614c4297848518da12d4007436983a214b429881c30a5e057c966846d08ea370c6db848518da31bc2728b148413015408b80b91c021bf42c886410c46100c0e881c306c6163c1b4886710e608246fb873302be11b4361805129c2359c2f484850b320e3a399c62309be14c4297853302b260c4331802308021072104c0550c8202e470086ab1ac2188c201858f06d221c43f7836304120564a708cde8413137c298852f08f2198c68d961f01ca0824b1440558c8202e470086ab00aa37dc6e083a91ba51aae298853330f1082668d827f1b19022e6e083ad19c901566fb80b91c0220dc08b846908ea1bf43208623080607442968531038614bc0af98310bd601541048dd5096a329c255808a841337cc29685310a5e121425a86ab011712b465640558c72188c2018193001f348c01e835503ee14bc2998df31bc23594076840100aa3604704808b001e16242fb88ef0c1d064e036862306f614bc2998ccd0802006c51740b98c8202e46fb83af07763394a538dd2831f069c30540b98c82223405c810903a2070c104818f032508262978baa8327045c05c84691be60d6408b8641111a02e40c986650c460de410087790b7a1dd42dd85790bde00f42c1853903ee08242238803309508262988ba8832711a401e8109041214b4298852f2c32484c6cb81930e5a36346368c6f248e1394b18887c832707440e1818fac5a057a05cc88d0212045c104864105aa137c298852f0a661ccc23c86632c3e039400e839f10ea00f42c1862308060da4a1d886710e209fc43988110fde363408880552ee257dc4669247031e064c05c8a3c8e67223432081090b06188c20184df08f2228cb0f93e3076a1cca446c641022e348c23a888d261e228c1dc83b50f4e33a2451d30f0a6214cc6e28db7077657fc66e488d8c46100cbc581170c8222343678d2308ea14b42988c771b8922362de8d2308ea095c104862308062544470886f2d0a33f2443cca918f1221612b8cf490ef00fc98d48759a7a484c6c548318482094238ac37307991b0e6748cd719ce1ace24292468c834e3c311460b8a5a14bc4bc8d9309ca138c58f447f8a5e14c436196010e2a34920b3c52d0a6214bc7078d491bee37cc6f0858d0ca6121425a8831195a1134636889d095a2404341411788fe188c26f8167022e1acc6ee411782ce182c08b87670ede137c3a7847f0c4616344348373106e346c6ed846b0e6e37546eb86530c821a0c48188e91aee566c67f4869ad7e188a1b8c58d05025e920b3c60b022e122c434816706aa137c23b86b1088a587c32688750b4e35b46af8d5b00820a041b848758b1a07dc311840310ea43bc6e58d8b05021a2c48088030bee35d243ac58d03ee219c436880311e21a2c140882d0bee35c20b3c1170c16122c1aa81f70c46100c26f8d6f1c4e37342d3816721de219c358864d10e921a608b860b09160d540fb86230806137c358864d10d2059c39b8d6f1b9a169c877886710eb200c2fb8d8890d3137c08b860b091611dc22286230806389c6e5882d0b1a0a049f1448b9c121d9c3b784df0e9e122c70748318a5a14c42978cad0252527a245c7371bee0e0629685310a5e0e046588cb309ca20c459943818c460dcc296852f0702122c63d84e5163e20c60948d22870314b429984a7070232aa412c6410a5a14c46428cb5094e3312320c5310c821f9625684a918e519062968531196612ac640460b822e11fc6988d111ab2355c39b86410b0a137c31184030c1634fc359c837084d182e30581f90fc9045e23f86230806042408b8d591a62355c2c281f90e6e182c41286b31a8220c469f87e586aa1f92418c62309be5c4cb0e46b39ab220940fc8d5707aa20c435948258ca619544128d4c9063188c26f85a71a7e20dc20e46b386ae182c6ac85850ffe200c451890110d224c46a6961f0d65182e2fb8d34822f045c2c4858d1c4d045e084860b1062587c361961f1b3e03ac01e820b101a1fb408b81951a1920c608488308c17042431184df2e260a2c01e847f0c46100c704873710ea24c434685590d9e17ac31c860b2a0e23ba43ac28b007a5422416c5310a5e3674b008e148c8319343298d851a9911fe700864108fe35243118373105a1d9c29685310eea1c0463b8e1c905b38043118373080607443b3852d0eea20b44218d230e02342436e8159259a329c65483bb199d210e084828b007a082c40588f11062587c67c955b1a1120c626f847a905b095c0ca80390516082c340d8a1101911fe700864109be20b44188dcd19fa095c0ca8109051611fca91961f0d0120c64168e010c82188c201961a905b137c6ac8d3d19ea095c08488fb08fe2096b0f8d389037008c23047fb8b8e2b923f2c5a724751f46910803f2c491e9ea538dd6891b013c7b541e3919606e42468540824b078c25486ad02491cb66ca84851b1918de686828119f1188e31184df03964d62311c62309be1dbc3b3882d0fa1188e41886370a5a14bc3d387d10646206c5938831104a1cb442186228f4f20c441286370a5e0c8419487e519261e9c3fd8843895263b2418c52d0c6e2eea416c6990e9d209619383250fa1208e70b82811b291f4e3e98e1c90375d7458547fba97232923f2cc4d09c631523efcbc109c62ee23e9c2811b2d1f4631b852d0a5e) (q (ReplayFast.packedGroup 6 0xe9c45183b5077233a203bc1cb031e122c70081190e06160c3b38077199e3424a928177a51614ba03bc5830ef220b46778dd900ee05dc05094e08ef31054bc5476799ba33f46e596fb248614ba381c1cb023238040078dfd08ca1c0c3b3864119fa370c6e287790abe4a6c6e58db72df634a435947798e06063c3208d8b001e37f40e58e010ece160c29c848b007a1d3413b954b0d9e1dd6af485ce8ecf003c6fe83a708de228a381c1cb1c020d8cabc83a7261e0ed43d341cb891600f40078dfd0e9a11cc12b8465031e09dc29986fd0b220f7423786a71b2a365c0e596190c9a163c38196972b521cb41d395a48e07003c6fe84732ab91ac61da95788c83003c646463780ba57d2297c03331550da66648653001e148c68e836900a23c34228838b095e01d436d80ef01e202d40f0943088ff003c6fe844508ca119c23f425784ae36aa245c00f1bc637f20c7c18f04fe35220c7cd231a92003c6fe847304a6095c13b82811b6a18dc0078dfd08e611c46e6858f034a14b4297818f0a421cbc7138415123e21ac47488e31b11063e0078dfd034a094c28d818e86d335342428d1c85d70b540e881c302c9095e1b4848b001e37f43208d5904ae34742338d4d05aa1d9c298877505d61c1424286e117a119061b487ee8c470ea4abc436985aa07440e1836902c1095e12b82d50c81122e2458d5905123442245c285050e34ba12bc2d50eea0da43b382eb0e0a0b543ba81d1041a0b441b4848b04ee095c3118d3929060c445bf4623850e003c6fe84711b9a55e41d383a90d56377212bc3690212095c31182871a19188e084888486d3003c2398dfc85d738741438d4e82674c14111400f801e07440e1959905d6003c099825719f50bae007877503a204cc1b48119041a0b447008d490a72188c20186b11a461de423a91d105d61b940978b6d04f2362c0208e1e8d63003c3ba81d102660da408c820d05a238046a4858329e20a14a88880d01ca1fb4ac796190cca1ac21b4c36902661c0c6918e011a92160c1428a65101a1fb400281951086383a381c1330eea003c3b387031a9238046cc87d3025e2db23e9c1330212095c3e987ef850e383a3e9c00f19f51df6141930a8ef304cc00787670eea1c223b7c2872d011cceb1e96288d6358a40729619053a09c2305c2ab04bd04ce311938f0265122e13e82791ab10e0644e8d8286d3003c6d541678b5a0e92099c00f1b56003c3ba81d102660b443b383810e66059c305848b0e0a1a7c1b4448b8702059c30587330212003c3ba81d102660b4426f812f06d256a424586b08c170e04399800f0eea182ca6e876e8c1704a430541678e660e04007877503a204cc16886ab0ece14b42978d3f0ede1c1434f816723a2363413c94dd18191dbe296853118ed059e007877503a20b443b387050d3e11b423a81668e67003c320c1c303a205821c0c1330d56375c6b483811a9e386c6938285007a14c429785892f36201440897710556365cb008e1101da548c0ca8d088703042409986ab1bae003c3ba81d105a2188c2018d4f07023874143858d27c6122c6e24369875211b423a91d106d234f21c0c47523a20baa0b3d1d102ce34fc1d48d3c82cf003c3ba81d105a2188c20183691b6e059c6c643698a620ea46af8d8b1b860aac13c848517ed0bae31184031b8a059c6cb42098b1e0a149f141678b1e09e49f14133801e07440e1816102ce04cc31341678b221902099c00f0c46137c3b3877514ea1c12007c00f041a20cc007876f0efa1d9c0b39015041a04642988533260604cc31183730b221bf497683cd048e4eb20e5cd8b04fe34620b3c00f0c4614c4299930302660dcc0b383cc831f1dbc0e583472e71059e26f862302660564b894133801e137c3b781d10ece063c0ac8209026638041b492cd0e9e182a099c00f0412063c0ac81330a5a14bc1758167181a33941d88df682cf003c104818f02b235241c081670e290e061c081678a6614bc00782bd031e474c2b885af2bc6006c200886908d608240b34381831e21a4235800f04120bac0848d490a5a14c429787d310460e041d8848518da138c637471599e60a0466d464189be158c2c986b0841308341048118831f07440e1818f02bd0bae26f876f0ece1d3a0c7c133001e083431184df0ede1d9c29681c30a5e063c08c847b05d6111423f874f18190bae0e184df0c46003c0c787331c01063e0c784810413164437e8626831f4d241bc98f70c4d04ce00781ff0c46082439782eb0c821c541bd83790c4e3804099818f00ba25240f3860b0e670ebc6fb418f8e5e137c0e181cb06d2063a099c20905d6190400786230e5e1c541bc86271c0204cc0ac83690c151c56007871509be31f238ac20d0efa1dbc3b3901502321a942f442eb8a6214cc00793030c461d9c3ba869f0e020bac9a48715054237dc104869f001e1d9c3ba870105d64d2439984df03861cbc0e583b1031d1cce679873719dd082626f876f0ece0a8c3a78208896b16bc2f342098c460a8426f82a309025c4c14a82771a92082425a88251c3a585c6cb44b583a2070ca804369875e0ecc67442098702349a0c9d68f24060dc208bc81b080102e62b493ac801f35240078df680ab09344a4400f8412015432080b91c021aac08b86fd0a5a14c4297836902b21cccc1885eb08d2003c0c98dd5096a) (ReplayFast.packedGroup 6 0x79a078c0ff01e201544a585ab0b5215ac2b483c9129207acb4b953902b251fc23d894f0dfe0bdc4b4832b066e49444a6496987ae045c211494f8792054c0ac85a9129207ac2f589850672253c4b44985849e0be24bfcf49051609fc8724969808a255619c895481ff03c44a585ab0ade15ac1e48949008a5a5ca9c896903d627f4bf387050ed203fc769814f017607541f6c097084503fe23d816101fe11840e28e6507da136a078c055129616bc2d4856f0ad60f244a4804503d6033ca9c847508d211bc0f3824d0bd6606c37e869926ba05840e281cd039e04f4732853104e2135c95782fb31d209141ea80f112e625ee4bd828504f23da24bdcf7304fe428a4b9cacf168e2d8c5b7893916d103c60788973159d03c60788973a0463b440ca8f4492df3b247f681951e7d03c64b78ec91fe23f0407892c892df3d1413d8fe11f7e3b1c01b92c889af0fb426b496b9f3a408413f90d080ab0f244a480550d3e25a612685ea80ab0f244a4894b025e16bc2b581eb00aa17acc0e981b2a02256609e96de80ab0f2402a495789e2138c58b49558b5615bc0f580df0e16075478192af12a7060c0bf802a929f54e43cc893d07ae11ec4a6c0df071d252e1e489490b26567a4a3c705128b1aec13849418b260f24c308045126124fec1a807d120524f628d95388937126ca28493b812e0ffa449d16d112524e6bca948e926f079403f8eef03aa02ec77181a692670ce40a081d489bb008c0c2921f09b9047608e812b14b102fe0f580bf03a924c6c2c97ea92331154b94490d88aa140ca6f49038b260f242f444ff8f3613fc2a448fd83de23ee0a1816091eb163c87748ef94b20902305c27d0c150196032806103a9239e13f9680919b041433795d8916f01441d98f6a915b15fc8f148ab905e2112451c2d7265122363899882910b0a2ca1d487d87fa0fec2fe84d890eb1afc38440c18ee616d406083a090d31624102484396fe2d645b682db16b9003600690968b6300342d84837801a268a419c00d305d20b600698d48033003400c4825801a625a411c00d30fd206e006890c894b003425247ef801a594a3e9c00d30511f2600698248f4f00348e6477f801a4d4a3bec00d30751cb600692228e2b0034b3c470b801a4aca381c00d0e151b6e006941c8d870034a5646ab801a3ad2333c00d285d190600693208b47003448c45a1801a4b5a29cc00d23ad14de00692988a6700347534531801a4832296c00d24ad148e00692068977003490240f5801a03d2257c00d0efd075600681d48917076ca2092f888ff0794b348160871f0034c14969886d33c7438241cb801a425c1d0418f96761f22078c039006e3cfa007c56b0cce4eb4169400d9bee063c0788e01001e0ed400640f181e214ccb4b8dd2838701749d5418f801e0ea4006c00f001a50ec6a4400f9b8237dc007818f1be5003e0e58dc11c1e194c0078dfd1a0a03c4b168dd3090a11c469180ed006e070c22842eb900648aa115c56b0ac6179a0e8cc0b0952301a0e5c6411b8103c617580f11bed046640387b32aa503c60788cd5001a072c08c81d1287633720e8ccd5001a003c6fe847108c63344673803d0ca603b40e18451090a337c41b8e010a721b74a0c41c381da0034aeb4119801e37f40e881c302323374238815e82330d8c08c41cb801e37f4679846f19ba072c08cc3a90231072e0e58cd481e308ac078800d001e37f40e881c302be11cc23883691ab1095e0b798e281e3003c6fe81d10386057c238822b04ae00342988d490b1a03c4299838f001a50ec6af444d8b1a03c21c7d30307990e2e2b185e486d350ec6e642579b5608ac12b800d0a5a0da417a8c0a86d30034007892d05ea0bdc5fc4257801a074429685310386057c0978c07181612a45b6422b874e0eec1d88e010d56374a0e5c00d2875063e00784631bf903c6019946e81df162c3be408b8ca64bea03bd3ab048e4bb203ad60108f9003624581cb08fe01dc0078dfd03a2070c0af84710a6e022c03a800d1ab2353469e8cd50b1600d41b7886710e221b4439889d0f9e22c43598368801b07440e1815f001e37f4238808b00ee095c13b80ef1b9a33746e18051090a194c0788f0d115a47dc439889d0d660e3c2288d5f0b32003415e821f290608d417d822b1ae903c612b82770d9e063c43e87cf0a5e03c20c7c6cf04ae09dc35980f19ad6357a077c58f008207440e1815f001e37f4238808b06de21b4458886710e6095c13b80ef19ce1b0c78682bd0d9e3572077c58f0082646c1b7407583a2070c0e5815f001e37f4238853701160dfc245847f00ee063c2918d9f1a72332c6ca87151b161cb4329803300a259f4433887110da21cc44e87cf11620e3c1c58451089a01d478684af0b42168c05a80ef01e2078436d8c7109764bd229bc1d10386072c0af800f1bfa11c424580771a92046429b8dcd19e605dc6754119874e046470086ab19be0edc6db45378b1a07440e1815f001e37f4238870319ba14dc3b3c0332ad11c0e67281771065122e0e58d4f0916349c674800f1bfa11c46e287031b8e375c0bb83a707721aac7004177806605dca5e4703801e37f42388dc519d200cc045991b2979072e12b81591a4601dc0e5448b80ee38741458d4e8397383c1458d4880ef01dc6a44119874e0ed4451407783963804381864100ee)))) (q (q (ReplayFast.packedGroup 6 0x1cb2070d02123520a04868405580aa017400e801b009254e420183c9056e11bc23184710a06147420d80e103120becb4b83050b5203a413082eb070245dc08a916287033e242c480ed2a210986805917304c23e2a074c2fb06aa03a41c08f45205a3ef481790191fb6169c2c285f5156d0e067cd8261231646f479690dd0b1a03ac4ec4261807a162410588051016202441788f111d20e048c6826121910e062c492350c7217ac36791a12a1e433a074c0e91f3a0bac1c0835505f604547b48fa51ea217d42c4865501e6169c41a43819f2e3e6475f8f67246e55646c140e985d603b401e80e9070212148c385890416201444e8d8308a2194c866438185f6432c8c98ce12b822302074c2eb007a03b41aa82fb070203a42c4820b13b220147998eed105e33821c0c2eb007a03b41aa81150b12082c4ec880507023baa175cf45202e0bac08a90348b530c1475541159e520d6408a917d1f1e404c2c680ed13b104560478359090a04547d191b503ee00e4076865331450bae1ab82fb01da24f47dc8ecd03f200dc04787b5103a549c7e240e99f5647147989191237640d407683570b1a0a2c4ec40e1929e5a5c02a82b72a72106c231846f0792017402c864101c207b407482ea885b46a47ce91991e46469c2d4902085d7100c2c991a9233245a48c091a720ba169c17540e980aa253c320815b056e54e420d847108c611bc0748f19230e46248bf91071f2616143708289006e54ba074c055129e03a4320442b8db609c208ad0271e8a24f480440e986ae164c1e4805500ba056c4c882b708e2118c237801d00925a5c4aa80e922e246847d28f2b090a03b404780370f5a1edc3f388a1022a360c228827721b2193413840e980aa0174a9c83c9056e075c07081ed0b26056c4aa83572d2e11c423180590092100c4818ded1be2416c7cd9111233e459c79082890dc217d42c285a7011e00dc4c982510c72183c47288eb23f2200c3d688f12bb6193c32880e701d21a34216842b2a65264e3f28240932348e4c0d85ab0bd1240e1e480e102b607b44a79539056e106c238846f0b261f9402a805d00b2007c024840312aa264417585991206179cbf3870b0bfe3c724c8c3571f463ca488c828901da023c01b95ad0aad0bae4aa87e505d618e4418495583ee07e47dd494fad2e015415b95390836118c2378403066a0cec6b181f900fe094431c8e0b1ba238146f78ddf0b4e0baa4a5ce0b1b1e351462e8d1e856f015403f82b6927f007400f801b0baa3e1a3f2c6472e45134e2fe8400856f015402d80592d2e25543248647056e05640ad893f09a611ec3f286f7129e07244a5838e929f0f243f289550c92191c15b815b09a60bd437b953905ee01143bf87711c92253a3f2c5930792015402c805d12aa192432382b702b61f940ac84d308f65a5c02d893f003a01142f495a90b561184928827512961dfc7058e051a3e363c6a28d01131303acc4e494b89a229c23f2d81b126617a42d5881a89a701541e482b702b62554323864900ba01642c986fd0bd216ac266881b1265133637e82a31ab90ade4a583c900aa164c15b85e930622554324801b2a72262438a84cd0e56100421144cd92aa19241e48593056e17a44a589890e2a015402e85ab247260c4ad4983700b2007400d80492a7209d4211840109a61334259871f0e5a4b044c98be10fca32142538cb493130f2402a805d0b2617a42d592390b3256a431c801d009254e420183371ac638146d482750c22363c47282ab1022085a4a5c05500b654e4397894b066a07240e083371c0a37e472487371c1661f4195494b84b2255432483c90b260adc2f4871500aa60c402c801b2a722624211840109a613344a54989ad2e015402d893f0e5e0f2402e8593056e17a42d592392b5225543238649306e007423a86a71312494413a899093274a148cc8f231f3a4344846835901da56f404680372c75264663b91a31e463e7482e911321a206541558ad093131cbc18a92ae856f2554323805500b6007400f96972a72164c4fe85d5056e05840e081ed03ca25d44c486470ed61bcc35d8f1d08f611841f585fe9313191c324883b0e0a1a7c19549758c2614ca15bc3c900aa25543249837003a007c00d95390b26042423a846b02520554382877725d63c74355816908460f541f5824b12ea2f845d18bdb056e2b9a4bac97515c224845ea939709d64eea4bac78712ea261627184f115bd25d68d18a4d27de2c3458449558792015402e805b00b20074b4b8593008a17ac2f397d313fa16ac4ba8954912f2d945b18b5916be2da444b8a9092eb16ac2b585eb0dfa0bdc0ac815b0dfe11ec128882308c20cec268877e92ab20c40f6824f08ea05824a6c72309b50bae2fa83570b0a194c175483b866e20ec257494b8e5a11ea49ec0ed06ae17d48148ed11f76023c01b86530b0a25d23ebc0370fae579a184c48501da194cab386b283a30c240e845a981da6272184c4ad0956307a127c2f70f461c12078c183005501560229539079225244a5856f01fe01540f580f1127a11c4281841b049e3c440b0424f861217ac12785eb02a6255417c430982a616ac2d482f70dfe0c244a684ae861307ac18492ae92d3037c0ea43098ee2037c18481d481e30114a9c83c91292252c2b780ff01e1253e257874f129b0cdc19540ff8252) (q (ReplayFast.packedGroup 6 0x17241b74a6b8a6a29aa3d3c1c30f4d20ee3cf883a9b130ec4ac34d8789ca3f5a6b6c4151ad9003e337800e9b0b162447147b989de1ee26c0c03b261129162b88a4499e719b46794a738f1629ca48cc1dd25111c9e39389189283250402a44d78cca55c21eec18509ad02fe19d80be85330a641ee4a119422005a185c66d061535de1e3986c828f051cba74d75848a005a2d0c20d0b4135c62db84ae9adf14a4a3640a583b20292014c4eb005135b62fb99108e731e2c39c47438f061d0a0a6c6cb029935ae0f297fc9ad35a0c2e64d67914e03326b2d27f234d35862fb8cdc99b73d3c13f904698a7161c7e38cda9617093400b8b0a9897312c6294d5f85d248e26adc47d0902141c2304d59802a1dfa6abc9dd29d931c663884209a9f140c2134c1f983e4082167c2cf03fe0b2a53eca7d0bd135365b08b9505ba2efa6a4c1831de535067f3957921e134feb878f1a9a7b0c6c930991c882344648788411222934e608081d49a6b3344bde4d319b7a0ea46d14d2fabce509c91a45d18baa1e7c7ae85d09a5334a4810827921a134a660f827921620ea485f4d27831e24b2692c3a9220132f601181831979348e56b8bad26462e4a252c14328fe1ddc2524d1d83b65d9c74b86ad16f1346e5bd8be116d22f7c0b88b8c9a331e0c33e86e89a2f1b342574d119c961282585c6251615343651793d10901198e23c86c30cc519ae33584809a13131423e4d0793fa050cb4b81649a0b18942574a1b943612ba67fcf2f0a6d33f677491f299f73c74bf14cf9b15e07ac03280bf044133d678283a91f090c5e153831704e933ce183826e99df09dc17c4ceb812e0fea674c307052a1fba296c52d1e29339e0c191f299cb049cc32412b8f1e0d02091c12b024505fe0bf8ef299c324ccb5392f099bf24cc04b8ef299bb161c66dd7d50c1d2ade55b96f500560fbc2bc4cd7aa6a082a05ed73d01793356106821f0b43358c2d040bda76e189205dc0bb017a3b4a63dd5c91b792c7e2d88a4092f31e7c32386f7107512e625c945292af25e44ab8b1f09ca31ea668cbb3175a13c456b4ccf838a02647364ccd89c213bc56f4b4789da2d1a185c30b020209d2665c3391cda00ac0ea810105a524ee7a1893a99634b844cb4a49a73649e49488a48945f120423e819f098e1482132c265145d318e27484e518c52d6e5ea84e915c12d1e2798ae0886b2d845ad8b6316d22d1c21a8b6698bf317c6588c64894b1294c1a8578999300fc75b4ab7828e2ada65ad4990a4132c62548c629957406c5ca4ca9866e0752653c699301d326e01994e2992b2b9456882db15a9324e3b4877b0c9532363b195ec81eb03d4361847c98e70a74aa54c718802132c2134c6fa01240841d88e56987f0e640154c3b9cca00ac07a8160983f5a8c7fc4c0b80aa53cc4a046db867215e450586db0291222660a888917f5301e32a90288fab2e545dd8bb50faa2d3a5fcd0271da2103c80b4bf797265a6c5d64bd196be2e4c16b8b7482772d945ac8b4716d204ec5b14b7f96ee2eec5da8b4f02762eda5a1cbbb24ba2e521ced839073a59aca654b3ba8a660e4a404b3397022e8c16d8be6965b318c6338b1109e22ca663193ef187d19ae335847c8d9b16ac36649dd93ba1ed63da82871f492c8e1db83b12cb52c864bf8f85076e38ea167ca0b059d2c5e0e681bf02c12c3630a815e8f4f07b419a925b25721e9a585c5ff0af12ade22c849e88b7116c29047258e521c948434a7f8e2a49aa53ec627299529e65c6871317c1279e2d7806513cd29d63c586ee94e71e343c18cc2942f0c343928a1694df16443e486a68f4f16bc3d34a6d8f921f4c23e4a6b968613c42718b3694cb1dcc3b28704943b0cdc257852d1439048e091802a94c3469c75183b7228d2956392830c94a73a0c1db90f094a31dac2ff8a0a949f1cacb5748758f4621d2524c00d07490fa61f488168937126c21c81d4948300341d1440580ca08720d5c7470e3e06ac2024a3d941e0c3416084ae941f1dac18382d293371d1c50740f1933603c251dca0b095d28d67f98fd105063cfa1cfc00d073d28ce756915507724702518c7970ef928be17493ca944b16841114a2183ba07645514a1f858a12ba2aed1d50aba4c0a206d24d0819287639285789437508c3638578907b06c441e4a199f223e141da897f9e9225fc7ee9036942f1ca42bc46dfa36a1b7c8d84a159f623e0c1dc8e46941f1d2c25743a18b620e82506ca0d1f0239141d68f8c941b28341dc83ab1c7d283671e83b31ef1282e36486c50af128263918a079e86136a502c235086618cc3178a019eb24bca4ffc5fd095d27ee237870693ef1bd437d84ae93e30a0477549ed8db6474a24dc067093516ee2dd8e8093d316dcc8349e784463cec73681d493cb2e842548b9893bb1ed47a249d9af9a2c224ebc2852a21274678e8532939f056c0a981d4934f0af4aaa49a39e7607524c9c0f9005525be4b78edb0afa3b624b7c5830b123cda4aacfe512de3fac7f483af1b0d253e0e381cd020d24f63cb89039d021d3a441c61d26c920d6732922e903b3d0c26c47b7806e1fb43ec933c8f6b0a1414490288e7711d488d465184ee09c2327d23f1c4516a614387370e75169e01c98c68703194ca8c42eb8d7e5c1215bc5f5288907460e88b6c84c33d641b441158bea220a074c097012a) (ReplayFast.packedGroup 6 0x189c4c8497597262d7c16e8bb08c1b444c10ac1630052092c123821512e617542ed81630a5a402c95c86470c92092c1268017025204bc08f8261085662b4306924f12ea0caa306c24d002e176c2ea864904c217bc125863914a62984b5885892b9a081c404832b11d21cbc3064a5384962f424b9c12f1086593c63b4215a016058c95c80290c8e1924125824d002e25cc2ed85d50a5a0854927847108ea04a4097826112ea3cb4c56832a92e700a43238649049a005cc1882150b2653cc2528c76842b294c01482150db75f5c5d2421588060852327c5890c9e081a031c3a330f2018c1f38816886311a475544119d4e255c49640aba6c261e2014c6490c8e17742eb843100520f5412585e1015610447e781632572091c1268017025e047c4218d4d0db617f43ea8a6f078611c423a846b25b613643a78ccd12e62fd6a3191ae94df593c80583cd2d5a4bc43f7831b14de35946e59889050e3efa014c373048e0f34b5684030862092c2f080ab0822402c7e781632572175c2ee83a70c8e19241268017025e210c499964f0db64bc40eb857107ce0fac6a8831b14de109c26f80290faa4b846c78ba12ef62e8a3eacbdf173a0b745b44029930600a49f789e4886302ac7e781632572175c2f085dd0c8e092c1268017102e4ec421883c3008e11c423a894d025e047c6a687d516d22d8ca638b668fab091c3248647049a005c12585e110863e545fc8f4904f20a1c16490d88863178405593b10496058c89a8fdc8823058c8868fda8157058c2f0824b0b7a09343ea8bf508220f0c238846b31fa4114055441187aa09341e6837f1dea10445dd8bbf172a2a6c3c7932910ba2184487889908622ed41c88bb70d5a12a43774ef589be5f5cbdb4bf586e6109c20187d5074e106c7e382159d0643c410a8fe680532e745e68ae117c22fd40148bd48fab3f3c0b185e1074e191c12582470b7a093440b906d212e1f541e1846b31fa40d4055ca9b17762efc5db81e101551f5631c8ef50faa43c46b09118a12f137c2388ef52f6d41b60b193fb08e210827a4c5d7049a005c2ee91fb0db628747a44f9581323c447ca504fa34e3c8c20b91a2a08b446488a9037882e3bda81ad1072232102c88a502faa6a081a7e3d0f52f163faa7bccfc71ef215e2816c46f285515b6173856d0415406e5d993bd1755406669c82709ebb3d74851501596f62f7c16c8b68a02712b492e500da2d612148cd452d849a005c3cf92fd0d821c1414f86650a59402e0e081cf02c93fa63cf8163028662e4236835a9fcb1dac35d8b0a9fbf17dca224fdd825e35327edc12710853f5e5d88b7505b22d7a7e8c0e102753f3e0df93389f8f15e436689fe9f8b62fc5534fbf96ca2db42548b689f7b16b4520430389ca0c0a7dcc467084d3ede0968f1092333fbc9f090f88d6f1adc48c4fb1888203249d54fab8efa47ea7ccc46708493e5e339980c937f18d44df4f938d7e0e8a7c7ce85223e43d41dc9707209e447c77d98c321e93e3672c83b320193e2e23e8481092e5df27c3c4d30bfd3de624b89fe86d70dac2584149829247ea2c0c5810b0e44927bbc5910bc91a3670483d08d0f5ab41e645518d1a15443434f6789c653247ea88c3036222cc9a04f6184a648a27aed11b05023f9a7a4d3ab003a623a24fd21923aa127424f85b72d79052eb27821d2d5a087c0a598349e7f16b42f34f339a7209ca798c271249a636a796c42b249a03e423d4f1b9e1210ea78cc47d09861202786d75f068631646604ee181d603b486d45c99e3217247704ded9b7a340420a8e0486bf0d7c6f6827f051641b2782c81104253bb68708fa704fe40c276dc7e3252d374ea6f8dd2995317ac6b28dd91d99134e52b8ca88993109c21084c909a53b368a9968120653afea5a8bde9d6b435413f90249d4f2c6463a80a91901377e1da90249997377c6654e979d7a0902725c5e12bdd16eec0796430b7530f661e94391931392680b840f204d301e6038fd8938f15a496c89c69c8f452414090b09c7f62ec3254d878e22361a713c2bf060a075240fd55b103e59fa6efc0231bbe075270fc50f084d387689a89a49c37090470bc6352eb538561c983e70af138460d1819f03a9375e2408dd708f9383e1008f3a9c135954b564a518ee62942700c55f262937f6139971d0fdd34e607e8d389bef1dacb394df396ea63945d84de382fa378a6f6d6b91f9d379e182819f065533d667a897e9bc7141c8224de19eee3fbc13f90a88eeb160c3ba4ddf85a6060cb104ddd96ba5a6c5b44ca988fa1204c4a84c32c4d0406baa8665020203f4654826e9bb72db4bfd8b5e9bb32e945de85c7177d375e26384609bab27fc1ff4dd3acde0caa6e8c79313e537362fd85fd0a6e59da6e5cff92f5a3b426e3cd570cca25ea4ffc5fb13fd28062fd86311401371626996670ef9370e7f38d5731e925464a885832bd1370675e98849b5f36bc8d64db78efa28926dac0f92f01116e22d847c9b5f460c2078f249b3b01046ce4d8b9b162e7a6d5c75927f928ee19c8a3a9b531b249d64da38ad215842f34d9fadf2295a664c03b1991367601c803d1d7536663b587610e01365e22087730eda19c4784438b8ad60e2a6cac61d1791364e33585368ff71fec5714d8fa2824f848104d8d9e1211026c5c5c717410dbe2c0836e8b93236c8f6954686df))) (q (ReplayFast.packedGroup 6 0x20f641e8926a133020484c4f5f958a12a45604c259f3e46ac811921321a52cfe15186fd262d208e7af8f1d10451d5657b8af881231d5404884e118492c965a3918f15cd063e3dc818f164a2cfc2738b349ae3087cbe192af1ae1279649689e4a3232f645d08be7178e2efc9c88b90955f2ac42548aaea31f13bc5f0416782ce0f3208ec1bf039a04740b0518d9e3a1c242ec8260929f09044a788eea2f31f340048078996f32dc2a741b7a2d63a7c81181b7235506ae20181aaa00f3f74b844ca1a2f25daa3dcc7b919412d163b08b449adf14d480343038a0e0c0a4c9c201132528b600b824d145926e600b824d13710e1e1ac838693cf07fc4f341e38a4a078a40ac527102934f61938d3c99bf07ac66f4ce9866235ba5a2c76d19d1126e3bb849a967b186430d880296732f642728bde87d30e541f4414b82962cf45a284e316710e561ca910ca317450c9f09022997f0234a9492c7045d052e0a584f109ca32fa8bfc085010200aa7eec7631fb945f6bb6976f22f31b8437291b2a2ef13bc2708b38a2e7493423d516d94b2094269ccd3904d93286b9f8ca0a2d311c4c1b417b82f6026257bcaf72c5d459e8408860a2cb30542548c1095ef13842778af6a2c7205c21e86310745455e02e8948a2ab008c083845d07fd454e0e3893b087945468d786dd235545365708ae509522b72064c43f2d5a03228a5cf09102d03c607898aca2770654b765137a26e44e601b803d1da144de7a280391d8144ce8c19023211e46bc6bc8f9ea263112c40b512d88961102757d1791d5d367e6da8d9e9ab35cd46ac826c9417282c17c5129860a0caa83ec3392a25410eaec856b2bc5236e8fb881111b641f4afb9042a2470b0418384aea21b03142204e479c8e3fe2884c33704d90fa601580c507d142ee85d9020a20f40a4abc9148a2070cac19b9102873f59441cf434986921eaa85ad82d216a0eb48614073806601ca506c28b141944161d58e72a20707547b884aea1ff11dc87c84609e8f3a4c1408e7099733d1ca3f4ca1994213a465c50f9aec212027c7cf8f005533165d998e71759052e0a58cc4a1eb2f9c5ef84f115c9419e8e190672bc23aba879cae501422a9a877c50f090143b60df94c4a1cb00d401f8e38a1bf1b7434250dd857a55fa505ca0b0569032621e843b01925e9a86dd24d08f929d66da82d291ef171c31f88f714e9435656780a1152143361db83b1215d432e0508ae6a1935d1c86383b507763a32863d145076e3a82860c92d16b9401e53987870f22331a062c0c5200d42f6a8b8550a17755e48a050b3a36645241dc8ea481775e140f580e30176057a856c4a9176d42a6ae6858d0416545c1b850a59a7220925adcccd16b50ad615a82f8a1433f742505055b196415284fc35306b244fa736ce6d05a5426ea598be491ff23fcbaf5097a60a492a836d84124320be250dc763143540d60488c2894371dac3b98a1aa017474c138813d02bd133e08184cea00b028406b48ff91fe18fa7f4c6dd1db1377e6ef8ff89fcb00ec7684fdd8ed61dcc3bb8a1a9fb752947e9d1d5137d333e9a491d50795300e09492d48c1f333c3074bfdad525ec489983b322b92fae56a80a1152d24e65ff8c0315da2ff449c8bea991f327c2558c8e9fa30fdc0154fc7803a54726a5c1951a9505760f7815c9f2700340ea81cb018a00aa7c7ce6500d53e2e50592388f634f345cc475b81f21fba2bac7b10aea1d6a7a4c6a324813cb600e80cd1a713bd635e8f928a7b2e8cb4d8be086a31e1c1a8853c9d4f1af47f24e8f8eaa222273fca972d362a8a3d8d0f90f6239fa743c5f72b4d3a1604a83fe999f489c1b64cb7839a333a5c3c1bf0242069a181c45d2cdd052e2758cb680532e1c1818029048e092cb568e871d0a052c74797bb12e93a1618182472d5a00a40a5911f1d0a448487a9103006a5e7cabb8fea829700a418182471d0e052c5c3820d1ac64ae47e78c7703de24cc2024e878f3e400c962877d19a9363e12396ac96930b6c5a44a538d2a1a842bc449988fa12647c54303860600a44b9c79f2006192a181c24b060625cc95c81631f9e07bc0978933108525ce18193a50f4a4c9c01483d30496093431c8f8f1b1e2a6456b8ba503de617c050854909f6294a181c24b048e00a41818b8702c625cc097974712e90c0e1258029049a2e1c1818e871b1e058c0948d239a462e92743d11f1d0a43d47f58bf9877255e2181c01708062fe463b92b902c604b4094810928e2363c5d68bb117262a6456b8bab0f1a0c0a6c7cd8f21f20eec73f4d8f876a0edc7434a6f975a2e4c56b8a6f17552fe688f8e8521ea0ee47e34b8780520f4a5a7cbbb172a2b645dc8a6f89ca24b2529cbab15ae2e4cadf8bb28c1b1624ac9820a80534e8c014457b9fa609f48024565a13a3f8c14090fc8a5b2d845c38ad917821fcc5dd4215949e1482014c60d0af6175412381630a5a176c7f4821520163f3c01486470c92092c1268017025e047c130842b0ae21594927847500c636347e845658bde093431c8a6107365ac4031927f172a2eec5a78a9b32421592306c57b02c614b43068029049604bc5e8457b8c1a0854014824b048e058c09788430552593c4ba8a530abe15ec2c98a6107365ac4b5683a320ba0124537927f1a9929be31c84032b9a081c4028809102223a4af2821694a7) (q (ReplayFast.packedGroup 6 0xa8c2bb89b10d4e270c4d682f727ee265a013c5950932178ca9b8153004e11bcc0084690d221a7c37a86fb0dfa0bdc1bd847503d60caca6f8887184a080437848878656537c378897713851cce0c1817e8de30cac19b80df03aa440c21181831e12599a2f1c47509ab07ac9d780e2804f0a8c01344d1a58263f426a90a0830307ac49481811de5009e1bd85950d4e1bc424c846f08ea07ac0139399205a54dc9b543c18282057a013c24d0b2a38042f186a70aee560caa582d50ce60d8c0f5824905f2282c19c814119f2057c0e3806d1e0631dc013414b92ae052ca5884ab19663694656402789a2255c0a583c1004e52d4b6543c1878229aa1bdc32906f51bb630f936489a317ac7768ddb237d0dee34c849909a20dec0f585470d4611a423a824905f241b40a0815f00fe020c63b82f916d21bb44b544d58d8e5a4c02f83e7018113460f585470d321264237846908ea165406795570e3e482c26a81c5038e4af47819537181615bc20183e52d2663f45138dea86f707ac2a386a30d321264237846908ea13441bd824903d60934453815300fe302c17c906d0552221c3998ddb03a23ea48dc903321c63b84b14929f04bd1cce3998c771dd9221e17c86ed84020af416080df0672332a1e0c5c707821bb2399c67313ca0b5444388892d961ccc20385c71751222625684a91111221e48b8887282a276449c49e59636279425696cb0ff613945eb49e599762d024ecc4e5166124e663c84a7195d245e62b8b0e91132c542728c6c8e6731042f596cb0b8e2762268c59503d654dc9d792bd09a112662378475010e4af49ac846f0e6611d404392bd08d2126493294df0546165449286a689330a8c399837308de60dc0c7849908ea021c9d781eb257a24cc0af813d09ae09345b483f50eab40ec7d7827f21cd14563aa84e91841126623a8087257a11bc9ac87330932222423a837308de11a448b94df1272145449249178e661264444853508ea0dcc16a8673049a063c49c82f713ca245c5dc8b9527ee2f024f2cbd7173e4fdc5f24917af664a9c467886313ca2b9c48b8ad493cb4c8c51f8ba29273021c0f594050a6a19cc126914d17ce2f8c51f8bbe89a324cc268491d8a6a247224cc8890a6a11d41b9846f08d2165439982a3010e4ebc0f592bd1266057c09e84d709320bdc3538b6d24ca3bb49ac814a8933021c95e849926b2063ca6f832a8933021c9d781eb257a24cc0af813d09ae0e9c06784988e6711d404386990e6524768bb8b269113165423a846908de0e9c04383731112247425486cf0a6a4af40f594050ce609349ac8bcf17a6453451f8bb6923b1b3c29a93af03d64af4499815f027a135c067891d05e61a9c9329359031e12667768498923b0a8c36788a7a75e07ac95e893305f122263678475010e1cce9d781eb257a24cc35184d184920be224ccfa71d5240c4770873300f5116e31d96d487eb2f745dd860717c10e9654d8aa50c0e2aa21ccc1cd020e031208bc4eb09e22f52078c017022e03c41fa824b02b20f4c0ac879914d217842ee8f170c8e0be41e6874f067228ec28d83a527fe0e621d2c79908ce1d1c4cd906d0b620e9400d83fb114d0fd6078811707ea36d452e8b45068e392cb7082f905821c2a1fac0f1022e0b541d38347274604a41958247149e392cb70814505f20ad4a2986c521fe137c0a691072176279433c439987ea3b4a0a6cb5d27de2da2078ce4b022e03c43cc834705f20ce41549197090229a4b3184df08fa0b541d38247063634f40a6845b0c8e29b423080e5073212646b298891b963aac2688d9d2876028475d91591dcd1266755888887330e644448ac91ebe25fa1cccd651d562aba078c0f1022e092c17c948107321b2cbe798d302820ce49d18017048e363c0a68a0f06321c2c24c83d31ace02140ad8ce700551a1e9f78938828b070c34340f1822e092c17c8339274611f416a83a7002e091c53a85d70bba19243238a6d0af228f40408085038605143b582c1114e03c478c832b08c2062c53d80e5156e3aac268c4d13112372ca1d891d1ef52ade6b2897f1d1d28f60a08339079a4af496696ad147a0caa53ac247022e092c17c81412746120426f847d05aa32341e983cb08b601b40ad800f2d5a1e041698db52c02367c6f38d5b1e3224cc89a80ad1956312c9f794d1158922262688888914f3a9c52882f889a345945b6445f8c1a451a22dc3d30796017c71f439399aa1344202411785420ba49d182f5048e11f424082770c72005c1938295064a0c5408b85d70bba1924323845b31920e4c1e3950514da3de21c9cf1908fa0e9c00b83cd02b602040428ab7072644341f3845f0af10e4e2018d67071e36f4a1d8a751ac234ca08bd3a308fa120431c859707a60f2c649815b02a6020408b845b099e229cc644117879611f41d385690ad60e5c1c98c531e32045a629d135236e50ec6298a749a130214015445b8842116c2908d091615229e0ea88a70872033253ad0411fc203bc7a6466b80461164688440da90210320a2c339095e19ac0a28a74a37736d42154fe99fd23b72884ced11e560a2c760442ba21210aa8dbd0b11ff245149098f7aa32f146c2405195949e0b049284395802200741ca5193942e0caa8c7cd57050e09f46a88fd8842b08541955035a1fa0a0484e4aaf955e2db2048c0912069) (ReplayFast.packedGroup 6 0xfb449d849a89a309cc26898e88d8f053c38382cb1086221a167c70702c2050c0a082ce81731b1c238811f025e079c06f80b90846134603f80831326080466f809729060cdc39640b9848a09240f386c708d611c40a7812f017e009c126808703261c1c9cc83790172210c44492c10ec6134497589b1133e25744de89c30eae2632444c12f0e0e221e4448c7730051b1e0f38083017e009c0f5816102821b1c4e58315054e54ec23d841b1e211b1e05f81eb02c205040a18027049a079c04381930e0e4e6412482cf9086355c44440b9a5e202e416743edabfe5a4c36392c083cf07ac05f814baf0a0592083d4df145503fe45e8886817f09344aa80870326020c03f8153029604a401381eb1bc64e4c07f82011c1e0a540f39077017e54dc28f856306420c6483e92ad04de594417882c12e820d2425740ff92aa020c0f5814b025201fc12680870326054c01380ff2a6e159c777907708c6041c774834703aa0c9483e40ff825203fc19283ec92ab052c49cc12909a906062bf81809253245c81e8585207d245e2c1857f0afa4102453c8a71ca922f645e89290762245a443ceaf1272221c819493987420a0473b83b3218507c6600892d184d052e0f88347029611c4c1b8373025e11ac0ac82d512720caca6f80bb1362349c4cb493983e20d1c0a58471306e0dcc235815905aa02ec9cd89b1132e26949058ccd1259145657b85152c5d07c60a5847103e211ac0ac812f03d609341a3906d01764a442b785672e4226c44d4899f0bce129cba649318a6e17aa494d6db1d65245e808917b0502431245ec3af07760e84453ce7305023a62443c28121c51bb65f78bff184e1bb457c46f18b8e602a361d1b3233a40944888fa08d0704ec5af45e386ee3992285d69b1d7d11665d7860717650e867c683bb075e39520c0c6dd0d0505fe7598e45051639720a5c4d5010e052c231808300fe054c0f5817f258263f43b1876b0eee0e84b2881812a6e15842b3893b0181060620d80c082ff05fc19382d5029605fc17a82f305d2116404381eb03021da46fa920918ed116612680870ace2a044de899f12ba265c287966d14b634720c0c14b08c605fc14a815303020bcc17a824d010e064c041807f004e07ac18a80df03aa1b0ca9b85210abe15849bd83a312761d94498850b08b2178a285d7751bb2142a361c4630a1e31dc21645e3974e2ebc56b901b1749142e8dc91c31f522444819445986f611642558add17a62f0c5e593bd179d11665f38be30c0e46421bdcbbf09562eda0bfc24d010e064c0a5846302fe07461a3906c8327164c1bd417f810e009c0f5824d032605fc17882ed07da1164195872f0a8e31dc0e8445983d6037c399893282ff064c1a3814b09be054c01381eb05f241f41f6817f0a8e115e755814c82ff05fc19543ed9d5626320bfc46303d60604bcb852101be106c0ea98e902fd064e0a580870106054c0f5824d03260ce417682c107da146c4cd95370ac65a9c05f96512e810fb610081eb0656379c1348ee91265064e1a381532e6a009c0f5907d12d1052e12680870326607417982f5004e11ec22282d5052a052c22a8459306e0c9c0548ef301063ba40f58087049a30940c783ed23e637fc2858956815325744cb89ad0152270a0a5c193306e0c9c0c9808705ea052c63b8df48297064c14a824d010e607417982f5004e11ec0a982d508ae052c2f189b9136250544cb45e382a6009c23d819305ea0bcc1268087303a0a5422b81eb0bc6063c06f86c303aa0fb4779450ba136045c3fd414b810e289c2f1814a88af11ec043850b144e178c22b450b9f4e40c48df921321c1115e12687ab010e01fc0f580df048a1b0c0ea838f08c23bcc04b91632e39064e1a3819283a325fc6ed91c31f5240ccb0b90e283271bc42858c0b004e11ec041815305f241f4154819308ae11640e88245097107460f5820104e60c1467e419383d6151c3978c0b004e11ec043824d114e221c6ed81d123863ea4819819321c5221e453808718ee25fa378c3470a16302c013847b010e020c0a981eb05f241f419586f10abe159c48b8459110e5202378c02708f60cac45e824d15024e643d5891708ae520424b86f10ade07fc2b98fac8de307ac378491788f6229c1ee48bd917a178a453c2010bc65802285c15305ee0bc428545e383d611744948ef28a17009c23d8087010607ac2f1855f0ace164ca818d99301e0cac285845900fa221e6a48f928bc7009c043824d06f63664c078027049a021c1bd8d992a0611ec926980106563094285845708aa11647558965197a3bca285d24d07bb07ac06f8a4f0d86075423081830aee3bca013c47508de009c23f82490a1609342ca8475004e058c043837b15024e6423784690bc61a8c0f5816102c6020c2ca8a81010e09341bd85e304ee0a7461283dd0282221cbda8c9509e22cca443cefb1fd644748538f7501e6574c89043dd8286289c0a583dd1cc9178e0f581610282050c09e81cf038a058c043824d2eaa210c2f187490e8a2c7c44388899bb6074488f48879bc225ec4aa45e3827a0504baa86a70cc21262285c24d0b2a11d40138163010e0dec0f58161028204f434f86992eaa4b141248499838a5ce21bdcf3f1281009e2378475004e35ac013837b09320b5423784750b2a19cc0f5953700fe020c9cc850b20ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152427884e517a611545ed454995ba2b9c22a8984837b13ec22a81bd0a921dac44a4613895e0b0441945c1806655822d8c015003a02222bbc05901990dbe2e0836e843f0b1410f45738f622dca2b7c0470a2d1316240847d14da148426284551a2d159e3ae96368a2f164c1be45139f4246cc14590248a1745448d144d59d4a46cc1d99170899f2c746248c792b7e3212265ca0d17f9131e22284108933181c47b44018d7e590210bc59f042d0fce71688a51cf50f769f78bfa81eb03d45fb42cb859636a49e542cf8b124e2cb7d42458b620e8a012cffd164600920f5cb3915c9073e2c48928829709dc19540f58a16362a06fc7fb15ad02a628b90eb208209fc7da4087abae485a007c23d143d000e00781eb02520c9418c800302c2050409e826d04b2144c19084df09720532013c3b517a1000e00780270316033c0438dbd1a0237b400187db10e2247c7024087810e037c007802702a638442008936810f24e4007408385da4bc491c866919c101fe864951d07350096c168ffd1e8e229c14083a92ec5003e05480df004a07ac499800f00fe02a494a939930be021c013824d048a4dec08998370ec21da42f584fb03aa1cb48f9808304ee32a407a837b2fae633c64a86e516665b046c593c116a903d62f597c12fae376448c4083827a1264baa807480ff02a401281eb01be24cc05480df049202a4043800f004e07ac167807f0eee1da43bd81cf02c204bc88194dd01e901fe16780a9010e0094007802703d609340ea872d23e604f403f814b0456020c4a183dd0d3e5b7a1eec32b04e2293a041d4dd0d321e5cc8e877314d20e3a03fc02503d6075409e91f301521cb41678087010601fc0078027049a0f748b180f512860fcc78c8e650ce6270c4d289b1137228fc4ae40f5849a17ac800872f064e210cbeb80f4859f003c01381eb287a0b3c3bb87690ef6073ca7f9102859f009c054842107aa109c26f943d048a021c0418025001e07ac12681d50e5a47cc09e82cf029616f41158d7714ae164434f972304e2110425c86870dd912e64bd89ee829704f4383869f02950b3e16793891cca289c65889b0859f17acb3588932f820b3a1eec5eb2bfe224cbe086da859f31dc889414b8e0e4b1434c9755093102a600781eb02950096007802703d60714012985f257205849cc812f252a0cac39981870ade15cc2b385771eaa3872012c249001e00940e281eb29fd00960128087010601fc0e481c7038a003c01381eb049a02a42f5822b2d4e4bf416785e70ace16443998f03187629941958097048a537408186bf226a205c5bf8192859f15bc35e873329ba0caa081c61329b902a601281c5001e009c0f580a90e0e05842398699084e24ac19589a50e6502a601380252002021c0e381c5001e07ac0b0811f01521cbca1e80f52fae44d44218a0319bd03d612680cf1a9a376477e91251fde50a483c40a9810e0cac3998a831386267c4d889bd131a25744218756804b4ae4007c249004a07ac00782a30152151c195833702a607ac06f81d5022648243998f71060a0be43b181ff2e2102a600782a3004a054c0f580df015224cc0ea82f90eee1da43bd8699220502a61228025001e0a8c013808300fe0564054832b323a34f434c86950e9a50f408182f9125612e44d28f4308c102a633982d506360c145278733138626c44cb93f71359003e013802502b2120400784fb03d6151c9cc847d088a0934043815305aa037c08992090bd61da405481d50e660cac2678277052a44d46ec91b72d024092007c24d004e0094043815302b207ac06f800f04ee60741938315200203d40ea8dbd1bea37b463d96811a1e34dc97440f588fa28bc2678420801f091401280df02b2009c23e815303d60b3c19c8933001e03d4b5384b91bad0b3e01280df02b2009c23e8481049a021c0a981eb249a0be436782cf0b7a1bdc37f84c70656440c10a833707ba1084be589fc898f11f4926848109be0c6c8cb8747098e252c0ea44c7a49a29c42678617226a3aac60a8c172c222bc2167c159004e11f4222848102a60b540f5907d03aa131c167874b065602a439942cf88fa41f49799819071d009612480248177132c6754025804a0b3c50880ba859f009c26a812d023e07acb7082ce804b1354097802520da119c01380bb0803109c49589a483272ca45888c6318c10096012802703d6064c20083cc89a30a0485444018b5a29221cfc52121fd064e01284d5004e5b82071cbbf168642b45dd4025873e09342f582f109aa08ac8e986fd1b46009c09780e30656293c87f82152526108420080250175038e26a8151049a009c1cf85eb0dfe1bf4115819303d6368c53490ff09be146c26898c501c51346013839b226a2ca20c9c1eb0325126e66c8cf11452334a1cfc1eb09aa047c0968027059f038c77490c9133d079e9cf8241137e5d120c9d39b24f20e7a05fccc516bd02e637e8d92804f02e409480bf004e07ac12693f1010e064c192832104b2144c16740c19cca3b4c0b040b983ce021c05c80c1017e009c09795370ac607ac7fa895902c103060f38087017254dc2b1855f00fe02fc0f580df0492091411080c10a8e60dc90484710ec61d843b481612472406424c40c1810e54dc2b385630ac209340c9808300fe02fc01381eb059e047c2358ed309a21b1c96098fd0182) (ReplayFast.packedGroup 6 0xa9a08ac40f011e5bec08a85f5081e23dc27582ce8983103c697449583ca23ea248c05d0111123e001894088a709e486c4451881e4612035c06b12a5107e68f96c51c1510660e381bf034d1026755851487bb3bdc0ca8f7283cf4e7c4df97f303cd0f6e0fe958887b318bc38e43bf8f3e1c121dec3a72af10e16001825086cb316c1258a7284bb1c5c12e945a83a707c417a81d303ca63dc18c86fb06520d941c29875077a281443243bd83e20e660019868870b000cac68003002e02140408f3b03ca41dc0f882f506520c64c7b952d05ee074c1b3838513ee08fc128438588de000c00b84650a0e41b41cc92af2b9d0d96a96820d1ac60e1404292d90a720d9ca7d8a59255e11741b24385a3aa35ac23783ce870715f490d436783ca000c00b80850102054c708907686cb000c00b81cd275e031c061811b1a110d461ee8c1483e307940b0816303a61c1c80198f7039a0c841a8966908de333a0e9c003002e07940f886fd02c663dc37c81d30bbe0c8412889c7231907c60f8987502c6185417b800304a226fc0f281d331ee0c64a828ce51a721bdcc3b85df002e59a4432876d1d7a19c4231813f02cd07c60e981e531ee4d240f88a6506420d46001883083e3000c00b808501023cec0f281532b1a07520e9c003162e0bdc0e980cb04a1074e0f281c703a64ebc3208003002e0c64c7b8b17308a0bd417b86fd29ae0d4437f86f705aa01b405685d90bbe033411f85331066120426f8eab03e20d945ff8ab1081230a21b2c92d1faa2aaa1a8c0c304a10b7e04285e6836b06d45f084e7177506d627087de835f02745af4175a46a023ca954139a3a2251a09ace89050239ba06acfe91da9029e01c8950813b26ac5b0851913b202745b7851f234502765b0851903ca000c548812903c2276429d88c71152027406a8b6d118622cc0538b650d5a123c5b385072345029e1d38b610a3207940018a91025207844ec853b118e22a404e80d50f0e243c29a88fb05aa1bac16a8b6d16b20be4053824b1bb50356c7b8b590a562d9447d82f70a0102760c586b5000a1fb448387e716c2000c548851903c2276429d88c5120a231c454812903ca111407680d5013a2db4c2098f716ca2d6422393cd07060ca45b787870e2204d492f8688826b263c4c5871108a60d441b29580813b14645b080031522276435a80d501da062c00287e7113a078429d88c7121e04a40f2878d013a11443298656813b14645b080031522276435a80d5131e262c04e817481ab11140c580050fce22740018a9103c22d9c90b8fcb23b2196ca3e8b6e813b04e40d781b30f1a03b40c580050fda241c3f381e10a7623243f088c31166231c487813506ce1eb404e83db01aa4e541dc87b128f504d624881350d5a1e3429d88c7121e21fc1de83bf0b8a01b40da97a3083e300a0bac32916c2000c548851903c2276429d88c711521ab424a878d03161ad400287e7113a243c0ba921728f60eac304417596de2d840018a910a3207844ec853b118e22a4356849507060e143c686b501da062c00287eb10da1fa442387e7118a223c48788cf0a4a263c4c5844702ea182433d880307b2180c20c417586ce2cbc3d686ef015e05d416f87c2836b14ec46388a9118622cc24784470e2221fc0d781b50922130440a83bd07b2166c40146eb85da377235ac1290a323e7232bc657088e1bac5b282d511f518260c580050fce03b45b0851900062a444ec81e116de114c32d947c88a71e1c44e853b118e21fc4c7898b08a2114c38883510c06181c3048b6b1006092c35a838316ba0ef4196859b10292766276832916dd146628c8b6d095a26ae9c98b688a332d841d3851916de2764a6b8b69094e2d940f28129135623ec280cb5d05aa14024ecc51916de2daca6b8b69094e2d9400181e502521afc0a1984115225014a49844503c201b47b38b668a3314643cb8b69094e1a6428f8b6503ca04a4c0c94052a72120210fc76b0ec6168410f42ef8ec60b0421540218f460bbc01049cba58a400c6db48bd837e073445e49c392c2468a24eca1b093926e60049522935b008c00988ee935316243b349a5805217aa4cfc2890fa1265e2c68033050e082a0b9c04f02e5263617492d892ff16b41e185e692f7000c1e3884e92ef2064b3f41198b06344c1d9811892d3160c08c96c692cb160c1d9895980a21702044c00301112506c2689408b975beca2288070aa6172a4aac57d0b9a4fa4918494b8e264cda4a1d59513c51c7638e85fe8ea730544a18c168cd71d4c3358c3e8237046cb2b4943ab622ab249cc78f0dd124de2c4902e9233164c25a473f8e7e48ca47bc0392a9e5a3245ec04302c11f4ec6086e50dc240fa3d8c03f0b16487224bc24d002e19242c983c30b5a1f4c2bc89ff092e0e8c031956e81170d6404540538f62014a078c24d01e1229e17a869f2fcd0fb61f698fc912b11cca15488988e624aa443c6f113c51f6e1ea93b080a70e44c0b805308811ec61c887650ee65b3a3bdc77b0f223eca3bdcbdd0f162f7a0b3c16707a51dde3488d8c846317dc1184769a1ee4f847f6475788e6109a39fcd9d19911cce5f08b8d15c202de05b93a8835b5e1c0d642058b1a0814376c80b11e21a24a878653219d1b6e85e88c08d8f1a8c53446958f121cfa343d281234d15262a48ae117c22f3422a81168a93)) (q (ReplayFast.packedGroup 6 0x13d445f88eb2b3635fa44fce0d1c0e351c5fe8dbf0076161420a923310e2203c44f8df11182119c6904bfd913e118c6f8489f97fa36fc44f8dfb08e234844888d46913f105c44f4bfd80761054c2444f5882e13d2209cd031bf6104c6df45878076161cae84b1b963641425fccc9f303630ba41ac08501023b8c41a4b3f864209423ebcb3f0e921f5a5fbc73706e12fbe7f184151fe12f2e9d78440976f0e8c21c8a7496ff004400d909896cb278cb92964696b3077cbf74b45825235aa5a0c22b0d760efa59cc78527712cce3c7986b13dd2cc637e8593146a1e64597c5e90e8a1c52593c27f256928d637e85ea87bf28d41ef8fa504fe43621efc28107bd2c8e2c485851fe52c7e15e8cf296373b7c20a9062944f071c05d96450ae236320d3c1a7144d273e0d389ce86cf069c1b340e9834e03a224bc1a7092d12760d3849c9397069c4e544c5834e1312309c1a70c2509160d38244962b069c713400f834e003a588c1a71a710e4e0d38392961f069c89140b9834e02e2498c1a712612bde0d38d7095e3069c6ac4ac9834e42923adc1a70eb52ade0d38f32956b069c7de4ab1834e3752557c1a71c212aae0d38dcc93ff069c4ff4a83834e36da540c1a719fd198e0d3866294ff069c61d499b834e266a520c1a71481279e0d389e6944b069c51249f7834e27da202c1a7080927460d389d080cb069c032438f834e0e3a0e5c1a7039500360d3800c906f069c41b4833834e20ca412c1a710491fbe0d387ee8f93069c3e4477f834e1dfa53ac1a723e51cb60d3872c8e2b069c38a470b834e1c2a355c1a70d5519060d386408b47069c2d14537834e14da299c1a70a6514c60d385308a47069c29144bb834e12ea257c1a7095d07560d381d494e70eecb664a71a9261154be34a6d834e093400b92410b46294a535c9f3176929761888b8494b729741908a5a94bb296c5d88baf17662eb46b7852501be3344a4788c3118a24141888b85065e1c4ca77873d0da2116a52dc00317262ecc5d68a99276a037c9968a498252137c27192bf17550eae13c82851ede3d8c1d58f64947b09e41428f6e94770a147b14a2b84aa3b924d5c1a71bfa008c79649a9876a63724d1c2f109131b043d0980103de1224c7b497f9abe5ee2473d7bd17662e942768bac8fd3362c5c947d7834e29fc3a28b3e8acf5ad42e385668fa707640ed800315691c6e0d381e513451a566ab952d0971183665386990e3e1c6c87f449b808a26aa20fce1522950cee5fd8c17181e374455643398c5252947d843378b2625fa0cdc4eb0e2205bc0ed886110b61fdc42b89050626066c9ca84bf0d2a4b2c07687d6866b1f4cc6b8fea84135394bb841a7834e0cda0e4c033077625420d3c41f24f2069a0e0c58d05161fa20d3cd450412164c19c833b066a381412886391a025bec40488e9034e11d4927849b1c16100c7118df8834f107c6718d012df600cc1048d1f034e11bc2318e0b0f0637ba0d3cd012df620343ec81c1039237e40d3956b082e2b6420195971af9126e238820889270d5c0479638883f123c1044339867238141d38d631352351219cc20919c60f2419bcc9309350156220805484130824249833919da354c6de83371a5656840ac8d9b1b6209e46859680866f36f419c82091aa6342cb628e25066e239c6cd43399b7a340401d80032b1a37d431c83b50d6235546998415083d0cde19b83392b45124e6808dbd041234ec3068d630772013c5fc8d55082a124a306cd531a1612f2266c58f0082081c406886f123d0826104849b80065632104ce05041217dc6be42099b7a13341048df50c72351402095a10936010c4bd860d0c1e34a40ac8d30899b1054680449b841237d46de8d450b1e0104ad08d63067200a451584cd0542357436787670935107e2fb860e841336f419c97c5083e13340018ded2b1a18e451d8a3d1d0e34541048d72947b36f469682091b6528ee6f68a3b1b79107e6de97c5000656346f68639083e28ee6998e871aa9107e6f6841f1b7928ae1db8ce2829316bc0a44a278e2a1c2250fc241137e599250dc7932e3d2846062843c941b013c50886dd141928461dd8f6a941b4b3c4564111a6760442501c40f2469021e076808693df076cad949eda31246d42078f2a93cb056c90449d98b0a1a2c986891e9357017c1e280888473187c11c494186721b2c2d1488f808a124243fd2eb2c81173e2ce83af0b9d211e7938847082e11bc8d548479e4e105c8d988471f42219623891aa908f105c42389112049211e8d584632339205604a80c507f91fae14e96208fd300f4460951122f22032112c2a904491f9e07586552c291f7ec6d921904e11ec67e68c9a8f07203401e828b2e6111462288f268ee329744f643db86b20f6a08ac5890229020e0f6808285df1dcc177411b827a046a07dc06101f51d7e0c1830c8e3b1dc45a24389849a005c1068d630f3234121c3c389070d1c5e9948f0c8ddf35d474b460f8b0e183a031c5ad00c51bae2bf90de815716b405546b58362249a33dc3310f061abc3af465b825220d232bcdf316bd0e861d090248c13079483b460381b64b7411445c58d36177c383459b89be108c0c7452b8a561e343c78c448a5731fc3ca8c488a3314643c9878919451466628878518a91406145915c89cf1d84b9c44e1a58a400c2ff42cf85d2) (q (ReplayFast.packedGroup 6 0x5a8405c41318262616a0c3c427099204c45574127800601f424385b10bb6175400b87e5048e070cc0d81271076285c18a8944824f000c12381c33036176c3f2807d0b621e7c4128a770bb61f9400182470386606c3cf85b1104a044c125807d091e175400b81270de63104299913508420cac23f84b909be0d42093c0030bb61f9403e98a90b62123c3cf80172fce0da45a0835b1f0d01f60aa814f2a0205641f58b4100061e7c09380430112213c0a7807d02aa1904c5485b1091e04a40898f7f073e061cc3843eb8086022400181550c82176c2ea879f0de60fac2b889ff161604a449f43eb8baa1e7c00b82618c8e13da093c12700060564021808902aa1904318811308060174c0d8059109e053c03e848f0bb617543cf8639002e5cd413085ef07ce17ec4e38c4108960fac60f862d2d02117a1f5c6831c8e18b466e9026824f000c2d898a902b2010c04481550c8218c400b81270ba20fac18a81888c63123c210462d88a63d72225c44b008200e4783444b9fca3fe2175c3c305d50376225888b0896037472b444b81ba00cc01c8e32807700ecae68e53005e3b2a21ec0e902450316062802b19a6205a06ec0dd0006005c89b83950ee618a431a862d0c6209447ac824e872b000c00b8395195a44c206ed137005a000c00b844b002e037402f815919c632b434d8cc681bb005c220843d0eca1db431485a101b9338e38380dd802e05645328817088203a402f96fd1aee037496048d78b2a199446b4cdf9b3a3b2c01b8f4099b31aa464685bd166521a613b88691d5533560ef823299a7025c0ea43718e5e0dc2665cdf727d908ce3c4986f0465116622c8ba48ff31c4c3fc92f6999305b4a424a01ad5a5f0c220443d887a28042204a118102047c6568a108b9716242e54cc799663c4440b91632e2a3c2265ec59d0ee90e061c088c0997720bc40882ab1b5a002410b4c0b8006058c243877e8947050c60584a2949b13c45264cb388962c5a506d0372231212e1dd8a0c908b1b8415582e5108a212c41787cd000e62aa658c58d050e1b84a8c8996853303f414c4caf8752360c9a2951e995b03a47694cab82825a52612c1ed184a2c5c0804ca9810202144a94c9f8006005c225985a8aef005c75e857693971e844e54c9b802e03040f68250992b3f9c0d0d3e120de43ec9528ef0826b04d4728419d833a06840ea4c9380824392489c03f007a244a648c1ef280906f627d81bc991f050ca084c858f2e29a2600c78f0f12331a576caed15d22bec0ef81ac9773065456c4ab7962a2ada0dac1b5177230045ed4c7b895e0c1c3f74c799ade1502636c29b2d39114e143845298c716a48894c5f902220bcad7949082231f643f68195082e04425c3c1c7170d180e0f0860298b72d745b58a91268e2d8a62bcec11ef610547d14c55884244d456c469daa222034004869c91eb21bc47a4c53847a5f2227ac58909e9314632a8041322d310637989ff09ed00ee01d8035008238aa61fc593073530ee27d944e98530dd42cb4c278952604a43ac1ed02860bdc9508d0710e9121e0dd8486925f1cdc4974c2583da0504b0145558dba00f414588c12832202c2aa88f12a8130865f38b8105b22dba605c003002e050c93892c102c2017cc5480dc980313b45ea46258c4a0edc1da8eb08c4b456c1dd8e90896f38cc1d88f1280cf093400b86250c5257c403384b697ff3b2c75d827f1dcd16a68d3902123463a748cc91a9006616a25e5d12d17952c3623884750e9d2ac662f8c8f094e12b46484a71895e1c8c55849abb05a433485a487d80665e72434c42b161e1fba377c1ef12651b260c4877e8cc309e4c4688688cbf198432f870a80c7162c919401f803e00442c983c30b5a0cdca7985170f3e29941ad806304c115de784857681fb000c07e831b053e34f207ec7490cca0a7418d826f0e8a165443e87af0592184c364827301fa0a7c0b081ed037e1bbc128487d8e9a1654332829d063609cc00a86c904023c2498380232cce29c475e8749135609bc9309219003a5d6c43e80fd07a2056c6e04a7188460df243ec6c90e8a1d2438a926c8d93199414e831b04e609bc930829f0b2a5a9c3a687490e8a080431287af0c261b2400a837d004621f41e4816290fb0804954887d14a11b2613786c9040218943be83730bd232321eec3dd2229179e36088368b43164438a85e684431684110491f859216dc111801d1049235e12680170c4919ee11a84331d79104e209867a88b7104c22d48d388264bd22f6c4130bd9234620991fc917f104cb8648bb882653da0dcc41303711efe20987be8f87104c3e148a18826235a44fc41311a521b620988d08f5f1d243a284ae8e4f4d24586471b80ca088a294c1410e35149ea07881c8a4b1c9c7ee44358d2a10d227bc5910f9215e2175c5ad05d661e227ac033040d113e2fb8cbe837b06f43b18a708827381c2098d2109ea113c2368df0889f227c681891f10ce227427a85270a52113cade80e51b221fac17d87af1afd104e27a88a11be21194681889f06c6149c29284131bf6065427b88bf10da23d46a348a19a06227cc2188a110da247c703489f9b7e340c27a846f09ea11d46908dfb1c0e065420b85270a4a13dc27a889f117529c63b08a7097fb1c542f448eba41e551244fc89d308611a46f844f59a063834703889f1bf6) (ReplayFast.packedGroup 6 0x2c925adcb5b00060ca45718b4717ba1dec552831b171e05b4493938d17792d6e5a381e917ba2ebc1938b6b31de0c8c5cf4b47968e4e4c5714b47b0e6617c94a8b47309e2f5a5a3c003154a2ef40508b9f2b7e2f92592c32716d6617c5ee892d05aa0b7416b81e931c22df2564c1db09ca571a4d8d6fb1a2646c24aec6bb0ce1250e008801b043234fa497c763265d234ec4595c504063e0205dc92b017644d243dd6ad0671074e09481d2902f05b438988d28d0f03ac34347fb8e0e07a23cec589238d1b1ea8b96fa8d0f160ca88441f883e36321b8c2812cc200cc1058805101620248fb88f111d20dc47928bf71e510dc61408371212624bc84743719e6a0bec1b8832a895f409c7688fc9204640a4b3f91e92b3511feb9a852287bf409c9f0914687573d74316887a84f70f7c13d82870755101e78e8708838b0764050847e821b043419481c483a308d42198ef90f5d07160869393021a100c50981b482fb181c8d3410d821a2efc592410db0be071419181d116b6000c193831b171a05b45b48b9d15460284510871f1362137c4bf81e90faa1e3c1a1973b10ba0434085890f02fa1e6405e9241095e19cc35486e90b7a205a0becaa3136626bc5ee94f5128602bc058844902fa221a0e8c1c530be2b820e2c4df199a13bc36381e90e3e07449208f49159e071456b98ef0d0d071633986c703d2071422a8add080e1a1e1918ad483a3137c29a8ccd09de1b1c38f879d15ae071422a914d03a211a4343479d89de2b8c26f8ccd00062a1436381e90e3e05f43fd8f9703a31d3c3ce925d15a9071629a86c70e3e07143a792eb0f3a4fb456a914d24b907164ae95eb0e3e13640dd81c515920b5436381e900062a140f086730d463fdc0e88adc959305940b08a2b810232b2363c71f194d05f65df800309be1b3c2569605154605f45ad8b4715c21154a2e93ed191e2f8405094df0ec61dcc0dd81c7171a2b245bd83230d8e1f545b482f9145505f65df86cf2c0a100c26f817d065206d25dfc4df306d1bbe95c8fcf0ddd2ec69d488b5272d2e8628d8981194d1ad63c386b529352e469c98b9c96ff13cca2196c894a329447364b55b062189c7c597c08817102c1f14b398006005c5bf417d82fa323a572d3250cbe4c5a557d48b2471117e22f82d0928315c436689fe8e074bac3814397872e25048038a5306ea03c2553c453221529de13e8cba923f1d8c48f4a718b1248c20d3c6bd034d2896be28cde80fb178403e49bd8f2630024bfc6991909251607e8c7290fb010443e47db8006005a2ddd2eb0b751f1e13b918e807f00fc8ac4031806254ba39fc3630e7d116e31e845a8e2f0cf438b479583c23d9a3c4c4532069048e00b812285970504165407f874e01fa322c5c52319152e21582c918f50eae13e82891e790c061f280c884f73e9486c827b07bd02760018b5d15222d7c04e8b6f16c2077c3c48acf068a13cc8b3424980fa189a0f9d11b21e25b147f341878602114c0c38edc83d70eac3e341e983d207cc5aa81eb049107ce12181e883d71e5457287db17ce07ac5ef81e903e61ea4322854b177e50b45f144fd9b565eba0f4c1e903d62f7c3ca985f09f91e560f5939317bd07a63ca8ae503d607a45ef47958fb62f9c3ca8bbf049a062c8798ba103d62f7cadf8c3b17b11f6e0f5985f17bd1e564a281eb944a07ac5f38ae50f2a2e444bf87da84930924553497f8fe60c745b647db9742289429a81eb12fd1e56512853503d643d418893ef174107ae18d8b9103d60c8c5d041eb944a2b940b681eb00062a9a0f5c33d0a6a1e543bd8a2515ca4cb4493937509be07ac5df80cf17c64f9c1289387178d1e565128ae50a6a26f41268799154e092c5d0879506362e440b68927177e146c05e93750fb621840f588cb0e3e4dcc257852529824d8c63b4a2586420ca45f38ba127de137c271935b17b113b6276975893571e1cbbc4945a74a2f7a3edd3ef17bd13f65f38ae5135613f45d8800317c62e8455393a9278e4f944308bc7177e215ca268bd9272e50dc12844fd93562f9c57284fd13562f8c5f38ba115ca076c9cc8945177d13f65f18ba1154e4ea49f28861177e215c27e87db17b113f627e944d27ce2f1a3edc7db272d26ae5d08bdf12ff43d49f7494589e6181c6d593be927f00e465f444784a6293a1c3c447070d222e9c98ad890771c3439e482580a2539a411c97f1a99205e05e89f88c63205c31895390a191df6298877d095e1aecb6f4817ac7e18c640b953902c618c494a847508e25f9cc078321062214b240bc6310e0e624423a8b6106221a52318c823102e11d431892c52006614c2348113090e07c423784d915b2329c3dc911520463e7c14283509047205c23a953902c5205e3838b61102e54e423897e73002603c2358dd310462fd488a4823a7e2063a40bc1630da7123c38346318c621a6ea9c86978ade058a318c7070b2a11d4a9b816287830be40f783c08ba316342c491b488ff181c59c445fa5e21b146a843eb989e095c626439f88ce486403f42218e8a1d24512800f04410da636988d0804b00944d582812ec5061e13e8ec682631e5c3a286971045049e6368cf3071619a438540b9ad023e0c89e915f1af2420a03ec5d50bb6000c00b81270dee1c2c17a85b1106e25e43f2815305ee01f4c54848f0f3e0cac0c38a710262)))) (q (q (ReplayFast.packedGroup 6 0xc12880170156017411d808503de29fa055c0132a7202ec89a80ab111502ee02d83c700264a540018251294a261c1fe824121da59da055c07500b6004c94a800304a20e9ca9c9135015606fc0c58235252a030413b80ba837f4a54089892f1045030689a8c948177617c19540ab80b601d400992950006094400b80bb0156010c04081ef018102eea6281bf0c660902055c00300b6004c94a825106360c5417d9539226a0f1ca52806d1a9a4c5c7f3833b1ee60a2c780907b21fa1d04887407580b60f1c009929500060944a52953900da0b544f281130f0259dc1fe9135176a2a6c4f98b9480b7004c00cc1130bd5004e00980032a7244d449580750032008c055967707fa52947099539002644d449580750032008c055967707fa52941c580030b62007400b8835056602e42c8805a8157000ca9c8013226a24ac03a80190b62008cc53801d002a005c03685bd015652944c383fd0a6e14c42b897d7106a622405c832706361f1c1918c5a817332b4c6440ab8732326a03ac003078e35dc6d185eb315259ecc2040198026000c00b9539226a24ac00c822b1b4617acc549645314e0ff44fe94a504a207b43d186ab0b42134a00cc0192a72004c49591350ae259141c58dcb0006005c04280b903e220543968dc72a72004c62b80032fae0e9c495913531ba01d486a8f06803354e422580131b9644d4001801700324d2458d80ab0d9e421c55585fd0bf65f5c298928f3112081c143880b1092021417388ef2fc902ae00995391aca000cb3b892b226a59146e583a7002e021405c88152fae1cb462b81e931ba0a1410186e1229244ac402846510e61acc89f4019aa72112c0098dcb074e24ac89a80ab0b5e070ca5280bb3136314c11d80192cee3ddc1fe83f9311203a425984c3139e355c62b8087110a44fa00cc1c300ba54e449591350006005c1788a310a62050400c872d319102aec0d80132a7224ac89a8003002e59dcb2280ab0173021440a89ce815759dca9c80131aca000c00b97d703d21b847c58591311101d61c58693064e6322016ceeb114a435a009c02d0156004c7bb85ab0b224bb40a087d705a1004e01680ab1eee16ac2f580810b225c2cb3b838b002625ec001801700ea52946c68f1b00b60e54886915304a207347429155069e0bcc928952c80eb000c03685bd00e902ae0168591002625ec001801700da16f437e869100b601d65dd8bbd153601d45da405b99663632016c02d025e000c016805b05e60944a9c82f5015608fc1748325064e0d2426240ab939e0c9c517405b802600b40018487054e2c5c00b9539064a0c541938c7d08fa36d4c64953b013200ac02e8081196e17aa016c01312f6000c01680ab00b65294709405b82b2303ca9c80031d56056c02d847c815700b40099539000616f40ac815b090211f426f87531d56016e6da8a45249a0d1c8b68ab6805b004c4bd8003002e54e403685bd01560eac6ab840d1b6a0424016805b011232b456c8a110172580423b8cb503e632745628c89268e0c8c62741f383ba07cc5638c9719165e343fa929683e71e4412b8c8700ea2b0a05cc993243e281c23384dc8157005c0368c15182e2ab403a8c0f294a32cc2208bed0c2e02cc3014075816a1874301405b8026000c00b9539005a196c09481e501123cec0118b1714ea07c41c58d5a805b020402e805b003a004c4bd8003045617ac4fe8a650a9e5fac13883ab182a305c5568c0518224d7c6074013810a00b402184a913ba2d840f980850bd612a4bf38a65008600b44ee830f1b46005400980032a720a9c3be87a304a20c9411a8b2d312a343403a80ab0966307c2e4968101724a9483f44a9810a17ac37c85a1114e07cc0428591096a26441158043002a09c425c8b60861f07cc0218085005a17ac11580150d321e5c4ee87050d820c5c5b041f385aa0214016c30f0bd6606c367822b008600b400a81f31ee63d14c0e8a3504e23e945148f6883e754e425490f103e6164488997dd1a4a2e92254c5eb073217acc0d822b0086123c7ed84a9146a164458b9723048112a60218015000601b40f9981d2d7609c4755833a861f17ac021848f269212d417885911b8505c68da8f2b20520adc8c4412590c607a44518b2517ca049417682f316fa2dac0b88b5a824b228c5a38bdd10c607a418781ed09522f3c5928be5024a13c43c38003154a078447d9271021204bc0368b6b107a1fe4b8d8bbd171e24345eb430f91462c945f28b4717ba049443181e9061e2dac33e888d16b50c3e4518b4717ba2c945f2812500062a944dd89b704ee1adc1878b8e914704945928be511462e7a092cae310c607a45928be5168e2f741908b9f064a2dac33e82dd024a4fdc5e78ccb17ad218e4318b9f13560c8457149ab90c62e7c5928be5168e2f744d587f316b70c445c749ab90c62e7c18e8b6a90c72d1c5ee8b2517ca26ac5718863125a138c5098bd690c7218c28e8b5385aa09624d5cb2517ca228e5a393b517b918ce3178a650c663d62431cb2517ca000c5528b4717ba07845de89ab1192233c3f0886311462b8c0508b5327522e7a5a9c003154a090cc868b529147000c5528b4717ba07845928be5177a26ac467886306422e7c09481e531ee2df4451832516d507c609481f0964b2d1c5ee8323173e2d6c34c879706522b8c5348bd709ca) (q (ReplayFast.packedGroup 6 0x1dc00180171eb211cc23a89ff083901de05e816300ee178402d86f30df217641e48003002e3d644ff842081331a3c33d853280ef02f40b18085078e0f2404083a70b220e5c2eb93a300ee092c05e809903ca0f5cb6998fd08ca109c49597b907ba2b621ebc24b013207942c88945000602f458b86470482005c32484f70f92058c2c882cb12821b3458585a30e464c9413b8421226a166c41185210ed102663238003002e192427b80bd090e2c5c53a893314fe250404c4397817a2c5c001859125da5c2c4188323063a4c5a05ec7d7054602f21c7d08114450a6649c89152b6502f614c824b0dfa0be40a08003002e164453e85d7017a560c13040bd84961bf417c80bd0e9a11d423692192746109c1cb40bd871e092c37e82f9028202f40af81d70dfa16f433982d50e9a164412582f9028229f42eb8003002e3c5c53686a9067e2174487893903d10e5e49580e2871f092c37e82f9028202f4966859114fa175c001801714a617bc1cb872f274618e4714938d071e2fac071438f9da224dc79440bd84961bf417c874d0b22050453e85d70006005c78b8a6d058a294c1cb80bd0f320aa416a867301020f240ad808508f20f5c1c781c72f520c34528842707aa4e8c194892b15b21f4c1f68bfb189625aa1f6cad919b20cfc5fc891d116a30f21ebca0908ba3f421c4c58919ad0ce6211846f08410b360ef81db1519087e4898f40835727fc7ac41a183fe16bc74085e9096a0df45409719071105ee0d0817b043e5ab419185930652000c12883d7067217743cc870b265e1c7c18b81ab032505ee19381a10646164c2b1856103fe0b3484382f9058a0fb411e899b08c212042d780fb0c2a055c416817a88c307fc84382f904323b4c24043ed847a0684191832703fe158c2b082cd210e0be4162899b0b26109a166c1a1059a091c11e893107ae1c7c0d085eb0f2e0b144cd83230b260ca42a1892b084e064a166c32703420c8c2c982f923aa1bdc4fe823d133618320d0c32307da17741c2831b0ac60c9c2308d5107da17741d382cd0e5e127411a85931fce0684a1d8403213a43f402d84d0893b11842b1831b064e35441d5446187da17740b1938d00b50fb616683230b260ca41f6879906a25f5ca1e985f14d2064a1f6c5eb0f2e137426f83ed059a0c8c2c983d72fae146c59443ed8bd6144497594da859b0c8c193831b059a617c0ff85630ac2421c2c983ed1b6a09ca1f6c84327960eac97584df02990b361eb8323064e0c6c2d78975059a62bc11e83ed2b562f421f6c91f29b90b362b18797275647ec166801d063609ca1ebc3a706a224642d78351074e17ac3cb83ed000662a402d93ad26920bc41eb842106b662c46e243ed874e0d442f5879707364e7c8ea80690b662a0c390832731e217aa1a8c3a700b216bc12396ad275a0d4461f862686a3016412391fb049a005c2f34317a75621ec00d84c880b3093400b83a70c8e13bc252850500b2176c2ea8f2f00fa3c5449e80290bfe106c34b4059874e191c252849d0b2650f418b824d005262a4c188505002e13bc3cc8a6908ee11f41ff899b02aa327c769812f07da016467086cc862f129424e93a3074e191c126801709de1414c188593287a00a42d898a90f3229a41ff8461226a5b4c18b876b0e8e128c0aa8480862f11840a1874f09be119c18b81611aae0d2c1a8449d874e60c43238505094a093400b879917fa17a43a385ad0a9e617c213848f093a11ac0b1449d893a31dc631454f874e1e645fe87470e3e1c843238505094a0e9c34d854e8adf123c0b1454f849a00a424098a90b62010c0aa81290d9114163cc8591165e093400b8f2f0a6112962e4854f0c8e0e9c1a384a50a0a191c126801715021e641d3854f0b920d1c252874717fa164c4cd84ef0ade17ec36583271ab917ee12683a708fa118400e85b100fd15be323824d002e2a043cc83a70e8e2ff42c9899b0b560d1cc1881590542119c1cd906d02ae5fa4b228ab4894b093400b8a8109de1e64381874f25d61c7c252848106760a8415a44a5b06215bc28b859329e611ec00a84a508c117261d38647049a005c54087990b222cba2a7c3a7287a2cc4323824d002e2a043cc83a7287a164c5fe87210a361dacc1883470a9e0c9c23d92610569153e19d82a1141513be2b585710ac62744ad444dda5d61c12269c1d9067e21843f19004898b13bc3fe4409894e53021f2c39107ca51820c2c0a116fd060e3a887590c8505ee001801b0046410c04c8183030a06ec0bd89e905aa0cac261823d0812266c2a28b4e898709449d597a713f110264f6802d065608d411e84091336056425785d106e11026195899b25be102489944a985461ebc195440785e23f6c1cc439598fe312458e89cd18c90d26587877086770a5c3ad430f9e5627c476842e7887e0b9c78d85b9134e285a173d1cf14a90b468108e571e8a40a4812884b1f750ace5428aa309e22aa2122c05f04890986324826084af4ed456c421d89ee1be49b34203925a2b820f9c23b12661c6a006c00d176d018610e806114010736aa492b9148106fe3d18406818303048828e7881830eb41dc90c481770c54b9c40ab8556317c8f840758b121a74bcd405b80b6004c94a8003002e094403a80c3272607bc997985f0ec61d941209349126652a4654832a80eb01d402d8013252a) (ReplayFast.packedGroup 6 0x296458a430986121acc242902910f216544a288b10d9e12c21a5d1ab1f3e1a1c8694031a04e1614367803085ff09dc466843085c700b486b8a7120d50b8615482bd22b23f6201ec5f7011a000c7098639007a0d1c14588c1071220144068809313a1cbc8fb87ed0fb223a40758231000a089417d818b052a0caa112d0d7005a41ac7758a712afa18e411242978c8e192463d4273868e0a5415e8cf723f65f0cc298398844b033c70941a98006384a0d1d85311ae57ba066c0cd20fd067e19e856c819b03348a3414594ee2404a8740cd819a3fe42c48f070896549c8fb984a819b3c1c17d85f71ff200e40468145229200a48a280cd21e25bec402880d101620248fb87d9109223a41178235033e0a7c858827903460cf40d441a3854a023401c88892a2a36120cfcff9028a452406690f12df620343f6803905f616247bd8285033e068c85887eb01ca548a0d1cff9050a49220cfc1a3028a45247fc808d0052451406690f12df620343ec8f7b044a1d342fb880523ee08bc11a880b10921f3401c82fb03160cac14e90b1052e067c155827305b641442dc83d6833f42c47fc819f21e10a5e7bd90b121e23fe41428029228a06a60d486e5228109ce15482ab20a255549d6912b116e3a320d4cff905c20f5c15482ab2aaa41420d1c14522923fe40468029228a033487896fb101a1f647bd82250e9a137c14285f7100a47dc11780390b120cf4125831d16de049430f863d117e1b5c2b6419f8cc2067a066c14505f6452401491451ff200e406682352cfe47dc4028de8819b45241518029228a02347fc80390b1206a47bd80cd21ba5ab4858912b04fe0d542ce820b100a203497d87d90cba08940cfc465227d03361518347005245140468ff90072162482896fb101a201c3ec87b3044a1d348a0832b0316067c0d19529014644d4067825f1d1a19044e78b3f012a18e406694170872224a12fc3bb02e508967fc8039228624ac91241a9a29200a48a28ff902b23a340d49051219205ca0d4d14900523fe4b56912b112625620a2c2fb1ff216241718f7b044a42c407c8145052e0bbc13994830cda0aa415e905102b23a3402784f50352201411a88112bc245143858e130456033c1d39244828b089485882e31ef63fe417d90f1050e4a9411a80f9053609cca41864d0ac619a4336923904be1c2c0a284b484bf3fe48788909228908961718f7b011a3fe401c82fb0bee16240fb828105fe195410592a5100a20244078235105e23a4acd914306d243c41a5909f227e20041ed860b04be1664024822520a10da60d28ff90b12082c40588f11b760a841a3832b22821cbc37583890d0a187c3c5836886973fe414082e31ef600e42c4820b101223a4acd846722850b8e7fc828b254a0fac1c9823505f60d2c17183ed131242c21f6d261052a43c4370914085c73fe4460880b11e20a2c2a8818b1ff22304405884905160bec397832b18ba0bec85880b72a760a5415482e321e10e4e7fc8911227d0d2e7fc88c1100a20bc1a3834d06960c8c18e90f107261e0c89f43939ff20a2c93090b101d636b415482ab20a20e4c57b43eb9ff20a2c34088c087af44ac8a2889319790efe9b4948d26550cde2388f72803f0f0c19b801f1dea0efa1e6c4f309f90e5e207901c872b1194250430b8e0e45f41d58b6c80270c8c0ac804302aa000c2d8884f01120174094830b0a8e004c044805d0b620944b2188ee8617000c00b82511df223ba009c51b08e611c4009870722fa224c1ca41898b621dfcc54818885bf2fbc76442d79e2645bc2079160856f0dcc70f42618f762e72124c3b1220106ae72c8ead1cd638d20a4c10d2f7901de323970a805301dc05e8591029216b42f481ab02c611d40148591029201dc79f41ab8b5a25ec03e82de829301dc05e85910292058c0d58249096906ae05e814902c6123c130905120ba3b7c82c904d1f763d442c783a9050a21dc0ca931920be119482d4149829206ac03b8475017a0b5c4d241ab80ee11d413080bd0b22010c044805d16362644828905d20b241347dd91d107524f8413c9048829301dc23a8261000616440a4804302aa1f940d580890efe14c437c86f300ba206c185846d20a2417482c90491f7632bc82d414980ee11d40018017017a16443f289a50df21bcc15b85af096a2874123829f02910ade03b8475017a16444d289fd0df21f947e78029132202641cd8441056d0cc6152973885af1bcca6e426180ee02f4130816308ea269405e82611f9e000c00b85910eee02f41308163041a606c4fe86f900ee11d4014809907360ade2de8ba9024a2dd45d685a1174e187419886b90f221c34468426180ee000c05e8591091e1f94c5482b704c201f429884c900b5098605e80770b221f9415b80033152123c00b98310bd632e49d18260856f000cbf588bd088109862c885e90b561c2c31c983109920ff489a8ab11e4640848c082b7234d0266239983680ef01dc23a800300ee0b5c3a487450e2a026400b80bd1eee191c13085ff145600a216bc09900ee06ae2c8812f262e197c35340998de61be42f085d900ee000c00b80bd0b220e5c02d81ab08ea0f341d3847308ea4ae408981290212000c00b894d08da3824c0d809904a207b47db8164813344d462a8017048602643dc851907d62d3c5bb82d723150e5e37986f90bb2))) (q (ReplayFast.packedGroup 6 0x7566ef9020839345bcb569062836b081c4d8896e83430d8c000418f985a4974617414583aa067489482d2826b15941db81348277161c4858e2e824f5e1c31f4115a0763b5c20a8ffe81ff12ccbec898509ca2b9a079cbbb282a2e52074d7b7024a181c1fa892d174503862e381e881bb181c27e40c994b23cec0ea40c5a2fa1fea00fcbe11766129cc208bd280030334000806b08ea0314238846b01921fec00f848f08c1032636780e8818b11ac23a801f233246a432980c501ba11c436782e4818b007c23a846b02b20a8424f83d7273e0384ba68b5e80d70334000801f00d603141508159234a469c81083d10afa16e423a91a9068e03ecb5682c3250608d4238819d06e24342062c0cd000201ac06283c508ea03fc3fd40c5819a000400f911308ea11c423585a880d7007c1e4806b08e211ac230406b87920e9c150806b0d9e049a00fc047003e1b3c0798475023e04bc08a80c50192049e1ba92ed1aba191c16283da819303cc23a8047003e047c08a80c50b5e0dd40978471306e1b3c2f28fbf048e0e4c1d540c583fe03fc8be8069260605440ab80c9086e031208ac37308e260dc235847502521b3c0ff804731fa050c960806929e61d8c3b585270a162c340c740ff87a205648be40f3803e1b3c235849f08e260dc63b40e981ba45f200fc01f03d103762c986268067164c2f4401f88ea007c0ac86d2803f007c1d3847500661c1c53297e71232091c3cf8faa8067044c094801f08ea07fc02382d5054205440ab82f705e211acc5c91d508e2047c06e8c6f12c20cac08694df169e0de401983eb0a46365c7b8895d01d219ec29b80ff040a1352074d1d523f603fc09d4033838e2964202401f8066007c035c1e9023e11c4c1b847502520a8423582d5008e03741f682f705e2537c69a9449015629641f5806a81bb07fc975980f2fc63ce42c981a08157063c1b9895680d746bc0799022803f11ac2388475006607fc0238129025e4ae4c1b811f03d21c1c532801f2fce603c2c985af221a1364c57816503da0cac035857916820dcc0da863107f236ba035c59308d611c423a98ad0a9610c43248393096a08d41b984af036a17442e0805122d500ce0ac848f03d211d43834001819a0004035803320c211d483286dd1f76418c235905b0ca63b7cb7d880b11e24a34238905e806711d4035803301560a8414d80dd236a40a488d90d9055611ac33091a081bb0a848be829b04ee245c07481150ca6195406e4115a2fa54fa074cfe7028a3f62055c03308d603a436e80ab203e409c3298115115a237c478928d071104560558033075e0eec804849b1cad02ae01980e90dba072405540f3a1a60a0410240ab88d611d405581591c663a6c75196fb0ca6202c4788471251a3a7a055c46b00d61c1c5b68471050e444488a8ef72232194c05540e9806611d4035902901e645f40748471235d03ce12f81591d4903a623a9029006603a40e48ea481d311d481480f3231211ac8d08359236a00cc2cf80471e564254b7d80a7100a0ebc97d917101d2259c02f899281e746d408a8f2a81bb11ac867403380d646c423a91b3204a424479396fb101223a4acd8864800f15f48134001819a000423a91a880030334000806b234a417481080070afe469c0ac8e9d006611c48d1904f0ece171c327400788d646643298673000d02ae363928c800f11c417240018ce60334035800105361c1c8be91131b9e4082000c673019a01ac18580cd204209dc03580ab000200e477b8edf1dd63c9c15580071026085a055d0d104ee1634105880500d6469482e8a77222501ae035827705420a9414d848f015641748898e9d2352434481091e505565614079846b233102ae24780ab041253cc367846b05d603741248fe71f763f64093901e84931634376820a841308247418e631cea3a5472b8e33055600e4bb891e72ac9082610491e504923f9c7dd8fd918de2112124c58d041620343e682491b124162124c58d0416202c42488f1101a1f341248d892b7242fa124c58d2a1e428a104c6e1209a3a0c124844d1fcd02ae247911b1d4a419486c91e5055602ac36794f322e208246c440ab86d202aa172d1a92346469c7918dc92119049e15586e104fa182c45582e480d711c4035848f08d61184001801700d6123c95c8fcf008e047c01484791f2a3e3c235983731fa04a42c9843123ca5e6424283a706e601e43e588b1093a3efc4c1914d0756049c91c8f8b01064bac1fb80e3036a5b9224ec6cf0c6212c4086900c890b047c0148003002e26443f288ef179631dc3418b4108ff31b41d54479803e53ca230d113005216a2218ce831d463a9474f8e9b1c6639a43708de487db04a4492406b87da1bdc001801700d50fb6001846b0b26005c03583ed083a04a4150806b0862011c709811f11dd10c637b834712f220dc195441d817a1db432386710cf6384a1f6c6f70dfe0a8407c8003052e31ec709823f07d70a8429182f12e6901ae1508593091e011ca79800300d603e417782972e1623bc709406b85420d1c0a88129008e0ad43b1876b161a5ce419581c700d50f6e30a85af03fe0a8407d81570c920d1c385819d1e2e440a1ebc2a104e60af411d847e87274eac00e91fb0536000c16487a7052e09421c4c47120450da6079846b23410c2614a8309203e04160829261249a) (q (ReplayFast.packedGroup 6 0x1ac479341c39e4638cc0db83b72af23b420bbcf2302ee06dc05e8f27076a1b3c1b1844b1da20bc48ea89511dbd05de3678f23036e3b442c7836308963cac0bb8e3305ea0bc40ac8ec1221254bc62e8f21249a3baa0bbc1b70d9e3b441db817718a23b7c9418eea83830eb441241b79da23c8c0008ec100d23cac78381b70d9e1b74793848f29e638cc25b81c0836f3ca40008ec100d23cac76888c12212202c47887831e423c1c2a8873708c63c92034c0291da2000476081c31da23c9c78380011d823c8c13f8eeb00d20eec1d78e3309363c4a034c66504023b442c18f070b2a00047609139128a0a7423486cf0fbe5a9c0db877512a2275c2cc859d1dbe3bdc7ac8f1300d24f7c98186fb0dea27fc17341c3838606dc78341c3aa22160c0dfc0291e4d06de07684691e4102de79284271e5224ac39b8c1880375f0416a81a32f82006c16a8bad0282300c05b41238c36495205bcb9315ae4ed41938bb2803701b405b8b930006006c54c8c8303be0d1443087e3252e2e9a05bd7c102820b5405b97c1037e5174be082d5036e000c0df98a90432048c24a8bad2f820b54b73801b243211140e18c471612310cc598c3683872eb49f7832712ad06fe31a80cb2f820b544b88440836f5f0400182d52da648e44b68773036e14aca51806d15322e9c5d68c77165506debe082d50347050405b415d83462e1205bc12f25c5006e05b97c112ea18e451682d516aa16442c980cd00364bc40db829b037e2e9200dd7c105aa25d41238639145a2d54c18801b0b220b244e4401b8b261644192923927961c2c9d5817b003621ec0e1831705360ff40ae9135165902debe0814112ea093416a8c8d064e48e49e5826504a602dcc54862b00ba455c3258123019a06dc3d28325053a2cb40dfd8891b96221462b40b798062b5c5c28bb3016e2e4a0dbc975019a09dc20193e10c720f7c7e485f70896183a0d1cbb3016e2b5a0bcd64726ca027c302921a828f07640ef8b0882634ddc94b411794e63a541d78ea081d31b948d5401d803a051c1d1406b84e23cc47e3406595122acc55f8bb11575007e0d0801e80ab5f4c979401f80aa0e640988a0500aa0e640358003003e09049d780c71291007e0988003002a600407492fd00aa0bdc035840705ea1b3c8ab91d5247a06dc95e8b45112e0194755896b05fe0884083801f022e2614570413180aa0e6403580e925fa123c39397d301f74ebc120406b967201ac0228003002e0054304805501d20e641ba80450006126c24782f705ea4bf400a8017140a03ec67d832b12a6273c50b823b0fe103ee022848f0ad2271c07d81c7129e62b423485bb065501ae0af8b39280a015407492fd0006005c03580bd07a247541cc8e17135a178a035c06b0bb201540018017002a164c37f8903168a4af417b82f501d2464a035c015168a4af402a82f705ea03a46cc980f2e710156098805500d6058c0228b39002a0f249628003002e1c1c234881d03e203a4c0084232c7e12e428a8178826301540358163008a2ce400a83c9258a000c00b870708d2207458b8a7f090e07c407492fd30020c3434f813082f30d2c81141318936400c22087070b2a011400b817929f6271c1218131065505e68018017129e09440df83ef086901ae035805580aa011c022816280ab05e4be981a111f6121c0b18b17156a01520bcc70708ea302a074c1a101d101ae1b1806a82373e7c8d79023233604062c6838081d3000cc7b80e90b2a199408d82f509ae0404a96900b004615dc18389f6823703a433281610d3e32aa074c0e902c2058c58b870714ca050c6bb805481d363dc00a82f522e5005616982f505860bc4001801701d2079418c826d004600740bc8ec300060b4c17a82f1058603a418c952d05ee11c489b826f0ad6079413681790e3619b42b18571027a00545888113249a046c16a84df0d9e0df49668303074e4bcc1e28e8508765ba421682612f6e144c16b96830eea3d141848fba81d30b0c08d82d305e20bd40748a63063609ba074c11303460b4c17a82c308e20bc4926984102360bdc16a84df08de03a4290837304c20e6421685131a6a0ebc0f38f8920120a2c8b840e989be0b4c16a82f505ee046c17882c3249a11c40d1846f0a060da41d382d305ea0b0c2378113034611c4178924d02360bdc16a84df085a1b0c0748fa3204e15548da436982266104001826104a2144c21681251a465edc1d7801f03ce181c8b741a38586046c0d142c388de0b0a175c58d0f390b0e23884df05a60b5417a82f702263aac130d0c116d10186a52806084473ad47d0411b8b26046c3f282d3091e11c49d786ff05e20bdc17a8003002e14dc111842b1066007483a98271061088e16984710dfe4cbc05e82f705ea137c22b411b85a61bfc2c986f7091e0bc417a8003002e17842ec847104c214dc29987250e4620cc08d801b044626b41cc411ba75e4af499783730786000c00b84630a42046c1bb81e513ce3e3a130c2d3091e11c49d783c30bc21bfc99780bd0b7a0bc417a800304c2079418c8b110732137ca5282c284c3178416986ff0b7a137c30b932f05ee0b54001826114420b96bd98ae085873aac09282c315210986092960f04c10b4e4fd84710add0b0e5b495b116c5092688b9101075e444a104c3bb204108167689027082e408a0ffc49b2011) (ReplayFast.packedGroup 6 0x26e2067c0592df6201c3d98589002e091c31c8e411f420464a0b8f892d5a3d4203ac0b9022201d402c8017164e627473a80e5052a033a03ac0b900b200e403a4111805201f402c96fb101a1f3406680171d4a0444a79917100a23daa088c5e105ea2d7a05cc0592df620343e68017051609fc08880291d4a3dac05c804f20c9044603e80592df6201c3d98589019a091c31c819f2d5a0444a0b854d20ca412436781b58b2a25120cfc07d00b25bec40387b30b12033431c80b91ad2044611191b311ae1654c29894481732024474880d0fb2016401c824704e60892043d8d1039101f61b1801700b255e425e841514c1005e1268017005201f424780cd01720e9cad4808702220564021815512f61dfc60f968104ee5a9c3164111810e005c247844b019a044431c9681007a409a088c017049a02e41d385b1005209dc6ab8eab019f1c74177870a810f093400b80b9074e01f4c1898a9091e112c066802900b2100cbd6841524de24acc4483fd2cf60ffc31497eb233e12cc0218c570516021a05cc017091e00a405c80cf033e0444c44828b02b2315a0cfc0170172123c0bbd43b0199044600b848f019a00a4947844b06da21ac4748639022246d491890948223005c24780cd00524a3c225836d10d623a406780b905160564074c6391f4648c47ad40cf802e123c22580cd0c7203a406791192fae183c2fb9072819f005c03e80cf0dc207a2074c0b9002e123c0669113019e0a1c6b293e0819f02e400b848f019a00a4c44978a8173005c24780cd00524a3c31c8059204e372c2c3886b016f23a49188fc8807b3a1c7e44017802e092c01e80b7017240840ac8f45204e001c89b8247049a18e402c80cf01d240242e688d911c22374439881110de23a42c380cd02223eec62994fb275a0174261985305d20b8470090288223409c31c86b3071a57dc80f811108c60812088d23524625f7a067c017007a02dc05c8159226e091c31c849b2d5a03346e595fb1f7502e681081d5075e07fa05bc03d000e005c0ac9137048e18e405c8fa3234e37a440387b3016e0ed41d780cd093645ba05bc969016d02e631c8059019e3f7c05c40cf807a001c00b93a302b6056489b8c8d048e093431c8059080610540668045093637a440387b301d217341d380cf2a6e1dfcbba904f0ac25912074c599275a5a0a067c49b28fe0e9cb0295370f3e39f205cc03d002e056489b863900b235ec7ad908d1bd251142e5880d101217cc2f886dd0daa1b8c474886d0c22246c088873c807b46c401e85f7212100f684890252362005c0ac8fa1048e18e402c94452362621c20b803d235611bc8d940078b06001a00bc0b9019e03a4124824d191a02e41d380cf019a455cafe8247000205dc0228017315239949714177991a01b4126824b03d248e47e297b50f1a0784256854111921f8406d80b316922d32074c49b0199033e05c80cf01d212f481240e981720ed481080b9097a033e1b18059082a621c1da91a68173091c31c8059019e03a41b197ab2f5a1054c438a67100e1ecc05c40e9819e18e402c80cd01d2445c7f38a0d007237a488a880708de1ecc8be854c81d3033c0668c8d021a57f40f4917d08de03a482740cf848e18e402c8177007240940678fc882ef05dc7e490932122160c6f4957b288905de06790251fbe46c2067c0cf204e25542cc859f275a3eea067c5832d1a202440388e90f6648c405cd553016f505c0e44095acfe3f22039ca9727de2a8a02cc0591e5606fc76881b72af206dc1da8f2280b301cc0db8ed106c6112c33980591c66025413b828722120c3c77b80f905de02dc438880f052e06d205bc0591c6602dc0db409580b238cc0db8095101a21bc05bd67d1e4502560db95c51da10166791867300e618e40db836308963b440678ef702b23b0488481771e4e02e47758637012a01644424095819e3bdc05c8eeb052a01cc0db8ed106c6112c31c8f230ce6056488481771e4e01f47608347016e379c44289112d8a273c1d38f21080649bc04a98312cf502e603981b71da20d8c22586391e4619cc0678ef702b244240bb8f2700fa3b049d183470fb600fc07780eb05520ea41a887d105f23c4c201926f12560c9402f80b882ef1b741da836e819f3c8c76881b7050e09840678ec100863c8c3708ed1050e06dc039807d12f62db4789829b0752314477540cf9e461b8476881b700e626a4793807d03d101ce0e18f2b02ee06dc768858f06c6112c1328e3304da08740e089971e262034b5687cd1dbe013c2978073074e5b7406785eb04a21b3c0cf421d82ee000c10e426d80063b440e18f2b050e05dc10e426583863cac768826504da0a1c0ac8ef684db000c13281c31e5605dc0db8ed10b1e0d8c2258251067a056477b8f230dc215b2132c1b7038644247688f2304ca016c201968084cb3b440db8261aa9a3c9a0e1c1c31da212f40db41c3836e0d8c495874d036e3b441de800302ee070c10ece131ded070e0db83630386100c02d8f271da2163c2258207100e1ecc10e8edf2bf23c8a10ec1b706c63ca40e1840300b605dcb56889308b105de0db8ed11e4605dc3118f128403000c2d8417783863c8c76881b7040205dc77b823508663b440db85ad2d2e016c1e3843f0c6a100c1f3821d0ede3caa0bbcf2302ee070c13083c70bd509860db8ed10403))))) (q (q (q (ReplayFast.packedGroup 6 0x2a420cfc003152506560018a848323000c54b418d80062a520c2c7db0af105ee0018a9c82eb000c54c417180062ae20a6c003154504ae0018ac08237000c55e411980062a1a08bc003155104460018a8a821f000c547410180062b2a07fc003154103be145810081d303fc5ed898517a9039e014870880d312d401bc02902f5001e2378595128a11d4016836300d211a482280071f3e46b48cd8205006e5bec13f97311019001e05e8417204e46c48cf8fa304fe001c89d40d3863a2b3a068c295163d033e6408c45046631d2060c0050bd502e689382812155028e16e81e8812b030485b90af076639c2043c19103c501f6095833f03be2af203ac1e1028e4e4c6224067a66a500a031c1ed0d7e128a02fc75d053100e60508058806b076cadf8bb1081e4fe2019c373019900c61ea8bb0803b2eb45c98cd127dd00462f089728013000c004804302aa1dfc18298a90086264c02e8155029e05642d8829b155e2bc2004c0030012100c06685b1097a01643f590271c423f22004c0030b62100c00280090bd608ac00889fd14ad004600285eb000603346bb805f1dea4a3c02c873f3082093c433825123ee08d400882771aae005e178924c80235a0404a902680130334201987308fa367c5228481232e147428184450022002406280030b62033400282d508425f2c00b801d05e203d43f483b50821007614a8270802f0d3c17982ed0855004600185b12902103418a827480133e848d996c5204900160048639000a016400b80290022409c10290231cae40a48f28e2311da1f644378063003a0654a948fc880230024014805900fa00e42e8968d101a1f64008810d003a0654a94909505161eda008c05900fa002401485d12d1a20244748001019a005c0028639235a3a7c7cf908f246200441d38075019d004600291ad00b218e403e800900521744b46880911d20004847923108063e7c00b8e9f019a091c28b80112756417c027803100ea53f488a4031801201f40008029000a593431c85d100b25a3440488e9235a280c8c180cd00621b3c08d8009002e00143238497138500c60048029000a46bc8d6805900fa1744b468805019a00e40fb863929e600cc0f4916b0b320d5484785f72d2224da00ec009019a123c0008e29000a18e47cf8f451f46193c7d24005803a07dc00b800509be0024126863900b200a403e80390ba2033400082071f4639047d28805101a20248fb87d911d2280c2318f9b1f3a0d643298cb11eb603a412586490bee0234b3f9527100624dc39a873100620284069803515aa4c9c283803d973a63cc5cd40358c425fc4b1588590b4a22ea018ca970916028a00ec017000a3d1400083631b96395c01a90270c7200f2002c017000a137c00480590052472c00e80311c063a8c81391b503ee01f42e888c1019a2014406841b23ee47e444e87d9230e169c1ab88f7011e034c068818d00ce1f0c0dc90931172226c4298d792576551cab685f9010e5bfa018c01d239600240148059000a137c31c8031019a106c0b880b9288a17d42fb9088817316148e580590c72350c72b901706ae17d4260923502ea023c06980d111ca06348fb91f9113a576c1f18fc903f608bc785871900ce1f0c0dc88b91136214c25f8087a7ae49641c3951a80cf013407387ac806318e4018401d800a0072018c07d0079007612584df172a4fbc9d18bba800b002400e8ea300b200a481391b50ba20a2c460880d0fda001405087b0803b04240048059005210540668593010e40a472b902108c6407c2ad90090b5a11e4a7983c300ce1e7c00e88690061021e0048059082a03348e580290c721624103880b11e202e404389370ab217dc077800900524252077c28b0d1502e6752846312223a6a043c00900b210540668029010e425423189112115021e125872f0b1201648e58207101223a440687ed100a47dc08484df049a549c17d808701722fac19593ef04ee4e8c0b187331546043c16a82fd01a6061205cc0090c92191c12584030052042426f8325264e115c0a687ef1aae0a2c0118613314e27b2043c0090c92191c084863901ca03ac17187ef052a058a004c0090c7246c481290910bee005c03e8ea1019a211cc90407ba0523d14028c0ef1fb10026028807d0002014402c807d0b7a001cb4688070f66033400b80870c7200247208f9d077660f405c807a801301640438111082e001c028807d2d1a033400b80091d3e118c74d846f0f063a92004c11100120eec088805100fa0334827846308de10b2004c05100fa03342de8009010d04460288059000e5a3440387b3101223a400b80870c72511491885531cd217341dd908c801302e400440b7822e5d32028c0171cae08240cf80011e8a033402c80171cae00bc12380070c7202dc102811908c6236480f835901da3f244288051009e044205bc247010e001c31c8119016e23720cfc0171cae01640438639077235b47e44119aaa6505c088d0092d5a3eea043d0270b0618e48d38059048e005c01c8ea3077637a408c8087100d01ee1b180011ee5002602c802f022223843f687cd00f201ec00495dc822318e42a681111fce1b948104111800e033e08480590b82220405089b9050a355c506846f222902e602c86392df6201c3d985890b9a154ca22880d0f9a01f40008039019e02e4ba180790142) (ReplayFast.packedGroup 6 0x2b5c9f28b9285731d849974197a2d244d40b8c12f309e617c0b8811327464e4c03f82d502122d8494a8ad9172a1f4c28c834310c21fdc15c8197192e5c6c65142b99932276c65241978b8e14643e98b950686217c47c885d121e5e3c47f875d0c32186c68c8b331496291c33f819682e301fc08993a302124a54092939305aa07bc0b88bbf027d05c656c8b951436217441c8c0518ca05b40b78c3918c213fc63384472bbd04fe5ca8ad9024a05c43c980a4812b09e404a407f825e09f4b43810903de4e4c08981650dde4a54c2f9837027e11c403f97c12fae2b646338c65180a1f4c27d971b18c10aae58e80a1023509f60f78043043a4cbc0ac87a90f36001402d81ef0a8a04bc2398de7061507360e685ad0b6a1c220cbc6772475042e085819684bb147c5a24259809e00ba118c23504dd04de09b8448811b187c059879103c2591cb3a84f101b100be2fb808d005e01e422487c523ee200c12e823084930924653418f8252096420c81af1689046676c8edd1d6e38ac4258ec482070c9cc2f832902322b544bf81190652091c08182f105aa1a640c78b7316ba2e6c272827d17321004c2085bd06a2111409296110eb2494a13ec4e5094e14ec12ac8c7107e0c6cb998b82831f2e7408cc32902060bc416a86990f2e25fc0c7827d25d61d3c380870d0e4216f4123833f10b2213443088cb0232095409293c7035a0aac5c68cc916f50aaeb4d84a715920aac5c58cc9186630c47e989fc85572fc46648bf284ab0cfc43088cb16ce2b245b44119848e0cfc42c884d05565a6c25382b915a2095457d8af502324f1c4fe8fd315e50ae65838b03278e06b44fe8b011fa62baa12ac33f10b22134a438255166e0ae417ec75d0f750aae57c8aff166a521c582427d85e20ca426f851b00b24fbc1378fdb04fa0284570427d993a4f1c644418f8d320d44af7410384fa01b434c87970e0a1aec36097e70e9e00540b1969d00da1a643cb87050d825f9c3a7835b074e144408180cd07360edc9cf91131aca434482e82ab031d09f634c87970e0a1b0438383512fce1d3c532872f002a040c8dd805b1cea3a0c0668ea51d46195413e89d900b10b964df8384852f056c00f403589d200d2141c349067501d60ef807480c70bdc031426f800a0e1208ccaed023104e607c8138844709dc34a41cb85061f9a0d7c15906cd059e14a8ab6827b2d04ad4400d801a072a078c32502ce04f405e82f9035e020404283c7091e0bf40789677070a016ca5280c3147106be0b392b705f1059e09e81e502520bc42f0801f07322ce439381af30ee26fc0b341af817a123c53d80f100b504f600280bd03ca04a409e417d83ca04a41d3800502fa02f409ec5eb003e08ac02892cd30ee04f46ad417d874e017a079c12920e1017e192800505aa03cc194939302fa07a4092805f035e5ef45248bb280bf07a49c98b9105ae05345b489f503be017a0d7c4ad0ace0784137417d824a03841948a5a81e700140f2801f2de203cc194800503ca007c18c82f127260c9416a8129035e239c8648297044503ce194800503ca007c9c980f303ca007cb7840f3824a0b5447380cd076a03cc0be853c848f091c1724375869a31ea1b5c23d0a9504d62298135154d086e10d838486bb0d74c094061a3aa01820f8d841273d004600881f081cf1e8c07342d78cf22da2069c32101a5023e0368125068a4fbc92e886110be137c3f1889911f20dac30e89df011e08a416b85bd077605d41b98425085e0f3a1b5c10d15b64c7c5da408fa7de043426f93c7287e4da44ef802f07aa023c5d993fb1781023e04784e311d6102a098c125026206545708adb15aa297c9bc413186d62e8c08b8bc902624dfa1b5c36b03222e5c5ce80b509e23f521b5d37f276a21845e28edb02990146014803f891e001402d8051007e09dc75580e5881a367a028c0e5000a0f1cb4b84070bd500fe24780cd01ca4a3c002805b08065f14919886710e65a048148f45183e4024028803f0906491c7dd4051891e0334002805b1e8a307c6cf8051205100fe24780cd0c6e4d247ec82a9007d039624780cd1aae001402d84032d02123c06683772f8a355c002805b080616f48148f452042267c1ba86e101ca4b4c1b5864d0906295a1bbc00500b6100c2478dc286eb1b84be283750ce6001402d840306c65a041d3800500b6002460343758b160014344890710de48cc201805b2a1640921b8c33301661f0a1b7c23d0709087e649887d043d0db6190907080fb1f6c8bf4003800601f2032c00300c901ce0018072859b000c166418980060622064c7db01910da63ed866a86af000c20e42b380060aca1aac7db17410d3e3ed843c86971f6c65943178fb632b2186c7db19510c263ed8b8686071f6c51342ff8fb6149217ec7db0a510b9e3ed841e85c71f6c4a942e18fb639b216bc00307490b4e3ed864485871f6c1f4429780062bc213ac7db141509ce0018bea84e3000c7e2426f800639fa136c7db142d099600198a884c31f6c49d425180062882127c7db0e4909363ed89d084971f6c27c42498fb62602123c003124108ce3ed8f58845f1f6c7a141218fb60482112c7db1e390876001877e8413000c42741ff80065faa0fdc7db1da5078e3ed86aa83931f6c29941c38fb63a02015c7db005507060018a9e837f000c54d41b78006)) (q (ReplayFast.packedGroup 6 0x60dc26f84fc85a727ac0db41d1812207bcb449837036e00d49d4886110ae1fdc9f289d513a62164356878f03be0cb404884df09f613f49348c130c0a027c3888cd52efe0c4c436867501da2cf49b7403581c20244c2f8385070e07bcb44837d006a613c1bb409d81220cf4c2f81d101390ab6089809083a361cc048418fa52a0242070d393012306dc048826f01c20c8c5b740e1812203840928b6906422ba4278831105a62fa2070c321159e2da4092861f09e2523c1b89649044e6414461857d24f621344c7898b25561f042cf804f005e07b41d380e107760ecc1dc87a305ee007c03181cd225d024612182ff09be2da40c78091031613941d8897f020609246044091831e0bfc26f809102060b9a048cb5d031e049417f84df16d20744048974b07c2138c1ef89e310c20ab41848c1c87c30bfc0488b5d031e049426f83df13c621841568c1b061318d418481e502524c7ca3a8241003e63dc78f866287bf137c5a941d194260ec20c7c2ff031e04345b0418f831e2da417f8b5d065249745b48b6d095a2b3c7df8b5f09ca0dcc5b381d12d49063e1d88b5d16d22db417f925d095a137c509818f18190ec65b483df16dd0cbe96280292fcd0bfe5b48243265a2d72169d32b118a241493a88c3109a07843c8940929de4bdc93194cf013e03acb3f95311041048e426879128121c4ca6794ef1176498c39c92c30caa048a057c6070c020b4c3c888010ffe1f3c3de82ff293a1ff405783e085ff4cac46487e1118622440f0809f2b1656c4b239591252d0b9e194824915dd0b4e2df861b2c210ac63d182f705a50abe05084c483a3074435082fe855b2da43c881e111961f8c44c85410a7e4a5cb23936909be02441d883d527f630320dcc71302da0cbc15682b1055e06e4b8b42ad8e260cbc45082e710aa0ab4a67434b80a2058a173c1d9102d0b4e2e2834b05a615c417343ebb0be2dba1f3c9bf03510f66228903c812b0254b6b4115822a105cb55438f89d20e3a1dec61d016a33a435c8169113e136c44c93c886e3187c61a43499e960a2481f4317855632843fd42c380da09f41b197d6855701b412cc27d077a3f9a126cd650dca633a11cc3cb199e386a112c27d0b024c747b941ad862e10820b7c5011f01059688c91b5233e1b7c1448da0816311fc6ab408f847a08ec96c86bd220501fe03f8348810f02848028b59015e02c48f2844880e70bc4c0d814102ca0aacc7b403d84b208e2018c791316a232447c87e11186213493d88cf02de13940f0861f01660dc411c92ab321a089ca7c9609009a167c2be802e8023049400880310226091c0478791010e1a6412487470e96278453284df034e16f42ef824d00e64cb4ad89609172e1d6430f8b4d07b20c6c1ea83f1007a2e0a043c125002200c4089808f0f22091c5d1811715ce0cb40d684df021a03a45e085c5115e2f4c9ba886110be1f8c44c88f9044a1a4412b8bc9016a591c043943e84af0d2c173422586e60494383971321f229942de812d04520b0c6ca41ad80622e8c008811327de023a0bcc24104dd023e0928247029a2e745708be10d3209243a589e10e0a137c2de85df044a4df40d6936510c22d4430e908107b22f141f38bba8063004408981250f0a1cbc0bc8ad504ae00c42148ad515c2091c047813082f300440898247024a1b3c0bc93b503220e0c5cb83e987c61ad45ca43e3824a1e141379387087e2e6c1ea8d868707523c46488f90fc213c43c2861d016a5274ad89675252e607c04f838282f3004408982470e5e1b3c092814d173a095c9bf803110c210a430e989313d622640bc813080631cbc0188ae115b609bc9c380e927dd00c69da8bc504de4e1c21f803117a9095e089801107c6095c5dd43e38022044c12380dd824a043406e43df96ba4ed4567413f81c20492002c005027d0b9600282e4852f001414b436f800a0dba098c0050261086e002821a811f00140474069800a01a202ac00500a9007e002801e859b00141664013800a004a00cc00500310f76002840680b7001402d4125800a04921edc00513790f5e0028c78873300141cc41d3800a074a1e4c00512310ede002877a81eb001407a40df800a037a1d7c0050fd10eb600287168457001411543a9800a368a1c5c00507150e96002967687470014c0e439d800a31621c9c00525d90e3600285e4871300143d54387800a2bea1c2c00518550e060028cc086fb001460b4379800a330a1bbc0051845070e30b899a835300140d44185838617fc0c243678d3221fa0a4c14917490d6e0e3973886a316dc9d64203821a0d4413980a104050d460c8892d02990d2605880da86872cec1ce433b802a11ea19bd3f1048d0ae611a82432c4608b2155c043092109f606680ef9d06446424791170afa3f9c88980ef223611bc13e8f7307ba5b1c155848f222e201c3d985cf09364402155cf730b2a3f9c36782ab128a12e2155c6cf0b2a597c4a290a284fb123c39d80efa22e3f9c88986dd01de445439b80010ce63f9c7b98d570db503be231911101de0cda0cbc46f306d05c6b3f88f51041018e43a806281334a5cb06896516c901fe026804f296d00360cb807f04fa07bc089983708e20e6c86485ad30625914006407fb0be0264c1b807f068e0ae48b4817127264cbc3b287a50f4224c46b298df09f60aac267430b9766) (q (ReplayFast.packedGroup 6 0xcc0ed808304de0034092878f027e07bc1a2885d10c2217c41f890f0fc623e4056820d01fe049c32180db200a1d740d881b30202024c0e794b7021e346439b8035014a04247fa923d16f1043ec2f987317810406006808304de0e9c092803303b61e3c1a280ad01fe21843f1900505aa06441328201111e01f416a88fd0066028c01a82db027e07bc1d380c11fea3b342558b7881ff00cc07f82d5014609c40d1803481ff617c08b81db027e024c0e0819b037a03fa056c03303b61e3c1a2885f11f221843f1813f110626fc0bd864301b6185c0568240801b0494137808304a20b5412a803305aa61cc036813f2726617c1d3800d1922040437889ef021e044456c86ad093104062558101022204ac0ed8607024d09560368033027e07bc9c9985f074e03040ef960d110e073c255825704aa0034a028bd315ba4f941bd4257b0be2f245e1867d038a324212ac43f306e106c863425180da04fc1d380c1222e064601980a302fb5eec01a4083810600cc0be824703d204fc0928191039e09443ae86d92d864d945704251806604fc1238125039e0b7401a8327006604fc1238125074e073c16e803505aa0e741a2831510ba243c37384ad18ee62f47b08732839f0bf414c4191810600cc0be81e90322073c01a80a304a1073e0c883a7010605f40f480c10ce604941378235073a00cc123813f062a049c1a281cf10c2216442f87f7109a23e4bc7861b20262b844d98be1171a19d439b940124aa50220c8c673074e020c019826f02fa091c0f480c119420e9c092813f2b6623fc4be87bb0ace06445e286190c362b8463b89af029a26cc2c2872f064e26fc01a849f0cee115491d838f17a90946092803505ae159c33e825115cd020e1d3808303d204fc1a380c1222d0716097803481070e9c0f4813f01060b540f680c124e23f3c92d8c7706220c748198b11006a09e4871408383da05f40f483a704ca08040e281090026078c03e836502d2071c097803501060b6480a8c21149a2b420e2c311024a0e9c10082d503da07a409f80c104860c7401a82d9055a19ccb1088fb059631dc5bd980d033d05f619081e9027e040c1d380c102fa445a0c8c1250de207a2091c0011aad040e01980a3016902be23783d2806f00dc1c94071864a03ca037c26706e65f3c09782570d4a367c16740398a1e0032019c0af173a4e4c08180af173a617c5d1812500de064456a8033172a07145c18315007200d2019c0af173a143c0198363084d00ce0198070820702bc5ce985f174601c40868b9502062b542758b9b06e6353a081c0af173a04349ce8b94816b0c9401a40af824a06440f0806f132a266405a8319062a0c6c56a8035174619f4a5d84f1147e18140338b950e1e0f8c5cb80af077d02d6092819100de1e2c4ca8999170602d4193832517462b54389894b038a13c4a47816d0c0a2e5446188c507c621344828b97299a1cf41df8655015d02d65c1812503220784038806f006a02d41948ba30e2613b4033938f172902d65c18125032201c4037878b15aa0cac0b68927271a2e52038c06f0d9e06440928b93075e01c45d1985f173a12b4c068125032201bc5c980711746617c5ce81e10ace040c01a806f03222e4c36780711746617c5ce832915aa02d45cc84ad2dd6231493a884305125174bc68b9a820701c41938ba2816b049403786cf075e2e4c0388ba330be2e742568191269e2d349af8b970c6a032c24198b1048101c6038987300e2049403786cf075e03045ca8607272609cc79b4071973a049403786cf075e2e4c2568191269e078439783d7119223e4462890524ea230c4cc96b5301a18fc3ae867d0e6e00d4192831515aa048c5c1406f83d226540c8812505ce2e6417f879103c202d45c982d3020610249af806d00de01c45d188c3118a2e5c459927504aa2b54278850d006a1ad43f993d3172a2e0c9c08b9b272e45d424994ae84ab05f49f840b585fe0b9c5cc81e90322049400882d505e20bd45b98035016a2b540f2831903a6007c5c197331082232c99f932a816b07a400882f5006a0bc45b982d503220bfc1738b99016a2e5c12a83e9174509560c881250492137c12a932a816b07a417f8125032207843c880b507060abc5d1835517290bfe17f81e885cf07a417382ff82262e72173c1e913fa0dfcc2081430906064409285350f2207841738391172e02d430e934d2cea01b426f92cd04921522173c125032207a4c20844502861afc5c982d3020601b45d192cd29262b54c5b8b9a85a72e4c0c881e902062e8c09282d3308211143ca845517350b4e5c9819103d204943c88b99094e10249af835d118e2e5c05988a9169a52941bf939f303615ca156c7b5069104fe367813e84f715943c4857a83d75bf40f596ee83a3189451940b988a602e20dbc4e10465063e337836081130a9c13d803480fb0174021807d01110386baa8946813b0c9c01a40918fe6014e18e80348073420430389230e8500d601a818f16b900d601a82ad16d900d601c803503a21e3c070809d065a06dc04881ef2d120b4c6088ad900a606f49bf8c0f1826216430e871109d633549b286d110d90b4e070809d036e024430393e505a62bd40298af283a30fac048403981c206dc048985f03a22bf40f79689007230620e8c035012203840db81df03de5a240e88ad90c0e) (ReplayFast.packedGroup 6 0x100c02d8027001a032a06bc1750806049416a805f0292617c18540cb82ea0b541a3803300be134c56b408faaf2035a013c03f0806016c00482f700be009c37d8699011d009e004803f0806016c0038035004e286402ed5791f0900fe0048a25000e00fc060800d20025e2c5d28207100a204406b8003801a05d4060815302b60b54036834704de00cc02f8075000621843f19297174e0b94065863500ba27a4110910330e60e2206bc1e9024a001c01a816f1f0a16fc1a3826f05f233dc11a82a904264154829403f80120bdc01f80290df61a6402f808f85ee0e6400382f102a6056c036808f07ce044c085403f801200fc0038035004e2864bc58f84804f0bc410080d68013040c0468103000e0144073803501b60a14095805d1396009c0048b43174a03341da8fa0804f001c01a828504f24bf406c8f63004e3db2073c70713c200d41908311184a039c0f59295198904ae58b8051200605e2081c007006a315c14282c2811b001c036800d2f1609f47eb808d12e9036e03680da81b328f46f0409182b202ca003c12f000d01060659201139e271c130400780da010416a82f300660bd40f4878f01b20244018827700a20ba4081849b294a045c0428059064a080c9979837000e1d9409892d90476157c4e7846306061b0c095842c82630a54231894e82571b744f6411794d606fa081c3a702ed0366048837301220e9c13b80d88123010417982f505d2014402f803303d20b54036800d15ae05d40a389ef10c21f8c94b8ba700c30184172404180a2010418b8103032e0242081c06d008209640288317063a00440188091078a529435181030217091c098409180820c74008827700a20e9c036825903d2093404840d9880602469f080cc808301040288079ac7e0c740368363012203ba020c04111fa014418e826f03ce044c44980911a810106020805100f10106193827700a2234c40687ed01b2033419281170082042a08bc8d3101623c4066810b00b2033480084bd099a44d462b98cd02c9042e495968080830164066804108ca12f4266919f0aae315a06dc4bd04f9036602880d900f301b41b180ef2c7e0034048831f064201e206cc0d90806014400480cd054e5e2c213831d06721194006889304de6104aff8439143d03662018051111e109c00480cd054e5e2c232800d03e2224a059c20104ca010c0aa80b303c5035ebaa90da81a70204110823b139e06bc186832a8167099402d802901820ea46388a6503fd028619f96070599027e0ac8050812309bc006801a811b090c0444079975a2ecc56b809114b9019e010963e80af090c03b403d848600ba018c26f005f0c8494a83a700ee0494191810b01ae00bc0ca8ae712be256c568803103d200f41888ad2807b1abc0f0861f01661e4419987131176104c46885ed11421f7441485c30b7e2154c86803d01b500c60178321024a4a54191810b032a078403b861f15ce174c56c80d715a21e440f683330f460c440318399003e0084158870915a6034c1978add15b61aa438988d52002019c56f84df077900be94a832301ae0494085879100ee187c190802f0d9e1e8c188831d073200843838709006a19cc35486bd0062015c29682b100f203645e4936907aa06da03cc12503ba1fcc1c18b888063045c15988bf031900be0ee81250f22187c19081e901420c8409581250c3e0e9c059802f09e2523c04899052c92089c4618601013e013c03c927b0f8a3bfc11b402f824a02cc0fc81dd0f22187c1d38333138a2e0401886af0422083c5ed808d1186232493d884d10da1f8447c82370306643406d94f90b8600ba046c12500ae2f049958c2709be15245e983e531fa2f241bf808c82570774092861f074e04ac05987c1104e20ac93d883f11961f8c4799813291e643406d82290dca1b544e289c11702026c04f82bb00fe04da095c1250f22187c050c1170566067c35780a1118622ec188818c821701dc08580d785da035a085c31d029a04941908ae10166187c188803516f604945f08785029a07645c68a791a3606e4a3c8063179902869538124807b00f495540678c3e02ccb249609044e5d940338db8810f278c43087e30f26021c0b589e310c21f8c3fb87930142042c04341278c0e076c1e641118c7621b2087d63f0069039618e826e81af0c74044c14103da05840a0925b05966214044831108bd022607c835106e901de1378077252a2d4203bc26f06462d5c1908acd01220c445a54021805201dc044826f063a1e8c010803502720eaa044c243002101de0b1802900020f1c02d807701ae039404440d7810206b203bc05b0002108403b8081069d01de014808900b60f1c00089fd1b3d000600080d680ab06840b140018b2601541a3848f06c609bc00093af00ed01561a38055006604943c983c304de529437b85d905aa164c2de960710be23e4321863f0c2e18740e48bc90c0e0dcc5da4077872601dc120410187260e9413a40ffa52a0f0207dd02123520a2c0008f9c80ab00a406080d70792068424781a900aa03ea06bc1a10add02b61758206814b41bc25e8fc0812b117ca414093812a15d2041cf01224e43f43bc8ff2801b07a400692950105003609f80832726617c1d380c104de00cc11a878f001a0494049819515ce077c1a2812710c2181c30087e301ae424449f90248127)))) (q (q (ReplayFast.packedGroup 6 0x266092803302ea2e9c03a8098815700d411a8347000a001c71d8f9105d60d7c0548d131486238c2fb805f100a1cbc8fb82b8814f001487d82792171020e041800514764272052c8a51d710256837967f21f502460028007030e02e409a877904f5020e13c81f480e7617c273854280bb1d8c3b289ad05c1001602e8005010601cc00081b531220c44a9640738106017401a834700e6355a041c0830cca00142ca826f0cf601740038475036a11bc0b180fd13ee0344183824108320caa041c08300ba001413780a705820afc15e8091008e03e42388a5911de590c0ab81448123020c02e80a7057a0aa401a80050002001c7148091015a0bc4402880d001a20443e69067014a0252048c0071c52020c02e826f014e0af415f823500660b5401a80050002049405693af05e2057c4058241078207a40eb88f10c2e19dc33e87bb0302024407a40a7800a493417c81a10675024614580071c52001400080ad100a204405386dd0121029e7218e191ea50296003906504be3a9204acfa5000e05fc246906881230e9c00080071c520a2c28989511ea1023e19581e51621022e19594df0155020e02e8035000a0d8c091405d85360a54004404f94b2148a024c38b004208aa002c049053603e4003804f05de1c741a3826f000a31b4a41924d2e6a0be42b5831906364b042919287047e0a0c29b87a1079e0172002c04f057e0d1c13780490106013c1a3826f009203e4002808b0716055c0968a5902cd022e02782bd3035001600383d300920a6c01a804f05aa042412983470066028442e8839052219cc2cb826f057a26fc15f80f90e3a0bbcc0d800d02ae04b44778a590eca19ec31784bb028a1d3c53481692e5a063c26f91350009020e090819c809f012414d804f00e70c4412180892905013e024829b006a00cc03991d118da520c2b585630636013c04180210719020e1d3928f0e0e04cc0518090809f00d409e8707009e028c5d980830cfa07a2039c26f0066012414d8007006a03e40398029251e022c1d380210716028c6a8831b0122023c1b54091800e3a0cabc87672095022e03980290b7a09bc01980490536001c01a822b0182354424486c131c20bec18c83370e0a250c3c0834510be23e49478235000e57340928207003a190c402861923ee08b40458467125612f405282872109022e1cf847680e7001c1e98049053601cc23692190cca5a9c14f830708e61364003831901fa19cc01a900104de08d401995cd0212094c0f38e8b024a2ecc3c9808b047608f433381d7068a217441c829112ea268c00e408b840e55e456b8bab100a236c5d84073800e0f4c0038049053600d401987070146444c13780f900e608ec11e836b058e0b240ce808b0636023e377838881174984195899b08ed01ce00396d30dde31da027c035000e42cc14397a08093012400480bd000e0f4c0048347009203f414e8007009e00341e0836d0039013e004834704de012405e866501fa0a74003804f2a5a5a54798831902be079c0f7805d9d160072027c2f10011012602783a70091013e0278049aaf20122027c0090092022c00381d1099a5b72024c009052a00d402e928f009e0e9c04785c10ece0124afa8072811f0e9c01a805d000e0f3c0b7928302e601ca027c009052a00d402e808b02de013c0b98073119a11f2045c29501220302039d05705163d3a027c009052a00d40b78007043e4a3c103880510220174045928300e60a2c7879057009e085c154924d229e0d640768851210901ce14a803501164a0c0b78007043e4a3c103880500ba28547d280731e9d022e00384ca80e7204414a804f0b3e085c154924d1efa022c7ab405d800e38f41458e92802738c4748967f1ccd00260b1800780e605640048085000e0d1c1378013052e01742ca80d3036a11a413a862f129d01760398159000e00d4874800700e60d1c009829719ee0172046c76504d223ba02ec01300020bac0038073068e0a5c17c82a903d20d8c137823502b2049401a80fb00b2144cb4686dd0b7e20147829064802701cc09282d5068e00ccb03885d121e1e4c137823502b20024042815b074e001c01a8a2500ba19cc01480d320020f9c10388051022004c0f482f90552023415a86a90dd216fc109957919b5023607e8665058238040b380c306d2573a009c073068e09bc003800900ba034c0148159074e00d436782f10d32074c195830d139e08fc4fb8cf32af2023413f801280bb01cc0ac8a2500120e9c003928f040e2014408805d012a0144047409582b2024617890da80bb01cc0ac8009074e001c02e803480e700240368259000e00d40398009002300f4008408da16e3b9c053904680e700c405182430065004e75d8f81014e3d3a004c009111e01141b18007006a01b4009814f08ea05640aa80ef08a60254182821c802700244478013052e04940f4800d0f16009e0ba82d500da0d1c172803313e62e9a009c00906c6001c01a806d01de1ed400981b50971004e0048b17111e000400f900303da05e2004c00902b204a40038027002600fe191824306220224006865680270494009800d011a0c2c0ba40278122010c248815502b2278480192c500e61c1c8e8802702aa01cc04881590e0e47444f08129008600d418892950412331469496ee804f04a419881c702f100260368009007e) (q (ReplayFast.packedGroup 6 0xf04162899b27ea0852009c013004a00ae0d082f1212d00960038013000a092436782d5068e00cc050885d10720e9c13b980105e24af48ea83cf004a19cc234828f011640c48078443205500961a38d992e72233423d4013868e09bc11d800704ee0be4009852307a603dc137821908d6011c01580970d19004e0028347000e09dc17c82c5055233dc16a80330142217441c885904de08ec196836f074e0f0471492bd076e3aac33984a9009a1ebc147829305f6293c05d859501d21c343aa8e5b2072001407581150026369c433882f04c6156432c811119b9004e0028bff1ffe352c7e14009800a01ec0664007800a408401a82f3000e0bd40f481250f160bcc0ad800d0066056417482d52c0e217441f8009004e2dd4106923d297e2ea2004c2f3064a0c9c174806d00120184085400985e60c94193815900120b94c398005024a0b5417980332c0e21641518929052a0cb417a81e90f160ba4036811700261abc0168f452052409c89b902508b6072a004c2f305460bd40f4826f00660ba44c691d5047615a44e782b7000a020404281250f1601b416a82610082045c00483d8800f00d409780068013001406a86dd072e4102003c035064a001401a826f046a0bd40f4800d00660ba416a8e29052a0a8c1938315000e028406a8009133a05d45ba8b8502ba268456b885d10c2026c0ef825b107e1f8c03f8448800f001401a82f503d20ba416a82a3064e035400393f504065edc5e08ad909e22eea003c26f275e32440f78b39000e0f42009c12516ee2e040938ad08017046c63581df252d00260028e2b1cc206ac72f8e5d1c9e38e440f8e4c800f475470d40058012004c002800100e9001600482770026001c0b193f1012611d480090c9004a0014005824306220c8c44a802f017d00160048013000a001c741827907e5002e019810d0026001c9f88125001209dc0fb85c11102012c005932d03be617c4f08ae10faa021a012c00900260094bc58ba5002200c411a8243012200ca049c0130189012e09287930b82220402581df01ba432c9e14009806a04bc009800881070caca038a0f06b50176c2f832b0a8601cc02e821905c501361a38141280e0dbc10d82c504da12a2009c01300aa001c02680012b9a02f49478207100a47dc2de812505aa0d1c019826f2c0e217c47c8235024a0014187863f2cfe024a026c025009a025202ac2a1006901360d08013824a0b540038055000202f410f928f010600d410582e905ea0bcc402800d006609bc078831523ee581c11a943b10ba2164026801281070014b2e80a9068e3e941378281046a0294041405580aa029a026c83f0099029e0128095868e001c86483d300e3035c5d2405580aa00d41518055006a0bcc192826f024a0bd4019800d05d20b5417583152c0e217442c883f009a08d4003966080ab009402a8469068e09dc8368007257a0b54038801f002a60040f28059020e080c5a7407184ee0b54003807101fe019602c820301c5015600290e8804b01940128011000e01540328025074e100cbc58031046a090c019817d0123028c0538ef12df64a8c04a406580ca0bd40038055080600941d3806504ee4f840d48235054238a4151928f041620148fb8013068e00cc16a83250142217441f8859062a0ba4026c767065a07a42e08881009601340ef94b70f7e2dc40b68ad080cb02441ee809100ca0094201803500aa06a411a80bd0106177c37b800506aa0fb4527824f0a6e1d7c1ab96671f31024602a8035080600141a381a905f208d403280bd020203c42af808302ae024401b821903e602ae1958099825a0b8a049c00520d60a0484a4091880600d402a81a9046a019405e8083068e0be40a08005280e031c06181fa81070014b2e8f8506be02a47d2828102e23ae2032c02500aa001c1e9405586e6009602a8025000e5eea02ac025006a015403284032f16020c002875704f5019602a8035004a019403ac029012101960068035000a001c049806503da0d3403181cc80cb001c01a80050126003413781e73082050c0654055804a001c02a402585aa0d1c0198065000202f40128075064a0a84193848121de11f428184c680eb019401280c10d9e02f400081a9046a100c01a809900ea100c0d4823500ca000405e80c10d9e009401a8099068e00cc16a81252c0e217c47c88611132215c3c986f70b7a00140928427034a02dc0e1864281330014b2e8f8506be02a47d2817118a23ae2012c3a3018202f400081a9000a001c01a8b21004a01d60f38fb9308100960028007004901960328075064a0d1c01982d5014221843f181a901320ba47ed407585ea0032032c403035202b40f3807501720d1c01982d501a20494b03885b120a218442b8005084e108426f83d52de228dc5d981250f260cac5278065265a02aca629851037619cc41d973881572c649cb8c7480eb03440d480ad03ce0d1c201800505f20d0c90c94530d9618d4055800701e600cc01a842708420c0426f899b07aa019403a932d1c3e2ecc63f867d019d03460d480ad03ce100c003800d01724322065c427001a1afc01a8005072a119c50c40ab88d602aa05cc1a1308202ae23480aa816f0cac5278bb3024a1084a5283d500ca4da4589939718d102b61a3803303520b5405b8125015a581a05bc007016d02b643087e3294a) (ReplayFast.packedGroup 6 0x540038009004200041d38025007200a45918012802b05f4004c347000e027c00481290012005400386f702120b5402a80330142217441c802d04a6177c0138357046202f4233808e804f177c2ec86f7039214dc127814a802b002408482d500aa001c01980a110ba20e40168253046201bc0ab809302a2157c00a805f008e012c0fd4015846200dc04880270132052a004c00701e2001c0008015043e00241d3800b817a00040054015801233bc0a08963048e001c05e8001074e08c410f802f00b2094c16a8033075a217441c801510be23e49d7804d0c2e02f416a80010b7a120469e84df07b624b432183810cfa0de2004c007017a013c00083a70011001e01e8006806b08d40728034811309dc11a8088807f09dc01f409384ee040203cc079006901de13b80e080d709dc0354005800a075200dc077003600d2048c1f300ed023e00284ae811b0d3c01a408b84ee04e2043c1e700ed021613b9738810701dc08e803480ff23bc03b407b84ee25d203ac27715c901ce4e3807680e3001460f406f84ee3572033c24b006901967fa803480c30e8c01a405fa80e01da02ec0052d61016613b8cf6809f0a5401a404d848201da025c0c700ed011e0618076808b00147f74041800a3b2201cc0051fe100c60028fc0805b0014146402b800a0a4a013c21900ed0056002828e8023001472b40078006004400a8035000e000c1558025814600ca00ac12f0006001c1378067000a0c5c192832700da00540128dcb004e26fc085402787960a748ea855d245201bc071402580da126ca52810a802b0c5c08e808111fa07bc7fa81970471001e00380030021004e002803304de028c11a8ff11f823b2416f8fe32cfe206409d400f800a3f9a003c007000a000c01980a31fcd001e01a800300ce00d400382a50006058a003c00500060cd40f44003802a000c002800d052e0752001c0030642004c02f8003868e00540038003001e1a64011400f802a001c13b82f90066004c09280030f2609bc01287450e92003c0134025802a000c18d8013000e09bc0ac815b004a289469e802e804b0804022888f00e223bc284818880070054009800700060bc409280330f260b5413b834110c2232c0ad82010656008c3399755149e531412389570a7e033a011c29702b22894005c2f10045000e00a800704ee0be40098bb302b2054c0ad8025144a002c017800300e1002e002812500661e4c16a834110c21f8c42e883900da09dc1298cf7051e0b9433e800a804b0cac1378045111e08741828082802b0d1c009805f0029008e13b847d249a00ba00bc0051b9500560028013000e09dc16a803304de028442e886110721fdc00a810902a2047c096828d009e296412981690342557c00b8023048e3fec17c802509be24b40cc8b18804b0014aaf83670039008e096826f0072600402e82f8802f001409681fb045e0b8c04b832b1d9e617cc878192802b001400a82d50066028442d890510ba20e41378013000e09dc95e955f024a005c339828f04a6008c34c8a0513ee2ecc195870d0e564b0c26f807312ad008e3398125275e4af416a80330142216c482826f07820be40a0804d280e1a841b78bb306565ce41c491950e1a255c9614017800a0054aaf8e29000e09dc017847d002e008a00ac00505aa00cc050885d107209bc009800704ee4af400a867308d211bc147906d020e094c0f38073074229ba00ac00704ee00b4011801505e245ca011c00519ee0b42009c347000a004c1378235010a05640ad8b3902a6001c13b802505ca00ac0c58a7b0192284c01180591f9244dc81383fb1c92113a015c0050026001c13b802505ca02140a9826f0066056403682d50142217441c802b0ce60a3c12980310d321bd4502894f136a042a018c00505aa00cc050885d107219cc147825304de09dc17c82b52996501c04187730d8a030c52c86a1030a253c22e938d07f500ae13b8025010a056c1378159074e00c414b802a806309dc512847d020a00ba015c27705f20214137815905aa126c1b994811d560194c2f89e5011a0caa012c15902b62ce41378c53047627a406989cf035e0c34195899b2e260092009c347000e09dc009803103ca04a40af9669015e097413b8129275e07940af81410632023c0c5802b01520d7c6c08f8504ee0794094815f2cd20054079403183ca04a40af81411672492c17c8015168900be00282771c6e3e14054835f005e161c3978867065647dcaf9402f800a38dc7c280a906be1054916402b800a046476a4025800a408c02c8f45040a2ee2009c34700265efc01240138056004c13793af140a0902015c005000e09dc1e082d50066091c1d6885d10720be40a093af04de004ca038253051e001433982d0804b0d1c002826f0066004c003827705aa028442e8839004a0424149828d0ce6094c0178151005500be12492f31b320d6c120402b84de0be415a92eb0105009600282d50066028442e883904de004c0038277275e4af412087730eda0094339828f04a60ad41249738804b1dcc13b92f32c860be415a832b04d630a433d4013868e001c009802504ee00ac137823b06de0be40ab8933058a08644cd80aa804b0d1c1b78013004a00bc01686f513ee11bc25483cf0e5216e4119402fa50600541e7402d9d56001a012c36f0026001c13b8cf705f2))) (q (ReplayFast.packedGroup 4 0x4003820100160064c2f87a12726122494a9003065e01dc29c8231009a071c042400b800e0014001800b001b0c8c19083111989002e11880070402099400480010016010c0d080b300fa400c03f400b800a00240018001000e2c5c005801d0d322784532806902f1002e18c81e531ee088a002c0050002058c0d0805c800b00240008007065e002c0028043034202cc10488928017018c0f687a3048a007c038400580a208c40008b170012001c801804d111e0012004c00d000e0004001800900f6003a004c0010006001c01f4003838a000c000834a8007014c01a809d016a000c0008007021e00cc006801b176601145d6893501bd000e003801900a608c400088fd000e021c0f780530106058c032807300da01e444980032f821c1c96287a1034e019a001c225007200c44bb80408003000c0148007045603041a3800100c203c41788009040205649a4865105ca008cb4b8cf48013000c0008029251e001c060834701e20184019822b0b7a0b54050801710ba217c41c88f900120424015802d03fa1954066805d00220d4c485812510ce1e4c59e86428013000401d82f101e2001c030800b164201ac1cd4007800e002401080130646014c03a804900ae02240584013800e0024010801305560144012805b00021084040808c8027) (q (ReplayFast.packedGroup 1 0x617c3d0939309124a5419792b902c6022c0424005800e0014001800d001600140048231000e00049f88fcf003a1a644f08a6500d20132005c0090006) (ReplayFast.packedGroup 0 0x2000c004800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37397 : (runProg 6 (evenMask 217) (s37397,get4 s37397 0) p37397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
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
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6321 := (m.poolC false [20, 39] [30] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h76 h84 h86 h88 h94 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37397 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R Z7254 u82 82),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4478,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5539,Z1923,Z1923⟩,⟨Z2755,(R (R Z6644 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u76 Z176 76),Z3656,(R Z7447 u85 85),(R u76 Z176 76)⟩,⟨Z1297,Z4728,Z1297,Z1297⟩,⟨(R (R u106 Z2188 106) u108 108),Z5785,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z2983,Z6820,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z449 65),Z3842,(R (R Z7653 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R Z1470 u30 30),Z5130,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2378,(R (R (R Z6074 u40 40) u70 70) u104 104),Z2378,Z2378⟩,⟨(R Z3118 u108 108),(R Z6981 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4180,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u79 Z657 79)⟩,⟨Z1770,(R (R Z5246 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R (R (R Z6324 u40 40) u85 85) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3264,Z7134,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z4550,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5577,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2824 63),Z6700,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z262,Z3703,Z7570,Z262⟩,⟨(R u94 Z1326 94),(R (R Z4779 u20 20) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2238 u108 108),Z5813,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z3008 106),(R (R Z6866 u40 40) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z492 106),Z3876,(R (R Z7680 u108 108) u118 118),(R u106 Z492 106)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5159,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2398,(R (R Z6143 u40 40) u104 104),Z2398,Z2398⟩,⟨(R u127 Z3154 127),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4215 u20 20) u84 84),(R (R Z7822 u40 40) u104 104),(R u94 Z709 94)⟩,⟨Z1814,(R (R Z5266 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2606 49),Z6456,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3296 127),(R (R Z7155 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,(R (R Z7292 u82 82) u118 118),(R u1 Z45 1)⟩,⟨(R Z1181 u85 85),Z4610,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2028 u104 104),Z5711,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6741 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,Z7599,(R u79 Z335 79)⟩,⟨Z1371,Z4870,Z1371,Z1371⟩,⟨Z2319,Z5869,Z2319,Z2319⟩,⟨(R u127 Z3051 127),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3994,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5190,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2479 u40 40),(R Z6204 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3202 u30 30),(R Z7043 u82 82),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4249 u20 20) u84 84),(R (R Z7846 u108 108) u118 118),(R u79 Z745 79)⟩,⟨(R Z1844 u40 40),(R (R Z5284 u20 20) u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2655,(R (R Z6544 u40 40) u104 104),Z2655,Z2655⟩,⟨Z3328,(R (R Z7190 u82 82) u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R (R Z7380 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1260,Z4686,Z1260,Z1260⟩,⟨Z2135,Z5756,Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R Z6763 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3799,(R Z7623 u108 108),(R u88 Z396 88)⟩,⟨(R Z1416 u20 20),(R (R Z5069 u20 20) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2350,Z6000,Z2350,Z2350⟩,⟨Z3087,(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4124 u20 20) u84 84),(R (R Z7769 u40 40) u104 104),(R (R u76 Z614 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5226 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),Z6260,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),Z7095,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4406,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1894,(R (R Z5309 u20 20) u84 84),Z1894,Z1894⟩,⟨Z2690,(R (R Z6604 u40 40) u104 104),Z2690,Z2690⟩,⟨Z3395,(R (R Z7225 u82 82) u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u1 Z9 1)⟩,⟨(R Z888 u20 20),Z4494,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1931,Z5546,Z1931,Z1931⟩,⟨Z2770,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2770,Z2770⟩⟩,⟨⟨(R Z190 u84 84),Z3666,(R (R (R Z7461 u40 40) u85 85) u104 104),(R Z190 u84 84)⟩,⟨Z1304,Z4758,Z1304,Z1304⟩,⟨Z2193,Z5792,Z2193,Z2193⟩,⟨(R Z2989 u42 42),Z6828,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z459,Z3849,Z7661,Z459⟩,⟨(R u94 Z1483 94),Z5138,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2382,(R (R Z6084 u70 70) u108 108),Z2382,Z2382⟩,⟨(R Z3122 u108 108),(R Z6995 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z669,(R (R Z4194 u20 20) u84 84),(R (R Z7802 u40 40) u104 104),Z669⟩,⟨Z1783,(R (R Z5250 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u49 Z2548 49),(R Z6348 u85 85),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3268 63),(R (R Z7138 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z32 65)⟩,⟨Z1038,Z4570,Z1038,Z1038⟩,⟨Z1977,Z5583,Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R Z6713 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3719,Z7575,(R Z272 u22 22)⟩,⟨Z1341,(R (R Z4783 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨Z3018,(R Z6874 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3881,Z7733,(R u106 (R u76 Z498 76) 106)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5164,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6156,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3165 127),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4230 u20 20) u84 84),(R (R (R Z7826 u40 40) u104 104) u108 108),(R u15 Z726 15)⟩,⟨Z1820,(R (R Z5271 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u113 Z2621 113),(R (R Z6466 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3300 127),(R Z7164 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R (R Z7325 u40 40) u104 104),Z88⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4618,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2096,Z5715,Z2096,Z2096⟩,⟨(R u88 Z2903 88),Z6747,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,Z7606,(R u79 Z344 79)⟩,⟨Z1382,Z4874,Z1382,Z1382⟩,⟨Z2329,(R Z5886 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3062 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4010,(R (R Z7753 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R u94 Z1645 94),(R (R Z5209 u20 20) u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2504 u104 104),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u94 Z3216 94),(R (R Z7048 u82 82) u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4316,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1860,(R (R Z5291 u20 20) u84 84),Z1860,Z1860⟩,⟨Z2668,Z6558,Z2668,Z2668⟩,⟨Z3353,(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z7396,(R u65 Z130 65)⟩,⟨Z1273,Z4696,Z1273,Z1273⟩,⟨(R u106 Z2170 106),Z5763,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2953 113),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3813,Z7631,(R u1 Z411 1)⟩,⟨(R u76 Z1423 76),Z5088,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2357,(R Z6012 u108 108),Z2357,Z2357⟩,⟨Z3093,(R Z6962 u70 70),Z3093,Z3093⟩⟩,⟨⟨Z618,Z4142,(R (R (R Z7777 u40 40) u104 104) u108 108),Z618⟩,⟨(R Z1733 u42 42),(R (R Z5231 u20 20) u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2530 113),(R Z6276 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4418,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1901,Z5419,Z1901,Z1901⟩,⟨(R Z2697 u84 84),(R Z6624 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3413,(R Z7232 u82 82),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7262 u82 82),(R u65 Z19 65)⟩,⟨Z935,Z4512,Z935,Z935⟩,⟨Z1941,Z5553,Z1941,Z1941⟩,⟨(R Z2777 u22 22),(R Z6656 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z211 1),Z3680,(R (R (R Z7471 u40 40) u85 85) u104 104),(R u1 Z211 1)⟩,⟨(R Z1311 u30 30),(R (R Z4770 u20 20) u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2204,Z5805,Z2204,Z2204⟩,⟨(R u106 Z2994 106),(R Z6846 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3861,(R (R Z7667 u40 40) u104 104),(R (R Z481 u12 12) u42 42)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5148,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u106 Z2386 106),(R Z6104 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3127 63),(R Z7001 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z680,(R (R Z4202 u20 20) u84 84),(R (R Z7810 u108 108) u118 118),Z680⟩,⟨Z1796,(R (R Z5256 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u113 Z2569 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3272 63),Z7144,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,(R (R Z7283 u82 82) u108 108),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),Z4586,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1999 u40 40),Z5627,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2849 127),(R Z6721 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3729,(R (R Z7590 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1351,Z4822,Z1351,Z1351⟩,⟨(R (R Z2266 u12 12) u42 42),Z5856,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3030 63),(R Z6881 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u106 Z503 106),Z3886,(R Z7739 u118 118),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5181,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4238 u20 20) u84 84),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u15 Z732 15)⟩,⟨Z1827,(R (R Z5275 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u113 Z2632 113),Z6482,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3319,(R Z7170 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R (R Z7355 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4634,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2107 u42 42),Z5722,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2917 49),(R Z6752 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z354,Z3765,(R (R (R Z7613 u40 40) u104 104) u108 108),Z354⟩,⟨Z1392,(R (R Z5060 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2340,Z5960,Z2340,Z2340⟩,⟨Z3073,(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z594 76),Z4028,(R Z7759 u108 108),(R u76 Z594 76)⟩,⟨Z1659,(R (R Z5218 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2511 49),(R Z6220 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4384,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5301 u20 20) u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2672 u20 20),(R (R Z6574 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3372,(R Z7215 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z154,Z3641,(R Z7425 u85 85),Z154⟩,⟨Z1285,Z4708,Z1285,Z1285⟩,⟨(R u106 Z2180 106),Z5777,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2961,Z6808,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),Z3823,(R (R Z7645 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R u76 Z1430 76),Z5106,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2364,Z6026,Z2364,Z2364⟩,⟨Z3097,(R Z6972 u70 70),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z630 15),Z4156,(R (R Z7781 u40 40) u104 104),(R u15 Z630 15)⟩,⟨(R Z1737 u42 42),(R (R Z5235 u20 20) u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2534 113),(R Z6300 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),(R Z7105 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4446,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1911,Z5438,Z1911,Z1911⟩,⟨(R u49 Z2701 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3451,(R (R Z7236 u82 82) u118 118),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R Z7266 u82 82),(R u65 Z23 65)⟩,⟨Z960,Z4522,Z960,Z960⟩,⟨(R Z1945 u40 40),Z5558,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2808 63),(R Z6676 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3686,(R (R Z7482 u85 85) u108 108),(R (R Z244 u70 70) u85 85)⟩,⟨Z1318,(R (R Z4774 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2230,Z5809,Z2230,Z2230⟩,⟨(R u106 Z3003 106),Z6855,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3868,(R (R (R Z7671 u40 40) u104 104) u118 118),(R (R Z485 u12 12) u42 42)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5153,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2390,Z6132,Z2390,Z2390⟩,⟨(R u63 Z3140 63),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4211 u20 20) u84 84),(R (R (R Z7818 u40 40) u104 104) u108 108),(R Z694 u30 30)⟩,⟨Z1800,(R (R Z5262 u20 20) u84 84),Z1800,Z1800⟩,⟨Z2594,Z6436,Z2594,Z2594⟩,⟨(R u127 Z3292 127),(R Z7150 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R Z7287 u82 82),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),Z4600,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2016,Z5663,Z2016,Z2016⟩,⟨Z2859,(R Z6731 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3741,(R Z7595 u118 118),(R u15 Z320 15)⟩,⟨Z1364,Z4859,Z1364,Z1364⟩,⟨Z2304,Z5865,Z2304,Z2304⟩,⟨(R u63 Z3037 63),(R Z6888 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z530 15),Z3939,(R Z7743 u108 108),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5185,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2467,(R Z6184 u82 82),Z2467,Z2467⟩,⟨Z3198,(R (R Z7036 u70 70) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4242 u20 20) u84 84),(R Z7834 u108 108),(R u15 Z741 15)⟩,⟨Z1834,(R (R Z5280 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2636 113),Z6540,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,(R Z7179 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R (R Z7363 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1241,Z4676,Z1241,Z1241⟩,⟨(R u106 Z2113 106),Z5747,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2927 49),(R (R Z6759 u82 82) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3793,(R (R Z7617 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1398,(R (R Z5064 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2344,Z5978,Z2344,Z2344⟩,⟨Z3081,(R (R Z6914 u70 70) u82 82),Z3081,Z3081⟩⟩,⟨⟨(R u76 Z605 76),Z4046,(R Z7764 u118 118),(R u76 Z605 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5222 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6232 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),(R Z7073 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4392,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1879,(R (R Z5305 u20 20) u84 84),Z1879,Z1879⟩,⟨Z2681,Z6588,Z2681,Z2681⟩,⟨Z3378,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3647,(R Z7431 u85 85),(R (R Z165 u12 12) u20 20)⟩,⟨Z1290,Z4718,Z1290,Z1290⟩,⟨(R (R u106 Z2184 106) u108 108),Z5781,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z2972,Z6815,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z440 65),Z3829,Z7649,(R u65 Z440 65)⟩,⟨(R Z1442 u84 84),Z5111,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2373 u42 42),(R Z6052 u70 70),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3108,(R Z6976 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z645 79),Z4172,(R Z7790 u108 108),(R u79 Z645 79)⟩,⟨(R u106 Z1755 106),(R (R Z5241 u20 20) u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2540 113),(R Z6320 u85 85),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),Z7128,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4456,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1918,Z5532,Z1918,Z1918⟩,⟨(R u49 Z2719 49),(R (R Z6638 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R (R Z7255 u82 82) u118 118),(R u1 Z4 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4480,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1924,Z5541,Z1924,Z1924⟩,⟨Z2761,(R (R (R Z6645 u40 40) u104 104) u118 118),Z2761,Z2761⟩⟩,⟨⟨(R u76 Z178 76),Z3661,(R (R Z7451 u85 85) u118 118),(R u76 Z178 76)⟩,⟨Z1298,Z4732,Z1298,Z1298⟩,⟨Z2189,Z5786,Z2189,Z2189⟩,⟨(R Z2986 u42 42),(R (R Z6822 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z3845,(R Z7655 u108 108),(R u65 Z450 65)⟩,⟨(R Z1471 u30 30),Z5132,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u106 Z2379 106),(R (R (R Z6075 u40 40) u70 70) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3119,(R Z6992 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z658 79),Z4184,(R (R Z7799 u40 40) u104 104),(R u79 Z658 79)⟩,⟨Z1773,(R (R Z5247 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u49 Z2545 49),(R (R Z6332 u85 85) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3265 63),(R Z7135 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z4554,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5578,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2826 63),(R Z6702 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3704,(R (R Z7571 u40 40) u104 104),(R Z268 u22 22)⟩,⟨(R u94 Z1327 94),(R (R Z4780 u20 20) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2240 u108 108),Z5815,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u106 Z3010 106),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z495 106),Z3878,(R Z7681 u108 108),(R u106 Z495 106)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5160,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2401,(R (R Z6144 u40 40) u104 104),Z2401,Z2401⟩,⟨(R u127 Z3162 127),(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4216 u20 20) u84 84),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u94 Z713 94)⟩,⟨Z1815,(R (R Z5267 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2608 49),Z6458,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3297 127),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R Z7297 u85 85),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4612,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2029,Z5712,Z2029,Z2029⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6743 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R Z7600 u108 108),(R u79 Z340 79)⟩,⟨Z1375,Z4871,Z1375,Z1375⟩,⟨Z2326,Z5870,Z2326,Z2326⟩,⟨(R u127 Z3056 127),(R Z6895 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3996,(R (R Z7750 u40 40) u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1629 u30 30),Z5191,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R (R Z6205 u40 40) u82 82) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R Z3203 u30 30),(R Z7044 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4250 u20 20) u84 84),(R Z7847 u108 108),(R u79 Z746 79)⟩,⟨Z1847,(R (R Z5286 u20 20) u84 84),Z1847,Z1847⟩,⟨Z2658,Z6548,Z2658,Z2658⟩,⟨Z3347,(R (R Z7192 u82 82) u85 85),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u65 Z127 65)⟩,⟨Z1261,Z4688,Z1261,Z1261⟩,⟨(R u106 Z2167 106),Z5757,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2946 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3800,(R Z7624 u108 108),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1417 u12 12),(R (R Z5070 u20 20) u84 84),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2351,(R (R Z6002 u40 40) u104 104),Z2351,Z2351⟩,⟨Z3088,(R (R Z6945 u70 70) u85 85),Z3088,Z3088⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4134,(R Z7774 u118 118),(R (R u76 Z615 76) u108 108)⟩,⟨Z1712,(R (R Z5227 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2527 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),Z7097,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4408,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1896,(R (R Z5310 u20 20) u84 84),Z1896,Z1896⟩,⟨Z2694,Z6608,Z2694,Z2694⟩,⟨Z3397,(R Z7228 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R Z7259 u82 82),(R u1 Z11 1)⟩,⟨(R Z889 u22 22),Z4502,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1932,Z5547,Z1932,Z1932⟩,⟨Z2774,(R (R Z6650 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨Z194,Z3668,(R (R (R Z7468 u40 40) u85 85) u104 104),Z194⟩,⟨Z1308,Z4762,Z1308,Z1308⟩,⟨Z2197,Z5793,Z2197,Z2197⟩,⟨(R Z2990 u42 42),Z6839,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z465,Z3854,(R Z7662 u108 108),Z465⟩,⟨Z1492,Z5139,Z1492,Z1492⟩,⟨Z2383,(R Z6090 u70 70),Z2383,Z2383⟩,⟨(R Z3123 u108 108),(R Z6997 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z671,(R (R Z4197 u20 20) u84 84),(R Z7806 u118 118),Z671⟩,⟨Z1787,(R (R Z5253 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u49 Z2549 49),Z6412,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3269 63),Z7139,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R Z7279 u82 82),(R u65 Z34 65)⟩,⟨(R Z1044 u22 22),Z4574,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1989,Z5585,Z1989,Z1989⟩,⟨(R u127 Z2841 127),(R (R Z6714 u70 70) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3721,(R Z7576 u118 118),(R Z273 u22 22)⟩,⟨Z1343,Z4815,Z1343,Z1343⟩,⟨Z2250,Z5834,Z2250,Z2250⟩,⟨(R u63 Z3019 63),(R Z6875 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z499 76),Z3882,(R (R Z7734 u40 40) u104 104),(R u76 Z499 76)⟩,⟨(R u94 Z1549 94),Z5170,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6158,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3166 127),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4232 u20 20) u84 84),(R (R Z7827 u40 40) u104 104),(R u15 Z727 15)⟩,⟨Z1821,(R (R Z5272 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2622 113),(R (R Z6468 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3316,(R (R Z7165 u108 108) u118 118),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3586,Z7333,(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4619,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2099,Z5719,Z2099,Z2099⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6748 u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3762,(R Z7607 u108 108),(R u79 Z346 79)⟩,⟨Z1388,Z4893,Z1388,Z1388⟩,⟨Z2330,Z5902,Z2330,Z2330⟩,⟨(R u127 Z3063 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4016,(R Z7754 u108 108),(R u79 Z556 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5210 u20 20) u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6210 u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u94 Z3219 94),(R Z7050 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4336,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5298 u20 20) u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2669 u20 20),(R Z6564 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3355,(R (R Z7196 u82 82) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z139,Z3635,(R (R (R Z7416 u40 40) u85 85) u104 104),Z139⟩,⟨Z1274,Z4698,Z1274,Z1274⟩,⟨(R u106 Z2171 106),Z5766,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2955 113),(R (R Z6788 u85 85) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3814,(R Z7632 u118 118),(R u1 Z414 1)⟩,⟨Z1424,Z5090,Z1424,Z1424⟩,⟨Z2358,Z6016,Z2358,Z2358⟩,⟨Z3094,(R (R (R Z6964 u40 40) u70 70) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z619 15),Z4146,(R (R Z7778 u40 40) u104 104),(R u15 Z619 15)⟩,⟨(R Z1734 u42 42),(R (R Z5232 u20 20) u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2531 113),Z6280,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z7101,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4420,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1905,Z5420,Z1905,Z1905⟩,⟨(R Z2698 u84 84),Z6628,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3417,(R (R Z7233 u82 82) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R (R Z7263 u82 82) u118 118),(R u65 Z20 65)⟩,⟨(R Z939 u20 20),Z4514,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1942,Z5554,Z1942,Z1942⟩,⟨(R Z2778 u22 22),Z6660,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3682,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),(R u1 Z213 1)⟩,⟨(R Z1314 u30 30),(R (R Z4771 u20 20) u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2212,Z5806,Z2212,Z2212⟩,⟨Z2995,Z6847,Z2995,Z2995⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3862,(R (R (R Z7668 u40 40) u104 104) u108 108),(R (R Z482 u12 12) u42 42)⟩,⟨(R u94 Z1529 94),Z5149,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u106 Z2387 106),Z6108,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3128 63),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z684,(R (R Z4206 u20 20) u84 84),(R Z7811 u108 108),Z684⟩,⟨Z1797,(R (R Z5258 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u113 Z2570 113),(R (R Z6424 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3273 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R (R Z7284 u82 82) u108 108),(R u1 Z38 1)⟩,⟨Z1049,Z4588,Z1049,Z1049⟩,⟨(R Z2001 u40 40),Z5638,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,Z7591,(R u15 Z308 15)⟩,⟨Z1356,Z4849,Z1356,Z1356⟩,⟨Z2295,Z5859,Z2295,Z2295⟩,⟨(R u63 Z3031 63),Z6882,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z3907 u20 20) u84 84),Z7740,(R u106 Z504 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5182,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6174 u82 82) u85 85),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3185,(R (R Z7030 u70 70) u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4239 u20 20) u84 84),(R (R Z7831 u40 40) u104 104),(R u15 Z735 15)⟩,⟨Z1828,(R (R Z5276 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2633 113),(R Z6486 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3320,Z7171,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,(R Z7357 u108 108),(R u1 Z102 1)⟩,⟨Z1235,Z4638,Z1235,Z1235⟩,⟨(R Z2108 u42 42),Z5723,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2920 49),(R Z6754 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z364,Z3767,(R (R Z7614 u40 40) u104 104),Z364⟩,⟨Z1393,(R (R Z5061 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2341,(R Z5962 u82 82),Z2341,Z2341⟩,⟨Z3074,(R (R Z6911 u70 70) u82 82),Z3074,Z3074⟩⟩,⟨⟨(R u76 Z599 76),Z4030,(R Z7760 u108 108),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5219 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6222 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3233 63),(R Z7063 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4385,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5302 u20 20) u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2673 u20 20),(R (R Z6576 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3373,(R Z7217 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3642,(R (R (R Z7427 u40 40) u85 85) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨Z1286,Z4710,Z1286,Z1286⟩,⟨(R u106 Z2181 106),Z5778,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2965,Z6809,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z3826,Z7646,(R u1 Z426 1)⟩,⟨(R u76 Z1432 76),Z5107,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2368,Z6028,Z2368,Z2368⟩,⟨Z3099,(R Z6973 u70 70),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z631 15),Z4158,(R Z7785 u118 118),(R u15 Z631 15)⟩,⟨(R u106 Z1749 106),(R (R Z5236 u20 20) u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2536 113),(R Z6302 u85 85),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3257 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4448,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1912,Z5449,Z1912,Z1912⟩,⟨(R u49 Z2705 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3452,(R Z7237 u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R (R Z7270 u82 82) u118 118),(R u65 Z24 65)⟩,⟨Z961,Z4534,Z961,Z961⟩,⟨Z1955,Z5561,Z1955,Z1955⟩,⟨(R u63 Z2811 63),(R (R Z6684 u108 108) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z249,Z3688,(R (R Z7488 u85 85) u118 118),Z249⟩,⟨(R u94 Z1320 94),(R (R Z4775 u20 20) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2235,Z5810,Z2235,Z2235⟩,⟨(R u106 Z3005 106),(R (R Z6863 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u76 Z486 76),Z3873,(R (R Z7672 u40 40) u104 104),(R u76 Z486 76)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5154,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u106 Z2391 106),Z6136,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3151 127),(R Z7010 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4212 u20 20) u84 84),(R (R Z7819 u40 40) u104 104),(R Z695 u30 30)⟩,⟨Z1808,(R (R Z5263 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u49 Z2595 49),Z6438,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3293 127),(R (R Z7152 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R (R Z7288 u82 82) u118 118),(R u1 Z42 1)⟩,⟨(R u88 Z1161 88),Z4602,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2024 u104 104),Z5676,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,Z6735,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z328 79),Z3742,Z7596,(R u79 Z328 79)⟩,⟨Z1366,Z4863,Z1366,Z1366⟩,⟨Z2312,Z5866,Z2312,Z2312⟩,⟨(R u127 Z3045 127),(R Z6891 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3963,Z7744,(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5186,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2476 u40 40),(R Z6194 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3199 u30 30),(R (R Z7038 u82 82) u85 85),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4243 u20 20) u84 84),(R (R Z7835 u108 108) u118 118),(R u79 Z742 79)⟩,⟨Z1838,(R (R Z5281 u20 20) u84 84),Z1838,Z1838⟩,⟨Z2645,(R (R Z6541 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3325,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R (R Z7377 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z1247,Z4678,Z1247,Z1247⟩,⟨(R u106 Z2115 106),Z5749,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2929 49),(R Z6760 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3794,(R Z7618 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1401,(R (R Z5065 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2345,Z5980,Z2345,Z2345⟩,⟨Z3083,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4121 u20 20) u84 84),(R Z7766 u118 118),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5223 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2522 49),Z6244,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3240 63),(R (R (R Z7075 u40 40) u85 85) u104 104),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4400,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1880,(R (R Z5306 u20 20) u84 84),Z1880,Z1880⟩,⟨Z2684,(R Z6596 u118 118),Z2684,Z2684⟩,⟨Z3380,(R Z7221 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3649,(R Z7433 u85 85),(R (R Z166 u12 12) u20 20)⟩,⟨Z1291,Z4720,Z1291,Z1291⟩,⟨(R (R u106 Z2185 106) u108 108),Z5782,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2976,(R Z6816 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R Z7650 u118 118),(R u65 Z441 65)⟩,⟨Z1447,Z5112,Z1447,Z1447⟩,⟨(R u106 Z2375 106),(R Z6056 u70 70),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3110,(R (R Z6977 u70 70) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),Z4174,Z7795,(R u79 Z646 79)⟩,⟨(R u106 Z1756 106),(R (R Z5243 u20 20) u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2541,(R (R (R Z6321 u40 40) u85 85) u104 104),Z2541,Z2541⟩,⟨(R u127 Z3261 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4458,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1919,Z5533,Z1919,Z1919⟩,⟨(R u113 Z2738 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3460,(R Z7251 u82 82),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R Z7256 u82 82),(R u1 Z5 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4482,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1929,Z5542,Z1929,Z1929⟩,⟨Z2764,(R (R (R Z6646 u40 40) u104 104) u118 118),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z182 76),Z3663,(R Z7452 u85 85),(R u76 Z182 76)⟩,⟨Z1302,(R (R Z4751 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2191,Z5788,Z2191,Z2191⟩,⟨Z2987,(R Z6824 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z452 65),Z3847,Z7657,(R u65 Z452 65)⟩,⟨(R u94 Z1479 94),Z5134,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u106 Z2380 106),(R (R (R Z6076 u40 40) u70 70) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3120 u108 108),(R Z6993 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4186,(R (R Z7800 u40 40) u104 104),(R u79 Z659 79)⟩,⟨Z1774,(R (R Z5248 u20 20) u84 84),Z1774,Z1774⟩,⟨(R u49 Z2546 49),(R Z6336 u85 85),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),Z7136,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u65 Z29 65)⟩,⟨Z969,Z4556,Z969,Z969⟩,⟨(R (R Z1975 u70 70) u118 118),Z5580,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2834 127),Z6706,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3706,Z7572,(R Z270 u22 22)⟩,⟨(R u94 Z1333 94),(R (R Z4781 u20 20) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2241,Z5816,Z2241,Z2241⟩,⟨(R u106 Z3011 106),(R (R Z6868 u40 40) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u76 Z496 76),Z3879,(R Z7685 u118 118),(R u76 Z496 76)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5161,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6148,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3163 127),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4218 u20 20) u84 84),(R (R (R Z7824 u40 40) u104 104) u108 108),(R u94 Z716 94)⟩,⟨Z1817,(R (R Z5268 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u49 Z2609 49),Z6460,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3298 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3581,Z7320,(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4616,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2083,Z5713,Z2083,Z2083⟩,⟨(R (R Z2885 u24 24) u40 40),Z6745,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,Z7602,(R u79 Z341 79)⟩,⟨Z1376,Z4872,Z1376,Z1376⟩,⟨Z2327,Z5871,Z2327,Z2327⟩,⟨(R u127 Z3057 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4002,(R (R Z7751 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5192,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u94 Z3210 94),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4251 u20 20) u84 84),(R (R Z7848 u108 108) u118 118),(R u79 Z747 79)⟩,⟨Z1848,(R (R Z5288 u20 20) u84 84),Z1848,Z1848⟩,⟨Z2661,(R Z6552 u108 108),Z2661,Z2661⟩,⟨Z3351,(R (R Z7193 u82 82) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R (R Z7382 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1262,Z4692,Z1262,Z1262⟩,⟨(R u106 Z2168 106),Z5759,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2947 113),Z6778,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z406,Z3810,(R Z7626 u108 108),Z406⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5071 u20 20) u84 84),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2352,(R (R Z6004 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3091,(R Z6959 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4136,Z7775,(R (R u76 Z616 76) u108 108)⟩,⟨Z1724,(R (R Z5229 u20 20) u84 84),Z1724,Z1724⟩,⟨(R u113 Z2528 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),Z7098,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4410,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1899,(R (R Z5311 u20 20) u84 84),Z1899,Z1899⟩,⟨(R Z2695 u84 84),(R Z6612 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3399,(R Z7229 u82 82),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R (R Z7260 u82 82) u108 108),(R u1 Z12 1)⟩,⟨Z917,Z4508,Z917,Z917⟩,⟨Z1933,Z5550,Z1933,Z1933⟩,⟨(R Z2775 u22 22),(R (R Z6651 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3670,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),(R u1 Z200 1)⟩,⟨(R Z1309 u30 30),Z4765,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2198,Z5802,Z2198,Z2198⟩,⟨(R Z2991 u42 42),(R (R Z6841 u40 40) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z476,Z3858,(R Z7665 u118 118),Z476⟩,⟨(R Z1499 u85 85),Z5142,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2384,(R Z6100 u70 70),Z2384,Z2384⟩,⟨Z3124,(R (R Z6999 u70 70) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z676,(R (R Z4198 u20 20) u84 84),Z7807,Z676⟩,⟨Z1788,(R (R Z5254 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u49 Z2550 49),Z6416,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3270 63),Z7142,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R (R Z7281 u82 82) u118 118),Z35⟩,⟨(R Z1045 u22 22),Z4578,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1990,Z5599,Z1990,Z1990⟩,⟨(R u127 Z2846 127),(R Z6718 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3725,Z7577,Z300⟩,⟨Z1344,Z4817,Z1344,Z1344⟩,⟨Z2259,Z5853,Z2259,Z2259⟩,⟨(R u63 Z3024 63),(R (R Z6876 u108 108) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3884,Z7735,(R u106 (R u76 Z500 76) 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5178,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6162 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3175,(R (R Z7025 u70 70) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4234 u20 20) u84 84),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u15 Z728 15)⟩,⟨Z1822,(R (R Z5273 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2623 113),Z6472,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,(R Z7166 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R (R Z7336 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4620,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2104 u42 42),Z5720,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2912,(R (R Z6749 u82 82) u85 85),Z2912,Z2912⟩⟩,⟨⟨Z349,Z3763,Z7611,Z349⟩,⟨Z1389,(R (R Z5058 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2338,Z5914,Z2338,Z2338⟩,⟨Z3068,(R (R Z6908 u70 70) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),Z4018,(R Z7757 u118 118),(R u79 Z557 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5211 u20 20) u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2509 49),(R Z6212 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3222 94),(R (R Z7051 u82 82) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z751 79),Z4374,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5299 u20 20) u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2670 u20 20),Z6568,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3357,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3637,(R Z7422 u85 85),Z141⟩,⟨Z1282,Z4704,Z1282,Z1282⟩,⟨(R u106 Z2172 106),Z5774,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2956 113),(R Z6792 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3816,Z7643,(R u1 Z415 1)⟩,⟨(R u76 Z1426 76),Z5104,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2362,Z6018,Z2362,Z2362⟩,⟨Z3095,(R (R Z6966 u70 70) u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z621 15),Z4150,(R (R Z7779 u40 40) u104 104),(R u15 Z621 15)⟩,⟨Z1735,(R (R Z5233 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R Z6288 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),(R Z7102 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4424,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1906,Z5422,Z1906,Z1906⟩,⟨(R Z2699 u84 84),(R (R Z6629 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3418,(R Z7234 u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7264 u82 82),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z4518,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1943,Z5555,Z1943,Z1943⟩,⟨(R Z2779 u22 22),(R Z6668 u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3683,(R (R (R Z7473 u40 40) u85 85) u104 104),(R u65 Z233 65)⟩,⟨(R u94 Z1315 94),(R (R Z4772 u20 20) u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2214,Z5807,Z2214,Z2214⟩,⟨(R u106 Z2997 106),(R (R Z6849 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3864,(R (R Z7669 u40 40) u104 104),(R (R Z483 u12 12) u42 42)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5151,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2388,(R Z6110 u85 85),Z2388,Z2388⟩,⟨(R u63 Z3136 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z689,(R (R Z4209 u20 20) u84 84),(R Z7813 u118 118),Z689⟩,⟨Z1798,(R (R Z5259 u20 20) u84 84),Z1798,Z1798⟩,⟨(R u113 Z2575 113),Z6428,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3274 63),Z7146,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u1 Z39 1)⟩,⟨Z1129,Z4590,Z1129,Z1129⟩,⟨(R Z2002 u40 40),Z5645,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),(R (R Z6726 u70 70) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R Z7592 u108 108),(R u15 Z309 15)⟩,⟨Z1361,Z4850,Z1361,Z1361⟩,⟨Z2300,Z5862,Z2300,Z2300⟩,⟨(R u63 Z3035 63),(R Z6883 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z512,Z3918,(R (R Z7741 u40 40) u104 104),Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5183,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2454,(R (R Z6176 u82 82) u85 85),Z2454,Z2454⟩,⟨Z3188,(R (R Z7032 u70 70) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4240 u20 20) u84 84),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u15 Z736 15)⟩,⟨Z1832,(R (R Z5277 u20 20) u84 84),Z1832,Z1832⟩,⟨(R u113 Z2634 113),Z6492,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3321,(R Z7172 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,Z7359,(R u1 Z104 1)⟩,⟨Z1236,Z4646,Z1236,Z1236⟩,⟨(R u106 Z2110 106),Z5724,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2921 49),(R Z6755 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3773,(R (R Z7615 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1394,(R (R Z5062 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2342,(R Z5964 u82 82),Z2342,Z2342⟩,⟨Z3079,(R (R (R Z6912 u70 70) u82 82) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z602 76),Z4034,(R (R Z7761 u108 108) u118 118),(R u76 Z602 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5220 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),(R Z7069 u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4387,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R (R Z5303 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2678,Z6580,Z2678,Z2678⟩,⟨Z3375,(R Z7218 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3644,(R Z7428 u85 85),(R Z163 u12 12)⟩,⟨Z1287,Z4714,Z1287,Z1287⟩,⟨(R u106 Z2182 106),Z5779,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2966,(R (R Z6811 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R Z7647 u108 108),(R u65 Z434 65)⟩,⟨(R u76 Z1436 76),Z5109,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2369 u42 42),(R (R Z6036 u70 70) u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3101,(R Z6974 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z633 15),Z4168,(R Z7788 u108 108),(R u15 Z633 15)⟩,⟨(R u106 Z1752 106),(R (R Z5237 u20 20) u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2537 113),(R Z6312 u85 85),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3258 127),(R Z7113 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z811,Z4450,Z811,Z811⟩,⟨Z1913,Z5484,Z1913,Z1913⟩,⟨(R u49 Z2706 49),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3455,(R Z7248 u82 82),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R Z7271 u82 82),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z4538,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5565,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z2814 63),(R Z6688 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z251,Z3697,Z7568,Z251⟩,⟨(R u94 Z1321 94),(R (R Z4776 u20 20) u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2236 u108 108),Z5811,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3006,(R (R (R Z6864 u40 40) u104 104) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z488 76),Z3874,(R Z7673 u108 108),(R u76 Z488 76)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5155,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u106 Z2392 106),Z6140,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3152 127),(R Z7012 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4213 u20 20) u84 84),(R (R Z7820 u40 40) u104 104),(R u94 Z703 94)⟩,⟨Z1812,(R (R Z5264 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u49 Z2597 49),(R Z6444 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R (R Z7290 u82 82) u118 118),(R u1 Z43 1)⟩,⟨(R u88 Z1162 88),Z4604,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2025 u104 104),Z5678,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2870,Z6738,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z331 79),Z3745,Z7597,(R u79 Z331 79)⟩,⟨Z1369,Z4866,Z1369,Z1369⟩,⟨Z2313,Z5867,Z2313,Z2313⟩,⟨(R u127 Z3049 127),(R Z6892 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3978,(R Z7746 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1606,Z5188,Z1606,Z1606⟩,⟨Z2477,(R Z6196 u82 82),Z2477,Z2477⟩,⟨(R Z3200 u30 30),(R Z7040 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4246 u20 20) u84 84),(R Z7842 u118 118),(R u79 Z743 79)⟩,⟨(R Z1839 u40 40),(R (R Z5282 u20 20) u84 84),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2647,(R (R Z6542 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3326,(R Z7182 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u65 Z117 65)⟩,⟨Z1254,Z4680,Z1254,Z1254⟩,⟨(R u106 Z2116 106),Z5751,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2932 49),(R Z6761 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3795,(R Z7621 u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1407,(R (R Z5067 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2347,Z5992,Z2347,Z2347⟩,⟨Z3085,(R (R Z6916 u70 70) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4122 u20 20) u84 84),Z7767,(R u76 Z612 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5224 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6248,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3241 63),(R Z7076 u85 85),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4402,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1885,(R (R Z5307 u20 20) u84 84),Z1885,Z1885⟩,⟨Z2685,Z6600,Z2685,Z2685⟩,⟨Z3392,(R (R Z7222 u82 82) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3651,(R Z7444 u85 85),(R (R Z167 u12 12) u20 20)⟩,⟨Z1292,Z4722,Z1292,Z1292⟩,⟨(R (R u106 Z2186 106) u108 108),Z5783,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2978,Z6817,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z3831,Z7651,(R u65 Z446 65)⟩,⟨Z1464,Z5114,Z1464,Z1464⟩,⟨Z2376,(R Z6064 u70 70),Z2376,Z2376⟩,⟨Z3112,(R Z6979 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z648 79),Z4176,(R Z7796 u118 118),(R u79 Z648 79)⟩,⟨Z1761,(R (R Z5244 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u49 Z2542 49),(R (R (R Z6322 u40 40) u85 85) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3262 127),Z7131,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4468,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1920,Z5534,Z1920,Z1920⟩,⟨(R u113 Z2743 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3462,(R (R Z7252 u82 82) u108 108),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R Z7257 u82 82),(R u1 Z6 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4492,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1930,Z5545,Z1930,Z1930⟩,⟨Z2767,(R (R (R Z6647 u40 40) u104 104) u118 118),Z2767,Z2767⟩⟩,⟨⟨(R u76 Z185 76),Z3665,(R Z7460 u85 85),(R u76 Z185 76)⟩,⟨Z1303,Z4754,Z1303,Z1303⟩,⟨Z2192,Z5791,Z2192,Z2192⟩,⟨(R Z2988 u42 42),Z6826,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z455,Z3848,(R (R Z7660 u40 40) u104 104),Z455⟩,⟨(R u94 Z1480 94),Z5135,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u106 Z2381 106),(R Z6080 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3121 u108 108),(R (R (R Z6994 u40 40) u70 70) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4188,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u79 Z660 79)⟩,⟨Z1782,(R (R Z5249 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2547 49),(R (R Z6344 u85 85) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),Z7137,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u65 Z31 65)⟩,⟨Z1037,Z4566,Z1037,Z1037⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5581,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2837 127),(R Z6712 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z271 u22 22),Z3716,(R Z7573 u108 108),(R Z271 u22 22)⟩,⟨(R Z1338 u82 82),(R (R Z4782 u20 20) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2247,Z5826,Z2247,Z2247⟩,⟨Z3013,Z6873,Z3013,Z3013⟩⟩,⟨⟨(R u76 Z497 76),Z3880,(R Z7687 u118 118),(R u76 Z497 76)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5163,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6152 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3164 127),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4222 u20 20) u84 84),(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R Z719 u70 70)⟩,⟨Z1818,(R (R Z5269 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u49 Z2610 49),Z6464,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3299 127),(R Z7163 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3582,Z7322,(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4617,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2095,Z5714,Z2095,Z2095⟩,⟨(R u88 Z2892 88),(R Z6746 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,Z7604,(R u79 Z343 79)⟩,⟨Z1381,Z4873,Z1381,Z1381⟩,⟨Z2328,Z5872,Z2328,Z2328⟩,⟨(R u127 Z3061 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4006,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u79 Z551 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5208 u20 20) u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2503 u108 108),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u94 Z3213 94),(R Z7047 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4252 u20 20) u84 84),(R Z7852 u118 118),(R u79 Z748 79)⟩,⟨Z1854,(R (R Z5290 u20 20) u84 84),Z1854,Z1854⟩,⟨Z2664,Z6556,Z2664,Z2664⟩,⟨Z3352,(R (R Z7194 u82 82) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R Z7391 u108 108),(R u65 Z129 65)⟩,⟨Z1265,Z4694,Z1265,Z1265⟩,⟨(R u106 Z2169 106),Z5760,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2952 113),(R Z6783 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3811,(R Z7628 u118 118),(R u1 Z408 1)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5072 u20 20) u84 84),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2356,Z6008,Z2356,Z2356⟩,⟨Z3092,(R Z6961 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4140,(R (R Z7776 u40 40) u104 104),(R (R u76 Z617 76) u108 108)⟩,⟨Z1725,(R (R Z5230 u20 20) u84 84),Z1725,Z1725⟩,⟨(R u113 Z2529 113),Z6272,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),Z7099,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4412,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1900,(R (R Z5312 u20 20) u84 84),Z1900,Z1900⟩,⟨(R Z2696 u84 84),Z6616,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3412,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7261 u82 82),(R u1 Z18 1)⟩,⟨Z934,Z4510,Z934,Z934⟩,⟨Z1934,Z5551,Z1934,Z1934⟩,⟨(R Z2776 u22 22),(R (R Z6652 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3672,(R (R (R Z7470 u40 40) u85 85) u104 104),(R u1 Z201 1)⟩,⟨(R Z1310 u30 30),Z4767,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2199,Z5803,Z2199,Z2199⟩,⟨Z2992,(R Z6843 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R Z480 u12 12),Z3860,Z7666,(R Z480 u12 12)⟩,⟨(R u94 Z1527 94),Z5146,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u106 Z2385 106),(R Z6102 u82 82),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3125 63),(R Z7000 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z678,(R (R Z4199 u20 20) u84 84),(R Z7808 u108 108),Z678⟩,⟨Z1789,(R (R Z5255 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u49 Z2551 49),(R (R Z6422 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3271 63),(R Z7143 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,(R Z7282 u82 82),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),Z4582,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1998 u40 40),Z5621,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2847 127),(R Z6719 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3726,Z7588,(R u15 Z302 15)⟩,⟨Z1345,Z4820,Z1345,Z1345⟩,⟨(R (R Z2264 u12 12) u42 42),Z5855,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3025 63),(R Z6877 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3885,(R Z7736 u108 108),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5179,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R Z7026 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4237 u20 20) u84 84),(R (R Z7829 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1826,(R (R Z5274 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u113 Z2624 113),(R Z6476 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,(R Z7168 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R Z7338 u108 108),(R u1 Z91 1)⟩,⟨(R u88 Z1228 88),Z4630,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2105 u42 42),Z5721,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2914 49),(R Z6751 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z353,Z3764,(R (R Z7612 u40 40) u104 104),Z353⟩,⟨Z1390,(R (R Z5059 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2339,(R Z5956 u70 70),Z2339,Z2339⟩,⟨Z3071,(R (R Z6909 u70 70) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z593 76),Z4026,Z7758,(R u76 Z593 76)⟩,⟨(R u88 Z1650 88),(R (R Z5213 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2510 49),(R (R Z6216 u82 82) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3224 u118 118),Z7058,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),Z4378,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1868 u108 108),(R (R Z5300 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2671 u20 20),Z6572,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3359,(R (R Z7201 u82 82) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z148,Z3639,(R Z7424 u85 85),Z148⟩,⟨Z1283,Z4706,Z1283,Z1283⟩,⟨(R u106 Z2179 106),Z5775,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2958 113),Z6806,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3817,Z7644,(R u1 Z421 1)⟩,⟨Z1427,Z5105,Z1427,Z1427⟩,⟨Z2363,(R Z6024 u118 118),Z2363,Z2363⟩,⟨Z3096,(R Z6970 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z622 15),Z4154,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u15 Z622 15)⟩,⟨(R Z1736 u42 42),(R (R Z5234 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2533 113),Z6292,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),Z7104,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4436,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1907,Z5427,Z1907,Z1907⟩,⟨Z2700,(R (R Z6630 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3420,(R Z7235 u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z4520,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1944,Z5556,Z1944,Z1944⟩,⟨Z2806,Z6672,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3684,(R Z7478 u85 85),(R u65 Z238 65)⟩,⟨Z1317,(R (R Z4773 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2229,Z5808,Z2229,Z2229⟩,⟨Z3002,(R Z6851 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R Z484 u42 42),Z3866,(R (R Z7670 u40 40) u104 104),(R Z484 u42 42)⟩,⟨(R u94 Z1533 94),Z5152,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2389,Z6120,Z2389,Z2389⟩,⟨(R u63 Z3137 63),(R Z7008 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4210 u20 20) u84 84),(R Z7817 u118 118),(R Z692 u30 30)⟩,⟨Z1799,(R (R Z5260 u20 20) u84 84),Z1799,Z1799⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6432 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨(R u127 Z3291 127),(R Z7147 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R (R Z7286 u82 82) u108 108),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),Z4592,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2015,Z5653,Z2015,Z2015⟩,⟨Z2855,(R Z6730 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z317 15),Z3739,Z7594,(R u15 Z317 15)⟩,⟨Z1363,Z4855,Z1363,Z1363⟩,⟨Z2303,Z5864,Z2303,Z2303⟩,⟨(R u63 Z3036 63),(R (R Z6884 u70 70) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z524 15),Z3931,Z7742,(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5184,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2466,(R Z6182 u82 82),Z2466,Z2466⟩,⟨Z3194,(R (R Z7034 u70 70) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4241 u20 20) u84 84),(R Z7833 u108 108),(R u15 Z737 15)⟩,⟨Z1833,(R (R Z5279 u20 20) u84 84),Z1833,Z1833⟩,⟨(R u113 Z2635 113),Z6536,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3323,(R Z7175 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z113,Z3613,Z7361,Z113⟩,⟨Z1238,Z4674,Z1238,Z1238⟩,⟨(R u106 Z2112 106),Z5745,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2926 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3774,(R (R (R Z7616 u40 40) u104 104) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1395,(R (R Z5063 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2343,Z5968,Z2343,Z2343⟩,⟨Z3080,(R (R Z6913 u70 70) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z603 76),Z4038,(R Z7762 u108 108),(R u76 Z603 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5221 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2516 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3237 63),(R Z7072 u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z758,Z4388,Z758,Z758⟩,⟨Z1873,(R (R Z5304 u20 20) u84 84),Z1873,Z1873⟩,⟨Z2679,(R Z6584 u108 108),Z2679,Z2679⟩,⟨Z3376,(R Z7219 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3645,(R (R Z7429 u85 85) u108 108),(R Z164 u20 20)⟩,⟨Z1288,Z4716,Z1288,Z1288⟩,⟨(R (R u106 Z2183 106) u108 108),Z5780,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2969,(R Z6813 u108 108),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z437 65),Z3828,Z7648,(R u65 Z437 65)⟩,⟨(R u76 Z1439 76),Z5110,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2370 u42 42),(R Z6040 u70 70),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3106,(R (R (R Z6975 u40 40) u70 70) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z634 15),Z4170,(R (R Z7789 u108 108) u118 118),(R u15 Z634 15)⟩,⟨(R u106 Z1753 106),(R (R Z5238 u20 20) u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2538 113),(R Z6316 u85 85),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3259 127),Z7115,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4452,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1917,Z5515,Z1917,Z1917⟩,⟨(R u49 Z2707 49),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3456,(R Z7249 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z26 65)⟩,⟨(R Z965 u84 84),Z4542,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5573,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u63 Z2815 63),(R Z6696 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z258,Z3701,Z7569,Z258⟩,⟨Z1324,(R (R Z4778 u20 20) u84 84),Z1324,Z1324⟩,⟨(R Z2237 u108 108),Z5812,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 Z3007 106),(R (R Z6865 u40 40) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3875,(R Z7679 u108 108),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u94 Z1539 94),Z5156,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u106 Z2393 106),(R (R Z6142 u40 40) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3153 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4214 u20 20) u84 84),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u94 Z707 94)⟩,⟨Z1813,(R (R Z5265 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u49 Z2598 49),Z6448,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3295 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7291 u82 82),(R u1 Z44 1)⟩,⟨(R u88 Z1165 88),Z4608,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2027 u104 104),Z5708,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6739,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3746,(R (R Z7598 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1370,Z4867,Z1370,Z1370⟩,⟨Z2318,Z5868,Z2318,Z2318⟩,⟨(R u127 Z3050 127),(R Z6893 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z3982 u20 20) u84 84),(R (R Z7748 u40 40) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5189,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2478 u40 40),(R Z6200 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3201 u30 30),(R Z7041 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4248 u20 20) u84 84),(R Z7843 u108 108),(R u79 Z744 79)⟩,⟨(R Z1840 u40 40),(R (R Z5283 u20 20) u84 84),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2652,(R (R Z6543 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3327,(R (R Z7189 u82 82) u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R (R Z7379 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z1259,Z4684,Z1259,Z1259⟩,⟨(R u106 Z2119 106),Z5755,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2940 113),(R (R Z6762 u82 82) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3797,Z7622,(R u88 Z385 88)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5068 u20 20) u84 84),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2348,Z5996,Z2348,Z2348⟩,⟨Z3086,(R (R (R Z6925 u40 40) u70 70) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z4123 u20 20) u84 84),(R Z7768 u118 118),(R (R u76 Z613 76) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5225 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),Z6256,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),(R Z7081 u85 85),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4404,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1886,(R (R Z5308 u20 20) u84 84),Z1886,Z1886⟩,⟨Z2687,(R (R Z6602 u40 40) u104 104),Z2687,Z2687⟩,⟨Z3393,(R Z7224 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3654,(R (R (R Z7446 u40 40) u85 85) u104 104),(R u76 Z172 76)⟩,⟨Z1296,Z4726,Z1296,Z1296⟩,⟨(R u106 Z2187 106),Z5784,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2980,Z6819,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z447 65),Z3832,Z7652,(R u65 Z447 65)⟩,⟨Z1465,Z5123,Z1465,Z1465⟩,⟨Z2377,(R Z6068 u70 70),Z2377,Z2377⟩,⟨Z3115,(R (R Z6980 u70 70) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z656 79),Z4178,(R (R Z7797 u40 40) u104 104),(R u79 Z656 79)⟩,⟨Z1765,(R (R Z5245 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R (R (R Z6323 u40 40) u85 85) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3263 127),(R Z7132 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4470,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1922,Z5538,Z1922,Z1922⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6642 u40 40) u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3464,(R Z7253 u82 82),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37397 ok37397)
