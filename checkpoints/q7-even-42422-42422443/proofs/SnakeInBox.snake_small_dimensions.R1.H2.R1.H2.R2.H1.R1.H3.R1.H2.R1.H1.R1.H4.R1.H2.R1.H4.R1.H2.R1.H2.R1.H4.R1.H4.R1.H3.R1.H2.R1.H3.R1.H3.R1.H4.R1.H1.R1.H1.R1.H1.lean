import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s9798 : Store4 := (node (node (node (node (node (lf 155655) (lf 6778560549) (lf 1044940126306500620) (lf 155655)) (node (lf 6107144219) (lf 9445872513900345131228) (lf 1062964968028889170) (lf 6107144219)) (node (lf 2474022) (lf 3522881) (lf 2474022) (lf 2474022)) (node (lf 14832722117) (lf 1277980) (lf 14832722117) (lf 14832722117))) (node (node (lf 2617319431) (lf 16980484325) (lf 909832139095752740) (lf 2617319431)) (node (lf 1319063) (lf 1153058960071049406) (lf 7305757411287486660628) (lf 1319063)) (node (lf 3825655833) (lf 3227987) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270019068054) (lf 2031736) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 1206980094170578948) (lf 1675405039932162148) (lf 1062954526560845862) (lf 1206980094170578948)) (node (lf 1368103) (lf 3178773) (lf 1368103) (lf 1368103)) (node (lf 68723570860061) (lf 3244397) (lf 68723570860061) (lf 68723570860061)) (node (lf 191323345494106) (lf 105014769303560) (lf 191323345494106) (lf 191323345494106))) (node (node (lf 1243006692703223812) (lf 136905641238713) (lf 1098979471933562936) (lf 1243006692703223812)) (node (lf 128655344099466) (lf 3326245) (lf 128655344099466) (lf 128655344099466)) (node (lf 179226167271430) (lf 3359103) (lf 179226167271430) (lf 179226167271430)) (node (lf 1892581) (lf 860268902083624972) (lf 1892581) (lf 1892581)))) (node (node (node (lf 872488965) (lf 7986798631) (lf 1098955282677751820) (lf 872488965)) (node (lf 1286173) (lf 9445872510601273245884) (lf 1099005860212703327) (lf 1286173)) (node (lf 1378164161762451474) (lf 3227973) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 15906611397) (lf 117658213859356) (lf 15906611397) (lf 15906611397))) (node (node (lf 13356032135) (lf 893033) (lf 1044940127917113380) (lf 13356032135)) (node (lf 1564827) (lf 3187075) (lf 9003074085033454960744) (lf 1564827)) (node (lf 12416639129) (lf 3211609) (lf 12416639129) (lf 12416639129)) (node (lf 189124053770326) (lf 117660227125306) (lf 189124053770326) (lf 189124053770326))) (node (node (lf 1204243) (lf 138555110105316) (lf 860290894329774122) (lf 1204243)) (node (lf 126456052375686) (lf 3424537) (lf 126456052375686) (lf 126456052375686)) (node (lf 1564859) (lf 3482023) (lf 1564859) (lf 1564859)) (node (lf 139103053766813) (lf 103360468844552) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 85771907383428) (lf 16980599027) (lf 909834889686761540) (lf 85771907383428)) (node (lf 1941675) (lf 3162411) (lf 1941675) (lf 1941675)) (node (lf 1892551) (lf 3539327) (lf 1892551) (lf 1892551)) (node (lf 1990891) (lf 765688908842614796) (lf 1990891) (lf 1990891)))) (node (node (node (lf 1409392645) (lf 2040041) (lf 1044940126843371540) (lf 1409392645)) (node (lf 51131384569877) (lf 2105591) (lf 882786895388639240) (lf 51131384569877)) (node (lf 1499191) (lf 3162439) (lf 1499191) (lf 1499191)) (node (lf 129757137633420) (lf 102266795671606) (lf 129757137633420) (lf 129757137633420))) (node (node (lf 1138699) (lf 7986896947) (lf 860280998456541222) (lf 1138699)) (node (lf 1319069) (lf 3318163) (lf 1319069) (lf 1319069)) (node (lf 33539064487979) (lf 3318163) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711884953) (lf 138552827412566) (lf 16711884953) (lf 16711884953))) (node (node (lf 3422740499) (lf 2039929) (lf 1062954526829281322) (lf 3422740499)) (node (lf 1515685) (lf 3359007) (lf 1515685) (lf 1515685)) (node (lf 2621496) (lf 3252619) (lf 2621496) (lf 2621496)) (node (lf 778331) (lf 115455096930312) (lf 778331) (lf 778331))) (node (node (lf 5838921751) (lf 2072701) (lf 1062957277017636932) (lf 5838921751)) (node (lf 1941669) (lf 3457327) (lf 1941669) (lf 1941669)) (node (lf 15570878660) (lf 102264782405656) (lf 15570878660) (lf 15570878660)) (node (lf 7852597349) (lf 846753702135431180) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 4630683653) (lf 7181262891) (lf 860285396368900132) (lf 4630683653)) (node (lf 121508719730829) (lf 2056431) (lf 7231862348601457147924) (lf 121508719730829)) (node (lf 9076653869361651925142) (lf 3195211) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 133055538421906) (lf 1523770) (lf 133055538421906) (lf 133055538421906))) (node (node (lf 5033517067) (lf 16443662515) (lf 882810541465698342) (lf 5033517067)) (node (lf 19596607525) (lf 3244301) (lf 19596607525) (lf 19596607525)) (node (lf 67623924883483) (lf 3342691) (lf 67623924883483) (lf 67623924883483)) (node (lf 104576584825608357357895706) (lf 76972189384712) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 12013707411) (lf 13872496543863466033208) (lf 860290895269298232) (lf 12013707411)) (node (lf 127555698213028) (lf 3195173) (lf 127555698213028) (lf 127555698213028)) (node (lf 178127595151364) (lf 3219847) (lf 178127595151364) (lf 178127595151364)) (node (lf 17181671584) (lf 129755190755336) (lf 17181671584) (lf 17181671584))) (node (node (lf 31337759285257) (lf 68727329235005) (lf 1062958370959122502) (lf 31337759285257)) (node (lf 12684927117) (lf 3375425) (lf 12684927117) (lf 12684927117)) (node (lf 181425458995210) (lf 102264782405656) (lf 181425458995210) (lf 181425458995210)) (node (lf 7315693637) (lf 909832137485139980) (lf 7315693637) (lf 7315693637))))) (node (node (node (node (lf 1161938600137375748) (lf 16443547813) (lf 1062954524816015372) (lf 1161938600137375748)) (node (lf 3959644179) (lf 9445872513900345131196) (lf 1062968266563772504) (lf 3959644179)) (node (lf 1466419) (lf 3547567) (lf 1466419) (lf 1466419)) (node (lf 15906463941) (lf 117658213859356) (lf 15906463941) (lf 15906463941))) (node (node (lf 4764803079) (lf 2072813) (lf 909817291058266148) (lf 4764803079)) (node (lf 1319055) (lf 2105597) (lf 8560136008302017871892) (lf 1319055)) (node (lf 8120639543) (lf 3424599) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270018969750) (lf 2064508) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 1286285) (lf 1675407238955417700) (lf 1098983323579875366) (lf 1286285)) (node (lf 3691307015) (lf 3277077) (lf 3691307015) (lf 3691307015)) (node (lf 8389107741) (lf 3309933) (lf 8389107741) (lf 8389107741)) (node (lf 191321265094684) (lf 105015306240008) (lf 191321265094684) (lf 191321265094684))) (node (node (lf 1243008891726479364) (lf 2056315) (lf 882810542942093372) (lf 1243008891726479364)) (node (lf 1400997) (lf 3162407) (lf 1400997) (lf 1400997)) (node (lf 179227241013254) (lf 3383707) (lf 179227241013254) (lf 179227241013254)) (node (lf 1925349) (lf 860277698176778252) (lf 1925349) (lf 1925349)))) (node (node (node (lf 1409359877) (lf 6912794663) (lf 860277698713649172) (lf 1409359877)) (node (lf 15944730714125) (lf 974943) (lf 1099008059235991647) (lf 15944730714125)) (node (lf 102266796662930) (lf 3260741) (lf 102266796662930) (lf 102266796662930)) (node (lf 14832672909) (lf 119857237147676) (lf 14832672909) (lf 14832672909))) (node (node (lf 1677795335) (lf 1990771) (lf 1062954526426628132) (lf 1677795335)) (node (lf 1237135) (lf 3219847) (lf 1237135) (lf 1237135)) (node (lf 16711622839) (lf 3359067) (lf 16711622839) (lf 16711622839)) (node (lf 1777879) (lf 136351925076026) (lf 1777879) (lf 1777879))) (node (node (lf 1543675923) (lf 8121147479) (lf 882810541734133802) (lf 1543675923)) (node (lf 1368229) (lf 3490073) (lf 1368229) (lf 1368229)) (node (lf 1564855) (lf 3178869) (lf 1564855) (lf 1564855)) (node (lf 2072797) (lf 107764957872136) (lf 2072797) (lf 2072797))) (node (node (lf 85772108734596) (lf 16980599019) (lf 945863686705791044) (lf 85772108734596)) (node (lf 11476967565) (lf 3244331) (lf 11476967565) (lf 11476967565)) (node (lf 14564253893) (lf 85772107743256) (lf 14564253893) (lf 14564253893)) (node (lf 133056612319460) (lf 860285394758287372) (lf 133056612319460) (lf 133056612319460)))) (node (node (node (lf 2483134469) (lf 7315742795) (lf 1098959680724262932) (lf 2483134469)) (node (lf 10478164998020038606868) (lf 2105583) (lf 882795691481792520) (lf 10478164998020038606868)) (node (lf 31339772796967) (lf 3211591) (lf 31339772796967) (lf 31339772796967)) (node (lf 15973564558) (lf 117659958689846) (lf 15973564558) (lf 15973564558))) (node (node (lf 2885787659) (lf 16577896691) (lf 860285396503117862) (lf 2885787659)) (node (lf 1319065) (lf 3211529) (lf 1319065) (lf 1319065)) (node (lf 67624059232307) (lf 3514795) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711884953) (lf 138553095848026) (lf 16711884953) (lf 16711884953))) (node (node (lf 5570224147) (lf 66528440393817) (lf 1062942977796333610) (lf 5570224147)) (node (lf 1908901) (lf 3490079) (lf 1908901) (lf 1908901)) (node (lf 21744091205) (lf 3449251) (lf 21744091205) (lf 21744091205)) (node (lf 778327) (lf 118753631862792) (lf 778327) (lf 778327))) (node (node (lf 84023517546404981246148614) (lf 68727732084845) (lf 1062957271447494724) (lf 84023517546404981246148614)) (node (lf 1548429) (lf 3506479) (lf 1548429) (lf 1548429)) (node (lf 15571026116) (lf 1245208) (lf 15571026116) (lf 15571026116)) (node (lf 7047258181) (lf 882810539720867852) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 4630814725) (lf 15772246187) (lf 860288694903832612) (lf 4630814725)) (node (lf 6936696433977169445004) (lf 2056383) (lf 6936723450620822208532) (lf 6936696433977169445004)) (node (lf 9076653869361651826838) (lf 3244363) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 138550948364346) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 13624500363) (lf 16309182643) (lf 909832139229970470) (lf 13624500363)) (node (lf 160535408844804) (lf 3293453) (lf 160535408844804) (lf 160535408844804)) (node (lf 1548349) (lf 3178857) (lf 1548349) (lf 1548349)) (node (lf 1126020867820175514) (lf 81370235961352) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 14161191059) (lf 13872496543862660726840) (lf 882810542673657912) (lf 14161191059)) (node (lf 1400875) (lf 3227941) (lf 1400875) (lf 1400875)) (node (lf 1876165) (lf 3391869) (lf 1876165) (lf 1876165)) (node (lf 17181638816) (lf 129749620613128) (lf 17181638816) (lf 17181638816))) (node (node (lf 10330573028832560988168) (lf 14020088513050675216444) (lf 1098987168514957382) (lf 10330573028832560988168)) (node (lf 15906349197) (lf 3408193) (lf 15906349197) (lf 15906349197)) (node (lf 181426532737034) (lf 117657945423896) (lf 181426532737034) (lf 181426532737034)) (node (lf 7315693605) (lf 909804096918732812) (lf 7315693605) (lf 7315693605))))) (node (node (node (node (lf 1204357) (lf 7047274567) (lf 1062926485121916940) (lf 1204357)) (node (lf 85232590957988797898440714) (lf 9445872513899808129212) (lf 1062977068226936936) (lf 85232590957988797898440714)) (node (lf 32439284424723) (lf 3178821) (lf 32439284424723) (lf 32439284424723)) (node (lf 13624713357) (lf 138548935098396) (lf 13624713357) (lf 13624713357))) (node (node (lf 2617434119) (lf 1958123) (lf 945860936114782244) (lf 2617434119)) (node (lf 1564833) (lf 2105593) (lf 8707709960891962720276) (lf 1564833)) (node (lf 66524279136281) (lf 3490135) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777753) (lf 119861129461846) (lf 1777753) (lf 1777753))) (node (node (lf 106505) (lf 138555110105330) (lf 1098969576328912934) (lf 106505)) (node (lf 6912663591) (lf 3293461) (lf 6912663591) (lf 6912663591)) (node (lf 16980091067) (lf 3342701) (lf 16980091067) (lf 16980091067)) (node (lf 1810651) (lf 105015708942344) (lf 1810651) (lf 1810651))) (node (node (lf 702645114753925252) (lf 8389615707) (lf 1044940129527726140) (lf 702645114753925252)) (node (lf 1548459) (lf 3227943) (lf 1548459) (lf 1548459)) (node (lf 1468229559387742214) (lf 3473791) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1990885) (lf 860278797688422412) (lf 1990885) (lf 1990885)))) (node (node (node (lf 2483101701) (lf 15503777959) (lf 860278798225293332) (lf 2483101701)) (node (lf 33537050976269) (lf 210014909153374) (lf 738671705165299720) (lf 33537050976269)) (node (lf 133053390700723) (lf 3293509) (lf 133053390700723) (lf 133053390700723)) (node (lf 15906414733) (lf 136349911810076) (lf 15906414733) (lf 15906414733))) (node (node (lf 1677795333) (lf 7852679251) (lf 1098983323445657636) (lf 1677795333)) (node (lf 1564823) (lf 3227907) (lf 1564823) (lf 1564823)) (node (lf 16711622809) (lf 3490139) (lf 16711622809) (lf 16711622809)) (node (lf 2040025) (lf 119861129461846) (lf 2040025) (lf 2040025))) (node (node (lf 3422724115) (lf 8121147447) (lf 945860936517435434) (lf 3422724115)) (node (lf 1515687) (lf 3244315) (lf 1515687) (lf 1515687)) (node (lf 21475328056) (lf 3277173) (lf 21475328056) (lf 21475328056)) (node (lf 1810589) (lf 107758515421192) (lf 1810589) (lf 1810589))) (node (node (lf 5838675991) (lf 16980599003) (lf 990899682979577924) (lf 5838675991)) (node (lf 1548453) (lf 3309867) (lf 1548453) (lf 1548453)) (node (lf 15637995717) (lf 85772107743256) (lf 15637995717) (lf 15637995717)) (node (lf 1876069) (lf 860288693293219852) (lf 1876069) (lf 1876069)))) (node (node (node (lf 4630618117) (lf 7315742763) (lf 860278799299035172) (lf 4630618117)) (node (lf 10478164998020038606860) (lf 2105535) (lf 6936642381429482881036) (lf 10478164998020038606860)) (node (lf 30239992635415) (lf 3227975) (lf 30239992635415) (lf 30239992635415)) (node (lf 15973531790) (lf 136351656640566) (lf 15973531790) (lf 15973531790))) (node (node (lf 5033271307) (lf 16846332147) (lf 860288695038050342) (lf 5033271307)) (node (lf 1351717) (lf 3326217) (lf 1351717) (lf 1351717)) (node (lf 33539064422427) (lf 3162467) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626072694811) (lf 107764958093380) (lf 67626072694811) (lf 67626072694811))) (node (node (lf 5570256915) (lf 66528306077785) (lf 882810542271004722) (lf 5570256915)) (node (lf 15637880997) (lf 3522847) (lf 15637880997) (lf 15637880997)) (node (lf 178127595151364) (lf 3539321) (lf 178127595151364) (lf 178127595151364)) (node (lf 17181671640) (lf 120952655151112) (lf 17181671640) (lf 17181671640))) (node (node (lf 12282175639) (lf 68727329366109) (lf 1098986074036666436) (lf 12282175639)) (node (lf 1941693) (lf 3162419) (lf 1941693) (lf 1941693)) (node (lf 1663051) (lf 119856968712216) (lf 1663051) (lf 1663051)) (node (lf 7047258149) (lf 882782499154460684) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 11074183301) (lf 1941613) (lf 860290893927120932) (lf 11074183301)) (node (lf 157236471218198) (lf 2023663) (lf 6936804515414115024916) (lf 157236471218198)) (node (lf 9076653868811560468630) (lf 3260747) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 1753174) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 1155085) (lf 2007157) (lf 990896932522786854) (lf 1155085)) (node (lf 160535408844804) (lf 3326221) (lf 160535408844804) (lf 160535408844804)) (node (lf 4094124061) (lf 3211625) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 105014366601224) (lf 1810525) (lf 1810525))) (node (node (lf 14161436819) (lf 136905775554777) (lf 1044940129259290680) (lf 14161436819)) (node (lf 7181131819) (lf 3260709) (lf 7181131819) (lf 7181131819)) (node (lf 1630279) (lf 3416479) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 134153237331976) (lf 942183) (lf 942183))) (node (node (lf 828750302635278484) (lf 14020088513050138345532) (lf 1062960569982378058) (lf 828750302635278484)) (node (lf 1062952877562298508) (lf 3440961) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1486246157188947978) (lf 100066027552796) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7852564549) (lf 972854491702034444) (lf 7852564549) (lf 7852564549))))) (node (node (node (node (lf 1204363) (lf 7047274535) (lf 1098983321835044876) (lf 1204363)) (node (lf 14698127515) (lf 9335178535360133824700) (lf 1099005865245966440) (lf 14698127515)) (node (lf 63225878437907) (lf 3195205) (lf 63225878437907) (lf 63225878437907)) (node (lf 15906611403) (lf 100066027552796) (lf 15906611403) (lf 15906611403))) (node (node (lf 4765048839) (lf 1958119) (lf 990896932388569124) (lf 4765048839)) (node (lf 1269903) (lf 3162371) (lf 8707745998485074772004) (lf 1269903)) (node (lf 8120639513) (lf 3178841) (lf 8120639513) (lf 8120639513)) (node (lf 66526426882073) (lf 138550679928886) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 18253709320) (lf 136355885498596) (lf 860288695306485802) (lf 18253709320)) (node (lf 1324114369164140550) (lf 3227927) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 138551150198940) (lf 3285391) (lf 138551150198940) (lf 138551150198940)) (node (lf 16980353243) (lf 105015977410568) (lf 16980353243) (lf 16980353243))) (node (node (lf 85772108734610) (lf 8255332411) (lf 1062954528037240892) (lf 85772108734610)) (node (lf 1400973) (lf 3309863) (lf 1400973) (lf 1400973)) (node (lf 1761479) (lf 3506559) (lf 1761479) (lf 1761479)) (node (lf 1990887) (lf 860280996711710732) (lf 1990887) (lf 1990887)))) (node (node (node (lf 4630585349) (lf 1621361843598311524) (lf 882810540257738772) (lf 4630585349)) (node (lf 51129237020685) (lf 2105595) (lf 846758097832804360) (lf 51129237020685)) (node (lf 1089973376620322962) (lf 3342661) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 129757137682628) (lf 138548935098396) (lf 129757137682628) (lf 129757137682628))) (node (node (lf 1188963496369373188) (lf 7852679219) (lf 1098968476817285156) (lf 1188963496369373188)) (node (lf 1564815) (lf 3293443) (lf 1564815) (lf 1564815)) (node (lf 136351858475160) (lf 3277149) (lf 136351858475160) (lf 136351858475160)) (node (lf 1777817) (lf 136353804124246) (lf 1777817) (lf 1777817))) (node (node (lf 5570207763) (lf 16712130791) (lf 1044940128319766570) (lf 5570207763)) (node (lf 1908903) (lf 3490077) (lf 1908903) (lf 1908903)) (node (lf 2621500) (lf 3309941) (lf 2621500) (lf 2621500)) (node (lf 16980353181) (lf 111057050353672) (lf 16980353181) (lf 16980353181))) (node (node (lf 5838659591) (lf 16980598971) (lf 1044942878508122180) (lf 5838659591)) (node (lf 1351821) (lf 3359023) (lf 1351821) (lf 1351821)) (node (lf 15638143173) (lf 100065759117336) (lf 15638143173) (lf 15638143173)) (node (lf 7315726437) (lf 860290892316508172) (lf 7315726437) (lf 7315726437)))) (node (node (node (lf 2483200005) (lf 8255266859) (lf 860280998322323492) (lf 2483200005)) (node (lf 121508719730837) (lf 2056439) (lf 6936714443421567451156) (lf 121508719730837)) (node (lf 65424633258023) (lf 3162443) (lf 65424633258023) (lf 65424633258023)) (node (lf 1522279352254513235) (lf 138550679928886) (lf 1522279352254513235) (lf 1522279352254513235))) (node (node (lf 2885902347) (lf 16443662547) (lf 860290894061338662) (lf 2885902347)) (node (lf 19596091396) (lf 3178765) (lf 19596091396) (lf 19596091396)) (node (lf 67623924949035) (lf 3309923) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 105012755791880) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 5570453523) (lf 66528306077753) (lf 1044940128856637490) (lf 5570453523)) (node (lf 1908921) (lf 3178789) (lf 1908921) (lf 1908921)) (node (lf 178127595151364) (lf 3187075) (lf 178127595151364) (lf 178127595151364)) (node (lf 14765719712) (lf 127556167467016) (lf 14765719712) (lf 14765719712))) (node (node (lf 1253401) (lf 68727329366077) (lf 1098986069003329604) (lf 1253401)) (node (lf 1941645) (lf 3350935) (lf 1941645) (lf 1941645)) (node (lf 181426532859979) (lf 136349643374616) (lf 181426532859979) (lf 181426532859979)) (node (lf 7852630117) (lf 891789698409218060) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 13221666949) (lf 1639378441399517284) (lf 882810541331480612) (lf 13221666949)) (node (lf 1319067) (lf 1958079) (lf 7231970434992514236436) (lf 1319067)) (node (lf 1515577) (lf 3162451) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1785946) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1946263557) (lf 13724936103172250681444) (lf 1044940128051331110) (lf 1946263557)) (node (lf 160535408844804) (lf 3490065) (lf 160535408844804) (lf 160535408844804)) (node (lf 8389107771) (lf 3178861) (lf 8389107771) (lf 8389107771)) (node (lf 68725718605853) (lf 105014500835336) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 10182728842672787832836) (lf 141303956283609) (lf 1062954527768805432) (lf 10182728842672787832836)) (node (lf 1342130966965346314) (lf 3309861) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 179227241136199) (lf 3539325) (lf 179227241136199) (lf 179227241136199)) (node (lf 1594336947366314084) (lf 134148203995144) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 972878685320454294) (lf 139104664395965) (lf 1098989367538212938) (lf 972878685320454294)) (node (lf 2474026) (lf 3506497) (lf 2474026) (lf 2474026)) (node (lf 1794251) (lf 102265050841116) (lf 1794251) (lf 1794251)) (node (lf 7852564517) (lf 990868890211549196) (lf 7852564517) (lf 7852564517))))))
set_option maxRecDepth 524288 in
private def p9798 : Prog := (q (q (ReplayFast.packedGroup 6 0x3bc20340c581da02bc11d82430296052408681e90216001c07080d5043608ac024821d0206017414d829505060314225844d00c61122062c215018a09dc07783ee818b00240a58397018a048c0ef834b047d086e07783e081ab05240a5810b021a07a400380e10456090c08180d501de0fca06ac0ef00120fb41f380d5042a0edc200832d040e0b32031c019029209dc10d839b069e04f4031424381e203bc201423781a20fb2081c201020607c40fe846f01a6107a081c2010292052c08181f3006210b406984868207040c0bd4201820608dc10081ff02f508de158823682b30c340ac423b8292052c0184237815e0fcc20780f708e208dc0798462846f005c02e846b020602fc16e833702f6086e1168242815f05240a580588053002406080d880130024014829f015e0652096c3e7025a0fe210cc37705da0aec034420d89560d82102c131089506ce00d81b283ef00cc01a844b025a11a2092c00f061e0c1c15a82ab005e04941ca41ef83de07d40f9841e83df11bc10084288367003c1de417d84a20484097845a82f705240a58475006211520afc01b01760b7c18684ae825b052401dc21b00760382031c2c500c5043e10c817a819307d416c80bc80c30134030400380060b7a014c14b041a00a40644093859e024a07cc2bb008103ae102815e816b00e410c817c80bb05240a5801d80ba08ec0874009803a02d420a83bf001210e200ec01d081a0d9c21b80b5082a02b40a480a5015203441df807d086a01e41b8813d09660daa018c2390219007605a8415046e00c400e844302920a6c14a821d06ce10dc1418277012f0e1409e839a806302d420a82370296052402c8433003a0da421880b5082a02242218215006203e404b83e5087a00cc0fb8345008100c610e84430536052414a8437050609dc098839a803b052405a8415056e0074044812d086203ac1f28041006200d41a8412d811201a402183e480d300cc020401d815a0294002801d025a06cc03f401d816a105400e8069000e0dfc101814b0292016421981e5048e07a407084310882085413880b5082a03bc1f280d301da10fc21b81ef05c60dda1bfc0b501e2105215bc0b5082a08dc1b382b7067a02d420a837f087303bc1f2437f886e052c0a4805908660ddc1b4843086ef04c41b7c21506ed0da605a80e308290d9e05a80ed08290d4621d821b01c102d605a80d7087e07d41b3843900360d4405e436786ce1104114843e86cf0efc0c6804507c908461bf813f07090186030806701790596102802302c902d605a821106ca10e406c80ad014a05bc03f436584020ac2108c43506ca052c108812086cb02d406c4241817e090419b82dc846f03c42204199846e06620cdc1a703350d8e18083348563006c158815286c3005c05b42c1854e0b04030435d81660d5e1518356857f0afc0a8414583960a8c11181450509066e036824b03350b4617082d086b30d640ab435b81fe0bbc17c8150851f0084063405980b2042a053c17f051e0a4c0dd80a703250af615e830e86b3083c155830685970b2c0a841e383c607a412343578396076204ac14f012a0b3e16782fe86a30d440ab435385220a5c1424345857a0d1219cc2a304de0a1216cc20f05560b620e3c26d038e0a1217dc143029d09f60a7827d06720bea0e7c2a3039d0d46170830e85970b2c03d41cf8162073c0ec434d816207340ec4087810e06ea0dcc26503710b6e25a82db043d0d260b38347832a0a740d142bf857e0bfa19fc0f501e60642199c0b3035e076a165c2cb05fd0b3618682cc85ab027416a433182ce068a0fbc1f7067d0cb6007836e86070744256406b802e01aa0dcc1d103710b1e18182c686030c0c180409d86660272167c333059d0bde199832c857f0ccc15f42cb86660b2a170c2f705c10af617b82bc856b0bdc15a40038662000a15dc33105750bc61a482f086470d4c191433986ba0d6a169c36305a50abe1b182ae86570d8c1954337868e0d32197c347065d02161a8808486370d4418d42b986a20ae2194c3590651077e1ab81de854f0d5c153431f86ae0c7a146c36505190cd61b4828c85ab0d9c14642d386c20a320efc33503bd0b4619c81de859b0cdc0ef409d85a60272163c2d501390abe168809c810b0b340424073858e01ca001c2af00050ab61568002854f0a9c00141b783a206da0cdc1d3033506760e9819c896b07ec18b411b8296046a08ec14b023904660a5811885930d4c164432586660c92259c0ef0135066602d819887570e3409e83aa872b07cc10743778066037a1b7c1f302ad04861b78121024e0e521b7c37702460dba186c331061912c6027801700d6019c03042c586620b1213fc27f03c905560fc815485eb0d5c17a42b385660c1a257c00f02a90bbe1b182ee84d709ac13481ea895b02040dc424f846607ac1278246817b07d405e44ab85b20ace1ac82b285b70b0c16d4341803a01a219fc275043d0c5e00980be85d3055410f830905870d441a0424384ee090a158c30d05620b7c05d4289862e0d5c182415983fa00640ac406b83fe02fa033c2dd068e0b0a002c06b000a019a143c287051e0a22171c21f05c60ba2188c357062d0aa61548310867b0d5c17442ab85560cf2189c2ab06250bae109817a85c70d5c19f424986ae0b8a122c35105d5079612481e50489) (q (ReplayFast.packedGroup 6 0x4a403f4011810206fc04a400383f207cc0fe84a88003004420f8009076a05240a5801d00020e440898117022a030c22d80d703de0f2c05c800d02a20d6c16b82ff05f20274169821701bd000600e8011083e000c1f980130001000e07380f3009d000600e8011083e05240008131089600ec07480e708d211c41f9821303f612d40fb82db05be050407c40018002118c008841f01e60fcc0fb80030011000600483b50022107c00e800108b6010c083804d08c6039407980f508960fcc23880dd03f612d416b81df040e035c237404d803a015c235814b020a0a6c0a48295027604c409f805d08960e5c01d80e9010e06641414001822602dc16b824905ea0134084800101060144063809d058e082417f83350266053a026c1dd04ce08c4063828d05a60cd4012806080870074008841f00120ed42078043009a07dc02f847500b2116c089836105ae0a9c17a80250212099c11882d3051a0cd4030c2f905e20b1c0a7813501fd016600e840f0022107c02c806704c201842374067803a103c02680110086107c05680a5029604bc03e81ef00ce0234047846304fe11b202fc01d081e01340088043083e0ed4004822f00d60b5c16f82f5058a04240898117022a116c02c805f011a022c23180e5089604dc16a40598022107c004814b00ee04bc06b8251019211ba00ec011083e05240a5845502f600740038059021a11ac009840f045612c403b817d03fd000e00183ca8023004422a800901a2116c0898149029601e41c840118022034422d407981da038c027c20508c5004600481490296007400380af08d607dc207804f00220f2c0108079058102ae1038113041e0cec12482f5018e0004084400b8156002c15282a303c902ae05581ab03b602840518348815707440e9809f0759016e1af8301029d008e149829104b1002e04f800a803f0a8c0e581d4801702d40058167003e02840518346803f076c14882930155002e0d581af035a0694005828b03a60ebc1bd81270189002e114800b003e016c0f88473028e120c0a9830505520c7c075802308f212040cf80b5038a05fa05ac1d103a60eb202dc0f7003e016c0c0800b02b20534005405b816a061c02d800b03e2054c185832f03a2070413c810301ea0fc2081c04502f102d60c0801f820602d40c681890306007c1fe804507a5016e1ff804507a9007e005801f00460c8418d81a0803f007c0b583f701d60c5418d8196803f058418e832f008a0f441ea81d10386022404783bb003e06bc02d40b5816a064c20240b58206120c0e980b506320c4c1ed816b02ca11e2081c1a90016040c19383110326101405ac18508fa02d40bb41a9831a060c0058103064e0c440d0c19702c3058402283ce832f065c1fd415981ee07c40ac81a1095e0ee20d0c3050622065e05a80e907d1056600a815902c1053607b83fb03e200540ab830f01e20b840a68422816b074405a4193808a0f6a081c1d3020506061fa8045079905fe0bf818e828f074c12a8153028e06a20bcc0f5079105860e8816082ef039c229402383a2074c116819680170f7c0bc84610046104c0bb848901a610bc1068079001600bc01080cf088905e606b81a1091105de1208477045201140c040eb83a603aa0b0c03502f1008e01181930915008e1208477034212240b0847f03a2074c109817706320c4c01141a1832608a42454193848211dc0c68409008a0f7a0c0c48b031a10220b0c24108ee06040bf824108ee007c0e881d302c2075411a819303ae0a4402d80a103420eb20b0c25b0916090423b816f04521222011c16d07be11ec011816084b709040c18476848309041b2842e84830f7c02280ef0811037e19e803701be020c1534125840e0084182812504920a3a11ac0b303ad07fe0ff8240846708d411982a084b3059c055c331015606520cec06d034e0672121c0b1039a08fe0d781d680cf005c05f806700bd01f606b807c844f07340c940c5818a0542112c223050d06c6066811c821f02cc0d882a503b5000e0108003016d021e1368086807300e4087421f802e124210ec12702a1032610380c8842b088c14241a38346076a032c21503d1016e02d80648437092c1c941c9864a0bfa053c227014d021e0e48086833b092c0ce41a38142068a105c1ad035e04ba062c0c504b5021604282ac8403002c24941f5856612ba0f5c1f306b107a60fc82e880c3005c03041bb802a055a0a2c26f0289064e05881d6814f08940f5409f838a05fc05381d9013e028c0dd82990325058e0ab82bd008105661448156829b07d418b4027804e082c0b140fb855a0c6c07d414786520c1a085c26504f9040e12a81a881f700d417540e1829a031412c4043808602a407983f281530d94031409b85f60abc17c404380c6010c1b2846280870294054804301360e0409e81490731010e0a48399027a010c1c040d5842a087a062c30106a9018e1f1800700c6107420c814901ce105c0988398813309641aa830102a1018e07983e280bb05240a58391027a0df2003c201020603141f1805d083e05240a5810b00b204340248007081607a411c80e1085a105c0318159028e026407d80d5084e09d42154159885a107c205827101ab03ec215821502b20d0c10f4063885a109420f840b083a035403180f70855035614d829501ee0a0a062c23b018a) (ReplayFast.packedGroup 5 0x60768000800700040768014800300040568003003a00a404980f7083611741f6801b017a0b7c18680068053007408f80ad005100760788002800f07cc0dd4003815a00040048003000e119424283d703f2003c010801501de038c11d8401089e115c01982190082022404682ad082201241a04015808a02a2003c003015a000400480c1000e03640008003000e07cc004814b002a04bc1b28077005e0ef200ac00103660024103825103d5001e11d80d101c603bc00481490296001c1f783eb07ce00541f6400781c607cc003801d01860f1200ec0090292052c02883c1078e0f0c00ac13102260e42003c00907b2014422f40038006001c0568009002a03bc20083eb080e007411b4015800e000400480630366021420083eb0806101c07e8207045e036c02b812c800700040a480030076038c00a836508550056000801506ca108420e842d042601fa001c03d01fa000400a80ad00060a5414d8283016e00dc1e0809b00c900de00a81490186113c243846504ee00dc044804281870054004832d00a20c2406884590082111a05bc003052a0a6c141814908ce11440198043011202da056c00106ca034c04280ad07c502fe0e58224804f02ec01382d680cf0a4414b829d00cd02c61b28000810b03bc14a80a5010a062c0ec4085807a02a203dc123049a0d8c0a840418066091415c82c306de01040a080d480cf0a8403381e3049d01a604b837280ab06c4097403780d20d1406a4023817e008a016c1a70496049c04c402b824e092c0d3806d03a608741ad82fd05fe0be41648323013a0b4c03d819b006e06d402a8139005600b404240238356059c01180b1032902fe0b38293053a06ac0d1408f8526023a041c1e1010501d60668074808f0afc02340b5816a0e8204ac169012902e62478045092902de00a8162816b049c1b540b3834e0e0a058c0a303b502be126821a815302a400040ab801e006424640938126035c1058172812702ac09580d7025205c40d5815d023e0e841b9839d01260672056c045077902ae06b8172814f04f41d4402f801e0084017409b878e0f7413b83d8804f0aa40134097824e0e8204ac0a70329017e0e8805e812707240a8408f85320a12045c06d0595007612b81f10039021e13582808107079c123407f84ee07a203ec0b3047d004e0d7801280f30a8c0e3407583b2028408e406b8162073415281d880cf097412f82a080c30e8c0a1838080bf020404d40118286004202ec093029d0166132827a80af07ec10982d1017d010e021809680a30494196402f83ea00ba027c1ad003d013605981d88087050c108401d845e02aa009c0b300ea))) (q (ReplayFast.packedGroup 4 0x2a006c013001a003c24c401786f204f41b6400b84e6002a006c01b0019005602d80588027006c055400f8032005c100400d801a087a005c00b0669002600582d28003013c0e58223001e0a8c0ad81d5048e002404781d9014201340d58247047200040098075025d004e09d82470472069411e811902420e8405780e0801f088c0ad81cb05460a04043826906ae028c04a40018002019a004c0010465001e00984a3019e126c00984a3001e127c2478009092e003400384a503f605b401384a080130024009c00704521292007c48f001e001c2528155002a125c06984a30196126c0928012802b001c25281f902bd004e068849c8013034c251400781ee02e2001c10f06ba090c005807d037a0714001838d071e0e2c132807b00260e1a001c00b00060ecc0038061029d001e01183b101020bfc04e807100260e9a001c39f021e002c0308081000e008c0a780110216017402f83af05fe00fc025806f05ee000c0dc4007810201dc00382f905f5001e13282ef06560abc16980ff020206e40db824b049a00e40128053063601ca001c03501f500060008295014a076c0d683330296082c05282950292052c1a683570242010c22c4001852a000405281db02de0024060800301da0362001c14b052a029410581da8003000c00080b10779) (q (ReplayFast.packedGroup 3 0xdcc1d0802b073900161c0839f00be008c036839c800300040e5833f009e0d7400f81cb039e00241118287067208f4002800703560042004c0bf028a0a8c00081cb009e005c01e801f06ba073c1ab80a104e200640f682210406063c03c828506a605d413180130062002408d80c102020bcc17782f705f205440a780b5012e02441818374801304441318005023e054417c82ef06b6040400480470042003410480c705ce0b94124830d05860b5c0ab80d50176129a009c23d00aa069408c81210356004a00cc04f010609ac10a401784460642009c3a1015e0262008c3ab002e00b40538388801f0114008400b84a6) (ReplayFast.packedGroup 2 0x400283a08003001c04f8023000209441d18003001201a41b9839d07020e7c007808a801306941138003013e002c004836b004602ca005c3750046069c1d2400985f60c040a181bf0216002c00a4005821e001c000809f06e600141d1400780d6090c04482270356))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9798 : (runProg 5 (evenMask 217) (s9798,get4 s9798 0) p9798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h42 h68 h84 h86 h88 h90 h104 h106
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4393 u26 26) u42 42) u90 90) u106 106)
  have u81 := (R (R (R (R Z4394 u26 26) u42 42) u90 90) u106 106)
  have u33 := (R (R (R (R Z4395 u26 26) u42 42) u90 90) u106 106)
  have u97 := (R (R (R (R Z4396 u26 26) u42 42) u90 90) u106 106)
  have u8 := (R (R (R (R (R Z4819 u26 26) u42 42) u72 72) u90 90) u106 106)
  have u23 := (R (R (R (R (R Z5424 u26 26) u42 42) u87 87) u90 90) u106 106)
  have u32 := (R (R (R (R (R Z5535 u26 26) u42 42) u90 90) u96 96) u106 106)
  have u100 := (R (R (R (R (R Z5544 u26 26) u36 36) u42 42) u90 90) u106 106)
  have u102 := (R (R (R (R (R Z5552 u26 26) u38 38) u42 42) u90 90) u106 106)
  have u56 := (R (R (R (R (R Z5569 u26 26) u42 42) u90 90) u106 106) u120 120)
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u16 := (R u32 (R u15 (R u8 Z766 8) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u39 := (R u56 (R u40 (R u8 Z2040 8) 40) 56)
  have u48 := (R u56 (R u40 (R u8 Z2050 8) 40) 56)
  have u55 := (R u63 (R u56 (R u23 Z2815 23) 56) 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u103 := (R (R (R (R (R Z5559 u26 26) u39 39) u42 42) u90 90) u106 106)
  have u112 := (R (R (R (R (R Z5568 u26 26) u42 42) u48 48) u90 90) u106 106)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s9798 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u49 Z2551 49),Z6090,(R u1 Z9 1)⟩,⟨(R u15 Z622 15),Z3224,Z6667,(R u15 Z622 15)⟩,⟨(R (R (R (R u23 (R Z1154 u7 7) 23) u24 24) u31 31) u55 55),Z3619,(R (R (R (R u23 (R Z1154 u7 7) 23) u24 24) u31 31) u55 55),(R (R (R (R u23 (R Z1154 u7 7) 23) u24 24) u31 31) u55 55)⟩,⟨(R u102 Z1955 102),(R (R (R (R Z5108 u26 26) u42 42) u90 90) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩⟩,⟨⟨(R u1 Z91 1),(R u102 Z2796 102),Z6202,(R u1 Z91 1)⟩,⟨(R u79 Z743 79),(R u127 (R Z3263 u111 111) 127),Z7119,(R u79 Z743 79)⟩,⟨(R u32 Z1400 32),Z3701,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2238 u111 111),(R (R (R (R Z5570 u26 26) u42 42) u90 90) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z2989 u26 26) u42 42),Z6286,(R (R Z272 u22 22) u38 38)⟩,⟨Z917,Z3412,Z917,Z917⟩,⟨Z1510,Z3813,Z1510,Z1510⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z5970 u68 68),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3112,Z6491,(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1075 u81 81) u87 87),Z3496,(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z3880,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨(R u113 Z2525 113),Z6030,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u49 Z2609 49),Z6099,(R u1 Z36 1)⟩,⟨Z671,Z3229,Z6707,Z671⟩,⟨(R (R Z1259 u17 17) u26 26),Z3635,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u102 Z1967 102),(R (R Z5172 u42 42) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩⟩,⟨⟨(R u65 Z130 65),(R u56 (R u40 Z2871 40) 56),Z6222,(R u65 Z130 65)⟩,⟨(R u79 Z749 79),Z3318,Z7852,(R u79 Z749 79)⟩,⟨(R u84 Z1428 84),Z3726,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R Z5687 u42 42) u106 106),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩⟩,⟨⟨Z406,(R (R Z3017 u90 90) u106 106),Z6306,Z406⟩,⟨(R (R Z969 u81 81) u87 87),Z3434,(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3830,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2384,(R Z5987 u68 68),Z2384,Z2384⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R u127 Z3151 127),Z6538,(R (R Z510 u90 90) u106 106)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z3517,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z3886,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2534 113),Z6043,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u100 (R u84 Z2693 84) 100),Z6158,(R u1 Z40 1)⟩,⟨Z690,(R u127 Z3249 127),(R Z6738 u68 68),Z690⟩,⟨Z1341,Z3642,Z1341,Z1341⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5509 u26 26) u90 90),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩⟩,⟨⟨Z194,(R u49 Z2927 49),Z6234,Z194⟩,⟨(R u112 (R u79 Z788 79) 112),Z3326,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1452,Z3756,Z1452,Z1452⟩,⟨(R u112 Z2287 112),(R (R Z5842 u42 42) u106 106),(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨(R u1 Z420 1),Z3071,Z6342,(R u1 Z420 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z3460,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),Z3854,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6007 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3177,Z6562,(R u15 Z531 15)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z3540,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R Z4967 u26 26) u90 90),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨(R u49 Z2543 49),Z6059,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u49 Z2719 49),Z6182,(R u1 Z44 1)⟩,⟨Z717,(R u127 Z3254 127),Z7043,Z717⟩,⟨Z1390,Z3663,Z1390,Z1390⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R (R (R Z5525 u26 26) u42 42) u90 90) u106 106),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩⟩,⟨⟨(R u1 Z213 1),(R u113 Z2947 113),Z6254,(R u1 Z213 1)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),Z3375,(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨Z1467,Z3774,Z1467,Z1467⟩,⟨Z2319,(R Z5955 u68 68),Z2319,Z2319⟩⟩,⟨⟨(R u65 Z440 65),(R Z3094 u64 64),Z6450,(R u65 Z440 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z3489,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),Z3868,(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6022 u68 68),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩⟩,⟨⟨Z579,Z3196,Z6595,Z579⟩,⟨(R u86 Z1119 86),Z3614,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R (R Z1893 u33 33) u38 38) u39 39),(R (R Z4995 u42 42) u106 106),(R (R (R Z1893 u33 33) u38 38) u39 39),(R (R (R Z1893 u33 33) u38 38) u39 39)⟩,⟨(R u49 Z2547 49),Z6070,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u113 Z2576 113),Z6094,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z630 15),Z3225,Z6683,(R u15 Z630 15)⟩,⟨Z1235,Z3620,Z1235,Z1235⟩,⟨(R u102 Z1956 102),(R (R Z5109 u26 26) u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩⟩,⟨⟨(R u1 Z92 1),(R u102 (R u86 Z2799 86) 102),Z6203,(R u1 Z92 1)⟩,⟨(R u79 Z744 79),(R u127 (R u112 Z3293 112) 127),Z7125,(R u79 Z744 79)⟩,⟨(R u32 Z1401 32),Z3719,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2240 u111 111),(R (R (R (R Z5571 u26 26) u42 42) u90 90) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z2990 u26 26) u42 42),Z6290,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u23 Z934 23),Z3417,(R u23 Z934 23),(R u23 Z934 23)⟩,⟨(R u32 Z1516 32),Z3816,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R Z5978 u68 68),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3124,Z6494,(R (R Z484 u26 26) u42 42)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z3498,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z3881,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R u113 Z2526 113),Z6034,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u49 Z2610 49),Z6102,(R u1 Z37 1)⟩,⟨Z676,(R u63 Z3242 63),Z6711,Z676⟩,⟨(R (R Z1282 u81 81) u90 90),Z3637,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u102 Z1968 102),(R (R Z5173 u42 42) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩⟩,⟨⟨(R u8 Z146 8),Z2912,Z6226,(R u8 Z146 8)⟩,⟨(R u79 Z751 79),Z3320,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u84 Z1429 84),Z3733,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R Z5691 u42 42) u106 106),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩⟩,⟨⟨(R u1 Z408 1),(R u63 Z3024 63),Z6310,(R u1 Z408 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z3437,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3842,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z5990 u68 68),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R u127 Z3152 127),Z6546,(R (R Z511 u90 90) u106 106)⟩,⟨(R u86 Z1108 86),Z3521,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u100 Z1846 100),(R (R Z4907 u26 26) u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6050,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u49 Z2706 49),Z6167,(R u1 Z41 1)⟩,⟨(R Z694 u16 16),(R u127 Z3250 127),(R Z6754 u68 68),(R Z694 u16 16)⟩,⟨Z1343,Z3644,Z1343,Z1343⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R Z5515 u26 26) u90 90),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩⟩,⟨⟨(R u1 Z200 1),(R u113 Z2940 113),Z6242,(R u1 Z200 1)⟩,⟨(R u112 (R u79 Z791 79) 112),Z3352,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1454,Z3763,Z1454,Z1454⟩,⟨(R u100 Z2288 100),(R (R Z5846 u42 42) u106 106),(R u100 Z2288 100),(R u100 Z2288 100)⟩⟩,⟨⟨(R u1 Z421 1),Z3074,Z6343,(R u1 Z421 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z3465,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),Z3861,(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6011 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z536,Z3182,Z6563,Z536⟩,⟨(R u88 (R u86 Z1116 86) 88),Z3542,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u104 104),(R (R (R (R Z4972 u26 26) u42 42) u90 90) u106 106),(R (R u100 (R Z1870 u68 68) 100) u104 104),(R (R u100 (R Z1870 u68 68) 100) u104 104)⟩,⟨(R u49 Z2544 49),Z6062,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2745 113),Z6186,(R u1 Z45 1)⟩,⟨Z718,(R u127 Z3256 127),Z7057,Z718⟩,⟨Z1392,Z3665,Z1392,Z1392⟩,⟨Z2212,(R (R Z5531 u26 26) u90 90),Z2212,Z2212⟩⟩,⟨⟨(R u65 Z239 65),(R u113 Z2958 113),Z6262,(R u65 Z239 65)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z3378,(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨Z1500,Z3793,Z1500,Z1500⟩,⟨(R Z2345 u111 111),(R Z5959 u68 68),(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3096 u64 64),Z6454,(R u65 Z441 65)⟩,⟨Z1023,Z3491,Z1023,Z1023⟩,⟨(R u102 (R u100 Z1750 100) 102),Z3874,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6023 u68 68),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩⟩,⟨⟨(R Z590 u16 16),(R Z3200 u64 64),Z6599,(R Z590 u16 16)⟩,⟨(R u86 Z1122 86),Z3615,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R Z5036 u42 42) u106 106),(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,⟨(R u49 Z2548 49),Z6071,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u49 Z2597 49),Z6095,(R u65 Z21 65)⟩,⟨Z643,Z3227,Z6702,Z643⟩,⟨Z1247,Z3632,Z1247,Z1247⟩,⟨(R u102 Z1957 102),(R (R Z5114 u26 26) u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩⟩,⟨⟨(R u1 Z102 1),(R u127 (R u103 Z2846 103) 127),Z6210,(R u1 Z102 1)⟩,⟨(R u79 Z745 79),(R u127 (R u112 Z3296 112) 127),Z7126,(R u79 Z745 79)⟩,⟨Z1404,Z3722,Z1404,Z1404⟩,⟨Z2242,(R (R Z5572 u26 26) u90 90),Z2242,Z2242⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R (R Z3014 u90 90) u106 106),Z6291,(R u40 (R u8 Z366 8) 40)⟩,⟨(R u23 Z935 23),Z3418,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u86 Z1535 86),Z3817,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z5982 u68 68),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩⟩,⟨⟨(R Z507 u106 106),(R u63 Z3127 63),Z6522,(R Z507 u106 106)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z3501,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R (R Z1789 u33 33) u36 36),Z3884,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2527 113),Z6038,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 Z2636 113),Z6106,(R u1 Z38 1)⟩,⟨Z688,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u64 64),(R Z6731 u68 68),Z688⟩,⟨(R (R Z1283 u81 81) u90 90),Z3639,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u102 Z1969 102),(R (R Z5176 u42 42) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩⟩,⟨⟨(R u8 Z152 8),(R u49 Z2920 49),Z6230,(R u8 Z152 8)⟩,⟨(R u79 Z752 79),Z3321,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u84 Z1440 84),Z3739,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R (R Z5838 u42 42) u106 106),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩⟩,⟨⟨(R u1 Z414 1),(R u63 Z3025 63),Z6326,(R u1 Z414 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z3445,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z3847,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z5991 u68 68),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩⟩,⟨⟨(R u15 Z519 15),(R u127 Z3153 127),Z6554,(R u15 Z519 15)⟩,⟨(R u88 (R u86 Z1113 86) 88),Z3524,(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u100 Z1847 100),(R (R Z4914 u42 42) u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2541,Z6054,Z2541,Z2541⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u49 Z2707 49),Z6170,(R u1 Z42 1)⟩,⟨(R Z695 u16 16),(R u127 Z3252 127),Z6890,(R Z695 u16 16)⟩,⟨Z1355,Z3645,Z1355,Z1355⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R Z5519 u26 26) u90 90),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩⟩,⟨⟨(R u1 Z201 1),(R u113 Z2943 113),Z6246,(R u1 Z201 1)⟩,⟨Z864,Z3359,Z864,Z864⟩,⟨Z1455,Z3765,Z1455,Z1455⟩,⟨Z2314,Z5915,Z2314,Z2314⟩⟩,⟨⟨(R u1 Z424 1),Z3085,Z6410,(R u1 Z424 1)⟩,⟨(R u84 Z1011 84),Z3467,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z3864,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6015 u68 68),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩⟩,⟨⟨(R u79 Z544 79),Z3194,Z6566,(R u79 Z544 79)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z3553,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z1871,(R (R Z4974 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u49 Z2545 49),Z6063,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2753,Z6190,(R u65 Z69 65)⟩,⟨(R (R (R u15 (R Z741 u7 7) 15) u16 16) u31 31),(R u127 Z3257 127),Z7107,(R (R (R u15 (R Z741 u7 7) 15) u16 16) u31 31)⟩,⟨Z1393,Z3666,Z1393,Z1393⟩,⟨Z2214,(R (R (R (R Z5566 u26 26) u42 42) u90 90) u106 106),Z2214,Z2214⟩⟩,⟨⟨Z247,Z2965,Z6278,Z247⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),Z3380,(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R u32 Z1503 32),Z3794,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2348,(R Z5962 u68 68),Z2348,Z2348⟩⟩,⟨⟨(R u65 Z452 65),Z3100,Z6482,(R u65 Z452 65)⟩,⟨(R u23 Z1038 23),Z3493,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z1765,Z3875,Z1765,Z1765⟩,⟨(R u49 Z2515 49),(R Z6026 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z612 u68 68),(R Z3201 u64 64),Z6623,(R Z612 u68 68)⟩,⟨(R u86 Z1127 86),Z3616,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z5102 u26 26) u90 90),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u49 Z2549 49),Z6083,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u49 Z2598 49),Z6098,(R u65 Z28 65)⟩,⟨(R u79 Z648 79),Z3228,Z6706,(R u79 Z648 79)⟩,⟨Z1254,Z3633,Z1254,Z1254⟩,⟨(R u102 Z1958 102),(R (R Z5120 u42 42) u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩⟩,⟨⟨(R u1 Z104 1),(R u127 (R u103 Z2849 103) 127),Z6218,(R u1 Z104 1)⟩,⟨(R u79 Z748 79),Z3317,Z7255,(R u79 Z748 79)⟩,⟨(R u32 Z1413 32),Z3725,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2252,(R (R Z5637 u42 42) u106 106),Z2252,Z2252⟩⟩,⟨⟨(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24),(R (R Z3015 u90 90) u106 106),Z6302,(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24)⟩,⟨(R (R Z941 u17 17) u20 20),Z3425,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z1549 u90 90) u96 96),Z3823,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u112 Z2377 112),(R Z5986 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R u63 Z3137 63),Z6526,(R (R Z508 u90 90) u106 106)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z3505,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z3885,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2531 113),Z6042,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2671 u20 20) u36 36),Z6130,(R u1 Z39 1)⟩,⟨Z689,(R u127 Z3248 127),(R Z6737 u68 68),Z689⟩,⟨(R Z1287 u81 81),Z3641,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5177 u42 42) u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R u49 Z2921 49),Z6231,(R (R Z165 u20 20) u36 36)⟩,⟨(R u79 Z754 79),Z3325,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1443 u90 90) u96 96),Z3746,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R (R Z5841 u42 42) u106 106),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩⟩,⟨⟨(R u1 Z415 1),(R u127 Z3049 127),Z6338,(R u1 Z415 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z3456,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),Z3848,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨(R u112 Z2390 112),(R Z5999 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R u15 Z530 15),(R u127 Z3154 127),Z6558,(R u15 Z530 15)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z3536,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u100 Z1858 100),(R (R Z4966 u26 26) u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2542 49),Z6058,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u49 Z2718 49),Z6174,(R u1 Z43 1)⟩,⟨Z716,(R u127 Z3253 127),Z7042,Z716⟩,⟨Z1356,Z3661,Z1356,Z1356⟩,⟨(R (R Z2104 u33 33) u42 42),(R (R Z5520 u26 26) u90 90),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩⟩,⟨⟨(R u1 Z211 1),(R u113 Z2946 113),Z6250,(R u1 Z211 1)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),Z3372,(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨Z1465,Z3773,Z1465,Z1465⟩,⟨Z2318,(R Z5954 u68 68),Z2318,Z2318⟩⟩,⟨⟨(R u1 Z426 1),Z3086,Z6438,(R u1 Z426 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z3488,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),Z3866,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6018 u68 68),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩⟩,⟨⟨Z565,Z3195,Z6567,Z565⟩,⟨(R u88 (R u86 Z1118 86) 88),Z3613,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R (R Z1892 u33 33) u38 38) u39 39),(R (R Z4977 u26 26) u90 90),(R (R (R Z1892 u33 33) u38 38) u39 39),(R (R (R Z1892 u33 33) u38 38) u39 39)⟩,⟨(R u49 Z2546 49),Z6067,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2778 u22 22) u38 38),Z6194,(R u65 Z70 65)⟩,⟨(R u79 Z742 79),(R u127 Z3261 127),Z7118,(R u79 Z742 79)⟩,⟨Z1394,Z3697,Z1394,Z1394⟩,⟨Z2217,(R (R (R (R Z5567 u26 26) u42 42) u90 90) u106 106),Z2217,Z2217⟩⟩,⟨⟨(R u8 Z258 8),(R Z2987 u26 26),Z6282,(R u8 Z258 8)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z3397,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u32 Z1504 32),Z3810,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2358,(R Z5966 u68 68),Z2358,Z2358⟩⟩,⟨⟨(R Z480 u26 26),Z3109,Z6486,(R Z480 u26 26)⟩,⟨(R (R Z1048 u17 17) u22 22),Z3495,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z3879,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6027 u68 68),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩⟩,⟨⟨(R Z616 u68 68),Z3222,Z6627,(R Z616 u68 68)⟩,⟨(R (R (R (R u23 (R Z1153 u7 7) 23) u24 24) u31 31) u55 55),Z3618,(R (R (R (R u23 (R Z1153 u7 7) 23) u24 24) u31 31) u55 55),(R (R (R (R u23 (R Z1153 u7 7) 23) u24 24) u31 31) u55 55)⟩,⟨(R u103 (R u102 Z1899 102) 103),(R (R Z5103 u26 26) u90 90),(R u103 (R u102 Z1899 102) 103),(R u103 (R u102 Z1899 102) 103)⟩,⟨(R u49 Z2550 49),Z6087,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9798 ok9798)
