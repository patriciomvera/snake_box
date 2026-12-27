import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30248 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 1867908) (lf 9150548926545760272430) (lf 1867908) (lf 1867908)) (node (lf 131405532684431) (lf 1004411579695415334) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 972854491231944716) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 117660629778496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307530389) (lf 1004418177570586674) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135043461982863588) (lf 8707908119275567382548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570453523) (lf 117657408552976) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184553) (lf 8855446079352376918102) (lf 136902151184553) (lf 136902151184553)) (node (lf 2072795) (lf 1062958376529264710) (lf 2072795) (lf 2072795)) (node (lf 16846315707) (lf 1098976173398310960) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 8265123215508996046876) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 1004403881369075724) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 8707493781512778776584) (lf 6912794663) (lf 6912794663)) (node (lf 17249050873) (lf 7969930289725995352120) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981128999046) (lf 1523770) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16174948559) (lf 882810541734133802) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991999184944) (lf 7748479264659274694668) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 702640716170477700) (lf 3342709) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695688721) (lf 9298167925027583557696) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470204565) (lf 1004421476508172344) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 1098969576328527910) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 116557896908816) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399583387) (lf 127558314950719) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 1062960569982378058) (lf 778319) (lf 778319)) (node (lf 16980599021) (lf 1098981670956531760) (lf 16980599021) (lf 16980599021))) (node (node (lf 12684861589) (lf 8855256902879259574312) (lf 12684861589) (lf 12684861589)) (node (lf 126458200178887) (lf 1004418175020449804) (lf 126458200178887) (lf 126458200178887)) (node (lf 13282196226605860044840) (lf 882780298319101960) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293443) (lf 8560226102284798001212) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335497) (lf 1966192) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512453668972429395) (lf 122607894986800) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1153054011731804368) (lf 7969759133148945661972) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9346855575561) (lf 3359103) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213598867) (lf 119861129461846) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 1098983325056270396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 828755793683021866) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905047) (lf 92369446043676) (lf 14429905047) (lf 14429905047)) (node (lf 8389107741) (lf 882780300131205128) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 972892974609006674) (lf 942187) (lf 942187)) (node (lf 1056863) (lf 972888576092618800) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 8855446054063609479208) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 105013292957716) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976939) (lf 8560136001704948105224) (lf 7449976939) (lf 7449976939)) (node (lf 3522841) (lf 9003074065242245660740) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751602697) (lf 3375457) (lf 2751602697) (lf 2751602697)) (node (lf 1053944579064422538) (lf 138553095848026) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1089990970954113170) (lf 122609640030256) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846315699) (lf 9002839851673342902292) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697043081) (lf 8855193839290336739344) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925158) (lf 8265096221399022469198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454570708) (lf 1044957722250641476) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 9445854497302812229816) (lf 9002857878166480322602) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 1062924286098661384) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 1099000919121363032) (lf 15906709733) (lf 15906709733)) (node (lf 2023647) (lf 1099008059235991600) (lf 2023647) (lf 2023647))) (node (node (lf 532513) (lf 100067235512366) (lf 532513) (lf 532513)) (node (lf 15906513037) (lf 1044957719029415956) (lf 15906513037) (lf 15906513037)) (node (lf 13429788193594314408036) (lf 6936723446222775697420) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522863)))) (node (node (node (node (lf 155659) (lf 3506497) (lf 155659) (lf 155659)) (node (lf 56628003266567) (lf 9150666020136072118318) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092566125265038) (lf 1004421475300212774) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943791) (lf 6936804511016068513804) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3211631) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 136352327729216) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319301) (lf 1044957721042681906) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982748884) (lf 6936741474914936373286) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161191059) (lf 138548129792016) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475176) (lf 9150593986731289870426) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101239453) (lf 1099000917913403462) (lf 15101239453) (lf 15101239453)) (node (lf 2072701) (lf 909828284765110320) (lf 2072701) (lf 2072701))) (node (node (lf 10477894764999764770828) (lf 95668786282536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 178127595151364) (lf 882782499154460684) (lf 178127595151364) (lf 178127595151364)) (node (lf 15638257831) (lf 747672308155727880) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 9002956965054864048184) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1572928) (lf 26940786663433) (lf 26940786663433)) (node (lf 132505178595473) (lf 936853737262678058) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225898279994892218925104) (lf 8707745985290935238668) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5301723143) (lf 3424633) (lf 5301723143) (lf 5301723143)) (node (lf 4362477585) (lf 117661569302606) (lf 4362477585) (lf 4362477585)) (node (lf 47834326425623) (lf 1062950674377728056) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621122665) (lf 8560118003799113007142) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 116558232961156) (lf 131951059927056) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029082) (lf 860268901815189512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 945870277333106768) (lf 1827023) (lf 1827023)) (node (lf 17249050869) (lf 945863679390810160) (lf 17249050869) (lf 17249050869))) (node (node (lf 270359) (lf 8855301938875533361192) (lf 270359) (lf 270359)) (node (lf 1035945575865442438) (lf 1044940126306500620) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136904835915945) (lf 945830694041813000) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211529) (lf 9002983988851651575868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 9597689991) (lf 9597689991)) (node (lf 15637881001) (lf 117661569302606) (lf 15637881001) (lf 15637881001)) (node (lf 12470512453668972421138) (lf 107764957872176) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7852679219) (lf 882786895388868628) (lf 7852679219) (lf 7852679219))) (node (node (lf 44532435656717) (lf 3506559) (lf 44532435656717) (lf 44532435656717)) (node (lf 133053390676114) (lf 138552827412566) (lf 133053390676114) (lf 133053390676114)) (node (lf 66526963769431) (lf 1004411581708681284) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283625) (lf 972870983906361386) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2214764553) (lf 9150341751067296202780) (lf 2214764553) (lf 2214764553)) (node (lf 105565801365660) (lf 909832137216704520) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990885) (lf 1062964968028889170) (lf 1990885) (lf 1990885)) (node (lf 974943) (lf 972891874627551280) (lf 974943) (lf 974943))) (node (node (lf 1826971) (lf 100067235512366) (lf 1826971) (lf 1826971)) (node (lf 15906513099) (lf 1004406080929234964) (lf 15906513099) (lf 15906513099)) (node (lf 7181262891) (lf 8707836055084459556872) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 9003074085033454960744) (lf 3522845) (lf 3522845)))) (node (node (node (lf 756683911430455428) (lf 3490145) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4093992973) (lf 8265006136212335362102) (lf 4093992973) (lf 4093992973)) (node (lf 48933972369429) (lf 127550328922160) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867123) (lf 8560136008302017871892) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7674566190327676371080) (lf 7084333429808762830864) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515577) (lf 9150548944137946316878) (lf 1515577) (lf 1515577)) (node (lf 136354476007638) (lf 1098986074036666436) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615731) (lf 9002983978956046925866) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107144219) (lf 9150449837458353291292) (lf 6107144219) (lf 6107144219)) (node (lf 35738222010417) (lf 860268902083624972) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 1099005860212703327) (lf 16443613413) (lf 16443613413)) (node (lf 9445859000902036996286) (lf 7305757431078695960632) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6510092321) (lf 105564793733166) (lf 6510092321) (lf 6510092321)) (node (lf 1941645) (lf 1099000914557960212) (lf 1941645) (lf 1941645)) (node (lf 139104396091621) (lf 6936741460621285212172) (lf 139104396091621) (lf 139104396091621)) (lf 3277107)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 10847144912192706764806) (lf 1490998) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 53331750412305) (lf 1098983323579875366) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855513644349823500462) (lf 7969822179145682452492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1946263563) (lf 3457393) (lf 1946263563) (lf 1946263563)) (node (lf 1071961176664260750) (lf 9298113881832055013440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443449557) (lf 882806688410271800) (lf 16443449557) (lf 16443449557)) (node (lf 7986667575) (lf 846767993437683750) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 9150404794865009737744) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 122604673818632) (lf 33539064487979) (lf 33539064487979)) (node (lf 2072789) (lf 1004418179181199434) (lf 2072789) (lf 2072789)) (node (lf 14020102025499227619436) (lf 1044936275599491120) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478020867438799912972) (lf 1376296) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1630279) (lf 1004411577950584844) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8707610875103090622472) (lf 16577781927) (lf 16577781927)) (node (lf 17248952513) (lf 8707908139066776682552) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 131954281152576) (lf 57727112241161) (lf 57727112241161)) (node (lf 132506252353681) (lf 1004421475568648234) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347177) (lf 9002983962463372509196) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745239183) (lf 3187075) (lf 11745239183) (lf 11745239183)) (node (lf 62126769446929) (lf 136353267253326) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748119) (lf 882808887433527356) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 7674692302657953431590) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 450583) (lf 8265096187314162008080) (lf 450583) (lf 450583)) (node (lf 4362575931) (lf 1004396184519131144) (lf 4362575931) (lf 4362575931)) (node (lf 12987084341976450596896) (lf 1044949475577888848) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980549869) (lf 1098986069003108400) (lf 16980549869) (lf 16980549869))) (node (node (lf 221199) (lf 116559507521576) (lf 221199) (lf 221199)) (node (lf 58829979607051) (lf 1062926485121916940) (lf 58829979607051) (lf 58829979607051)) (node (lf 136905372803241) (lf 1098953083654111240) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326221) (lf 8560226106682844512324) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (node (lf 133604958691475) (lf 122608834625584) (lf 133604958691475) (lf 133604958691475)) (node (lf 7718199347) (lf 972858889278455828) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429028706310520840) (lf 7084252365015470014480) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 65424767508519) (lf 138553095848026) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 936856487451033668) (lf 6510288981) (lf 6510288981)) (node (lf 136905641238713) (lf 6936804527508742930474) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5973155861) (lf 102265050841116) (lf 5973155861) (lf 5973155861)) (node (lf 138551150198940) (lf 1004417075240370184) (lf 138551150198940) (lf 138551150198940)) (node (lf 133056612319460) (lf 1044953873624399960) (lf 133056612319460) (lf 133056612319460)) (node (lf 2105591) (lf 1044950569250865200) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 113261375242286) (lf 1564815) (lf 1564815)) (node (lf 1941707) (lf 909808494965243924) (lf 1941707) (lf 1941707)) (node (lf 15906726059) (lf 666609713886167052) (lf 15906726059) (lf 15906726059)) (lf 3522847))) (node (node (node (lf 92368641532036) (lf 3195235) (lf 92368641532036) (lf 92368641532036)) (node (lf 7315365937) (lf 123157516910646) (lf 7315365937) (lf 7315365937)) (node (lf 64327403610181) (lf 129757338239024) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724918087124272316500) (lf 7969876226739257507860) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 936836693155217544) (lf 9150368766067990708240) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3825655849) (lf 8265123246295321624660) (lf 3825655849) (lf 3825655849)) (node (lf 12765696389844703002650) (lf 936857586962661446) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8255332443) (lf 846774590507466800) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361555) (lf 117658213859356) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288176160) (lf 1004393985764278284) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876165) (lf 1099008066416705644) (lf 1876165) (lf 1876165)) (node (lf 8658067553) (lf 9002857885863061717048) (lf 8658067553) (lf 8658067553))) (node (node (lf 12953329809) (lf 113261375242286) (lf 12953329809) (lf 12953329809)) (node (lf 61028331806795) (lf 122606686961702) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135039063399416036) (lf 8707628891700623392780) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424567)))) (node (node (node (node (lf 80273610948740) (lf 3342661) (lf 80273610948740) (lf 80273610948740)) (node (lf 100616656707719) (lf 123157516910646) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513262256791076880) (lf 122606955397162) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129722695761) (lf 7231970430594467725324) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731940491) (lf 3178869) (lf 9731940491) (lf 9731940491)) (node (lf 3288719377) (lf 9150548936441364922432) (lf 3288719377) (lf 3288719377)) (node (lf 134704738771093) (lf 936849883938816056) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130743) (lf 945847186716229670) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946329107) (lf 8855301925681393827856) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550600218) (lf 107764958093380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 1044946177043005514) (lf 1826911) (lf 1826911)) (node (lf 14020102025498824900668) (lf 936852081955274800) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 103914654638229) (lf 123156577386536) (lf 103914654638229) (lf 103914654638229)) (node (lf 1468220762757849094) (lf 936853735249412108) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 13282196226605860044900) (lf 8707628889501600137224) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3187075) (lf 8560172059089269456956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 1736788) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026200147) (lf 1099000916034355242) (lf 63228026200147) (lf 63228026200147)) (node (lf 9445818464107210014928) (lf 6936723450620822208532) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11745222791) (lf 3416479) (lf 11745222791) (lf 11745222791)) (node (lf 1378164161762451474) (lf 123159530176596) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 9076798002144061571270) (lf 1004418178241675324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 9002857875967457067046) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159251) (lf 8855446040869469945872) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 860288693024784392) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 1062963868517261392) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 1044943972181000240) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319067) (lf 131952670539816) (lf 1319067) (lf 1319067)) (node (lf 1486246157188947978) (lf 1099000914021089292) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1117020816129425576) (lf 8560117987306438590472) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326229) (lf 8707836088069808390212) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 13356032135) (lf 13356032135)) (node (lf 102266259726474) (lf 138552693194836) (lf 102266259726474) (lf 102266259726474)) (node (lf 1089990970954121427) (lf 114362027737136) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662515) (lf 7231952420594004721684) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 92368640737296) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 136355548954736) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 1004418178778546244) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303956054201) (lf 7305757423382114566186) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10330573028833030750228) (lf 116558702215196) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 516155) (lf 1044940126038065160) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 1062968266563772504) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 1062968266563715120) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 131953073193006) (lf 2214830097) (lf 2214830097)) (node (lf 15906513093) (lf 1004418175557320724) (lf 15906513093) (lf 15906513093)) (node (lf 9224444023324234301610) (lf 8707529812508821061644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391789))) (node (node (node (lf 5033271307) (lf 3342691) (lf 5033271307) (lf 5033271307)) (node (lf 11068532865974057385996) (lf 123157785346106) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 12544308436063486623764) (lf 882810542271004722) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104933028069) (lf 7969939277134040809492) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3422724115) (lf 105562780467216) (lf 3422724115) (lf 3422724115)) (node (lf 8120639529) (lf 9298167936022699835476) (lf 8120639529) (lf 8120639529)) (node (lf 1843419) (lf 972886383981690950) (lf 1843419) (lf 1843419)) (node (lf 16980599027) (lf 945853783786012720) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 136349911810076) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305118368) (lf 76972189679628) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274567) (lf 6789032397843495747592) (lf 7047274567) (lf 7047274567)) (node (lf 8658034753) (lf 9002893914660080746552) (lf 8658034753) (lf 8658034753))) (node (node (lf 1376388) (lf 136351119769646) (lf 1376388) (lf 1376388)) (node (lf 131405666967751) (lf 860290894061338662) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960495) (lf 891789696731316236) (lf 7449960495) (lf 7449960495)) (lf 3391803))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 8855419035764380090414) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297862) (lf 1004413778718703654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 1044912086343614476) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 119859653066816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916741) (lf 972882534818578482) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982863572) (lf 9003056024455457079316) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10134659219) (lf 119856431841296) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 9150593984532266614870) (lf 105565532897448) (lf 105565532897448)) (node (lf 1794205) (lf 1062958370959122502) (lf 1794205) (lf 1794205)) (node (lf 16846250203) (lf 846777889042399280) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944730714125) (lf 9298275991627431346204) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 860290892316508172) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 666607514862911496) (lf 16040927463) (lf 16040927463)) (node (lf 17249050865) (lf 8560226100085774745656) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 123157785346106) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448465) (lf 1004410480452206634) (lf 14027448465) (lf 14027448465)) (node (lf 111225344864161882050265136) (lf 8560136003903971360780) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3154255887) (lf 3252619) (lf 3154255887) (lf 3154255887)) (node (lf 4362477609) (lf 9150666030031676768320) (lf 4362477609) (lf 4362477609)) (node (lf 9002984002601856041108) (lf 1044940129259290680) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 6936804525309719674918) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 117657408552976) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393259) (lf 860264503768612872) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 1062972121162809418) (lf 1843423) (lf 1843423)) (node (lf 139105067180221) (lf 891820483057057840) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12684861581) (lf 9150404808059149271080) (lf 12684861581) (lf 12684861581)) (node (lf 117661570228358) (lf 972882532268441612) (lf 117661570228358) (lf 117661570228358)) (node (lf 13282196226605860028456) (lf 891787497708060680) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326211) (lf 8707800054874742849596) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3227987) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160359) (lf 2031736) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470404365078758055954) (lf 105015977410608) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1153054011597586640) (lf 801722100888240148) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 18143082815497) (lf 3383707) (lf 18143082815497) (lf 18143082815497)) (node (lf 102266796662930) (lf 123159664394326) (lf 102266796662930) (lf 102266796662930)) (node (lf 1777753) (lf 1099000917242314812) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 846770192460939306) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 963870385950048390) (lf 7084306414808068325404) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557187741) (lf 1004410478170505224) (lf 106115557187741) (lf 106115557187741)) (node (lf 1594336947366314084) (lf 1004421478253002834) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 1007735) (lf 1044946171204288560) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 9150593959243499175976) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212746) (lf 122605479002132) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315742795) (lf 8707709954294892953608) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 8707908152260916215888) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061023700435124228) (lf 3408225) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094042155) (lf 131956428636256) (lf 4094042155) (lf 4094042155)) (node (lf 1744981) (lf 118760074313776) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 7231970434992514236436) (lf 16309182643) (lf 16309182643))) (node (node (lf 114909770817677) (lf 9297915697060171284496) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651925142) (lf 8855392031758801862734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687700) (lf 1062957277017636932) (lf 123159866687700) (lf 123159866687700)) (node (lf 9187586568371679461560) (lf 7453367404769078444074) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1946378259) (lf 7822284264148849655836) (lf 1946378259) (lf 1946378259)) (node (lf 1564855) (lf 1062972116733624328) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 1062977068226936936) (lf 16443580645) (lf 16443580645)) (node (lf 2023615) (lf 7969822200036403380274) (lf 2023615) (lf 2023615))) (node (node (lf 794657) (lf 8264961095818015064110) (lf 794657) (lf 794657)) (node (lf 1941701) (lf 1062930883168428052) (lf 1941701) (lf 1941701)) (node (lf 139104396091627) (lf 8707610877302113878028) (lf 139104396091627) (lf 139104396091627)) (lf 3178801)))) (node (node (node (node (lf 1161938600137375748) (lf 3522881) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 56628540137479) (lf 9298239972726016966702) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092016033906830) (lf 1044957720237375526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 7231952416195958210572) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 138551351017536) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 1062972119552196658) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147507) (lf 8707628905994274553894) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013723795) (lf 7084369458605781860368) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780456) (lf 9298167939321234718810) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2072801) (lf 936859779543466058) (lf 2072801) (lf 2072801)) (node (lf 68727732084845) (lf 936849882931986480) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478020867438799962132) (lf 8855220874082240544808) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1459221260487139332) (lf 1004410478438940684) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047)) (node (lf 17249018081) (lf 8560262128882793775160) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 116561118134336) (lf 57727649128487) (lf 57727649128487)) (node (lf 16175079633) (lf 1004417077522071594) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 8707754992490189996044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 3449251) (lf 5301985295) (lf 5301985295)) (node (lf 7583834161) (lf 119860592590926) (lf 7583834161) (lf 7583834161)) (node (lf 103367511432038939215151126) (lf 1062972119954849848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077785) (lf 8707691956389057855526) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 954848892909928580) (lf 136349106503696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 1004384089891045384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 1004418179583852624) (lf 1843297) (lf 1843297)) (node (lf 17249050861) (lf 972885277557686320) (lf 17249050861) (lf 17249050861))) (node (node (lf 270351) (lf 9150449844055423057960) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 1044912086343999500) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 972852292208689160) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227913) (lf 8707908141265799938108) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 15637749897) (lf 119860592590926) (lf 15637749897) (lf 15637749897)) (node (lf 120410953392339) (lf 107758515421232) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896979) (lf 891794094777827348) (lf 7986896979) (lf 7986896979))) (node (node (lf 44533509398541) (lf 3539327) (lf 44533509398541) (lf 44533509398541)) (node (lf 1089973376620322962) (lf 123159932829786) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510288983) (lf 909834889686761540) (lf 6510288983) (lf 6510288983)) (node (lf 141303956283609) (lf 1044928579018031146) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3825475605) (lf 95667980976156) (lf 3825475605) (lf 3825475605)) (node (lf 138551351550138) (lf 1004413776705437704) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925351) (lf 1062972121699680338) (lf 1925351) (lf 1925351)) (node (lf 909407) (lf 1044949469739221040) (lf 909407) (lf 909407))) (node (node (lf 1237135) (lf 102266258800686) (lf 1237135) (lf 1237135)) (node (lf 1663173) (lf 882786897200971796) (lf 1663173) (lf 1663173)) (node (lf 16040960235) (lf 9002983960264349253640) (lf 16040960235) (lf 16040960235)) (lf 3359007))) (node (node (node (lf 79174032212100) (lf 3514795) (lf 79174032212100) (lf 79174032212100)) (node (lf 7315365931) (lf 9150449851752004452406) (lf 7315365931) (lf 7315365931)) (node (lf 64327135158341) (lf 129749620351024) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867109) (lf 8707709960891962720276) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 936828446616682632) (lf 95667175669776) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558569) (lf 8265123242996786741326) (lf 35737953558569) (lf 35737953558569)) (node (lf 136354476007636) (lf 1098986069003329604) (lf 136354476007636) (lf 136354476007636)) (node (lf 8389615723) (lf 8707908131370195288106) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107127827) (lf 9298023790048298139676) (lf 6107127827) (lf 6107127827)) (node (lf 96716463925156082222497824) (lf 666609717040283660) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1941733) (lf 1099005867393450088) (lf 1941733) (lf 1941733)) (node (lf 2105473) (lf 7969840217733447778360) (lf 2105473) (lf 2105473))) (node (node (lf 10805813393) (lf 8265006131814288850990) (lf 10805813393) (lf 10805813393)) (node (lf 1062963874826322060) (lf 860280998456541222) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16175177957) (lf 7231889365801174908940) (lf 16175177957) (lf 16175177957)) (lf 3309875)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 116560447045686) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434513) (lf 1098969576328912934) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 8560117989505461846028) (lf 1974385) (lf 1974385))) (node (node (lf 1946296333) (lf 3482023) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664227982) (lf 8043744292016778559552) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564368533) (lf 1004410481391730744) (lf 14564368533) (lf 14564368533)) (node (lf 16712130803) (lf 882796790993518630) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 8855274904083629555728) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 122605479125012) (lf 67623924949035) (lf 67623924949035)) (node (lf 1745053) (lf 972888583004946506) (lf 1745053) (lf 1745053)) (node (lf 14020102025499227619388) (lf 1062950674377408560) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 103914386186389) (lf 116559507521576) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687948871) (lf 909832137485139980) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 765686706665242632) (lf 15503777959) (lf 15503777959)) (node (lf 17248821441) (lf 9003074058645175894072) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1155205) (lf 3490127) (lf 1155205) (lf 1155205)) (node (lf 31339370061833) (lf 136352327729216) (lf 31339370061833) (lf 31339370061833)) (node (lf 1080987069898670224) (lf 1044940128319766570) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856721) (lf 8707908114877520871436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892722831) (lf 3219847) (lf 13892722831) (lf 13892722831)) (node (lf 91882494649641645491159056) (lf 138552290541646) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415303) (lf 1004413780195098684) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943288) (lf 7969840207837843128358) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 712727) (lf 8855391997673941401616) (lf 712727) (lf 712727)) (node (lf 35738222026781) (lf 105012487651336) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471083827036192) (lf 1044949469739343952) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139104664527037) (lf 936857579513495600) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 778267) (lf 117659019165736) (lf 778267) (lf 778267)) (node (lf 1486246157188972619) (lf 1062972117002059788) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1117024664621465828) (lf 6936804508817045258248) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 8707800059272789360708) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3227993) (lf 13355835527) (lf 13355835527)) (node (lf 3959808043) (lf 119860995244116) (lf 3959808043) (lf 3959808043)) (node (lf 133605361377491) (lf 111063492804656) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 1044916484390125588) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072140) (lf 85771570872336) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855654) (lf 131956428636256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901717) (lf 936856481008582724) (lf 8120901717) (lf 8120901717)) (node (lf 136905641107641) (lf 7969822195638356869162) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5973155849) (lf 105563585773596) (lf 5973155849) (lf 5973155849)) (node (lf 138551351550108) (lf 1004418174752014344) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876069) (lf 1044953867785855064) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 1062964968028782640) (lf 2105583) (lf 2105583))) (node (node (lf 1826959) (lf 116559910174766) (lf 1826959) (lf 1826959)) (node (lf 1663117) (lf 1004413777510744084) (lf 1663117) (lf 1663117)) (node (lf 16040943787) (lf 6789068428839538032652) (lf 16040943787) (lf 16040943787)) (lf 3162407))) (node (node (node (lf 1138699) (lf 3228003) (lf 1138699) (lf 1138699)) (node (lf 7315267597) (lf 131953610063926) (lf 7315267597) (lf 7315267597)) (node (lf 48933972254741) (lf 134153237332016) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798484) (lf 9002893894868871446548) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1204243) (lf 9297942718657935556624) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 9150566961834990714964) (lf 8120639543) (lf 8120639543)) (node (lf 12765696389844702937114) (lf 936857580520210502) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8255332411) (lf 882803388063301680) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361547) (lf 119857237147676) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268019740704) (lf 860280996711710732) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (node (lf 8658067521) (lf 7748515317645549535288) (lf 8658067521) (lf 8658067521))) (node (node (lf 15100813457) (lf 116559910174766) (lf 15100813457) (lf 15100813457)) (node (lf 44535523106831) (lf 860285396503117862) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 828739301008605196) (lf 1957999) (lf 1957999)) (lf 3506487)))) (node (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 819750800968704134) (lf 131953610063926) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1513271052884099088) (lf 1004403883382341674) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129722695729) (lf 7305757406889440149516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86321394720901) (lf 3195253) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703087) (lf 8265123235300205346880) (lf 7583703087) (lf 7583703087)) (node (lf 16443416773) (lf 1004417078461595704) (lf 16443416773) (lf 16443416773)) (node (lf 16577880279) (lf 972868784883105830) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704491029) (lf 9150449830861283524624) (lf 5704491029) (lf 5704491029)) (node (lf 103916399648939) (lf 122608834625599) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 1044946171204460618) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 972880879511109680) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914654638221) (lf 131952670539816) (lf 103914654638221) (lf 103914654638221)) (node (lf 1468229558850871302) (lf 936825694683004940) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 108807751488355205487820840) (lf 801715503818473480) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3219847) (lf 8707746011679214305340) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1613957) (lf 3260753) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 1753174) (lf 12416524455) (lf 12416524455)) (node (lf 63228026216531) (lf 105015306240048) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837160) (lf 765693303735009300) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 3441021) (lf 13892706439) (lf 13892706439)) (node (lf 1378164162030886930) (lf 131955623329876) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 8191327264458147414166) (lf 972882535489667132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955257345633878072) (lf 8707800042780114944038) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429642899) (lf 9150666003643397701648) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 1004403881100640264) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 1062972121565462608) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 1062958370958917680) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 136350717116456) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 860278798225293332) (lf 14698537163) (lf 14698537163)) (node (lf 1117024664621465768) (lf 8707691939896383438856) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3375385) (lf 9002983993249698086980) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 128655344124075) (lf 123159664394326) (lf 128655344124075) (lf 128655344124075)) (node (lf 981902380739747986) (lf 114355585286192) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16577880275) (lf 7748461254658811691028) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059469) (lf 7084306408210998558736) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669491) (lf 138555109113976) (lf 135802102669491) (lf 135802102669491)) (node (lf 136903762043093) (lf 972885278027612228) (lf 136903762043093) (lf 136903762043093)) (node (lf 136904835801273) (lf 7674692304856976687146) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10330573028832359645192) (lf 123155772080156) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 516151) (lf 1044909887320743944) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1062972122102333528) (lf 7852630117) (lf 7852630117)) (node (lf 2056431) (lf 1098997064119550000) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 138550143057966) (lf 4362346525) (lf 4362346525)) (node (lf 14027366541) (lf 972882532805312532) (lf 14027366541) (lf 14027366541)) (node (lf 1941613) (lf 6272640659568023879692) (lf 1941613) (lf 1941613)) (lf 3359023))) (node (node (node (lf 2885804043) (lf 3178857) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 8043744288718243676218) (lf 1433647) (lf 1433647)) (node (lf 14564368595) (lf 882803389875388466) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028053) (lf 9002956945263654748180) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570207763) (lf 1179664) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719529) (lf 8265123247394833252438) (lf 106115288719529) (lf 106115288719529)) (node (lf 1794261) (lf 1004421477447696454) (lf 1794261) (lf 1794261)) (node (lf 16980599019) (lf 972875381952888880) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 138548935098396) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151800) (lf 122604942131212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 6936606350433440595976) (lf 7047274535) (lf 7047274535)) (node (lf 8657969249) (lf 7969885253729721565240) (lf 8657969249) (lf 8657969249))) (node (node (lf 1867944) (lf 8855392014166615818286) (lf 1867944) (lf 1867944)) (node (lf 114912858267791) (lf 1004406082137194534) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 909804095509233676) (lf 7449731119) (lf 7449731119)) (lf 3440955))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 30239724216359) (lf 8855446057362144362542) (lf 30239724216359) (lf 30239724216359)) (node (lf 8191291231262545068174) (lf 1004417077253636134) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194287) (lf 1062926485121531916) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3195245) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 123158187999296) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443416787) (lf 1004421476105519154) (lf 16443416787) (lf 16443416787)) (node (lf 1117027414004498644) (lf 9003074038853966594068) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10403094675) (lf 123154966773776) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780456) (lf 9298167937122211463254) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1843413) (lf 1062972120894373958) (lf 1843413) (lf 1843413)) (node (lf 16846250171) (lf 882806686598234160) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888187405) (lf 95668786282536) (lf 18143888187405) (lf 18143888187405)) (node (lf 178127595274309) (lf 1004406080392364044) (lf 178127595274309) (lf 178127595274309)) (node (lf 16577798375) (lf 6936642379230459625480) (lf 16577798375) (lf 16577798375)) (node (lf 17249050849) (lf 8707800052675719594040) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 131953878499386) (lf 1384489) (lf 1384489)) (node (lf 132506252353743) (lf 891817740988891178) (lf 132506252353743) (lf 132506252353743)) (node (lf 111225898279995991998988336) (lf 8707709956493916209164) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301739535) (lf 3375481) (lf 5301739535) (lf 5301739535)) (node (lf 3288670225) (lf 9298276011418640646208) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 1044957721445335096) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 7305739406784581795878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954848892909928580) (lf 119856431841296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010609527555859234970) (lf 630578720997998600) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 1098989367538212938) (lf 1827035) (lf 1827035)) (node (lf 16980598973) (lf 909834881834975280) (lf 16980598973) (lf 16980598973))) (node (node (lf 6936696433977169445004) (lf 105564391079976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 126457663250566) (lf 972854491702034444) (lf 126457663250566) (lf 126457663250566)) (node (lf 136905372803303) (lf 909801896485978120) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 9002947960054632546364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3277139) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 2064508) (lf 128104447402121) (lf 128104447402121)) (node (lf 12470512451469814947858) (lf 122608163455024) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1990771) (lf 828743699055116308) (lf 1990771) (lf 1990771))) (node (node (lf 26939175837705) (lf 3408255) (lf 26939175837705) (lf 26939175837705)) (node (lf 133053390700723) (lf 131955757547606) (lf 133053390700723) (lf 133053390700723)) (node (lf 53332287348821) (lf 891820491177246788) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456441) (lf 882798990016774186) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1543675913) (lf 92369446043676) (lf 1543675913) (lf 1543675913)) (node (lf 139101174472891) (lf 891817738707189768) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 1044950569250971730) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 1098989367538040880) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 9150666016837537234984) (lf 1269903) (lf 1269903)) (node (lf 14027415749) (lf 1004400583371014164) (lf 14027415749) (lf 14027415749)) (node (lf 7315742763) (lf 7969930263337716285448) (lf 7315742763) (lf 7315742763)) (node (lf 3473693) (lf 9002984000946279481426) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288686605) (lf 138554572243056) (lf 3288686605) (lf 3288686605)) (node (lf 48933972369477) (lf 122610042732592) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056519836713138) (lf 7674692292762348781588) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114909770817673) (lf 95667175669776) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653869361651826838) (lf 9150539936938691559502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570708) (lf 1062957271447494724) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 9445854497302006923448) (lf 8707746001783609655338) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1946378251) (lf 8265006121918684200988) (lf 1946378251) (lf 1946378251)) (node (lf 1564847) (lf 1098953083654496264) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 1062977062656868447) (lf 15638241477) (lf 15638241477)) (node (lf 1958111) (lf 8707908135768241799218) (lf 1958111) (lf 1958111))) (node (node (lf 4362346513) (lf 9297978763947629002798) (lf 4362346513) (lf 4362346513)) (node (lf 1613965) (lf 1062972117538930708) (lf 1613965) (lf 1613965)) (node (lf 16175177963) (lf 765688905688498188) (lf 16175177963) (lf 16175177963)) (lf 3326257)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109426215) (lf 102266795671606) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1712209) (lf 1062954526560845862) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7305739392490930634764) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624500363) (lf 3375473) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 8265096213702441074752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 1098976173398679602) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147479) (lf 801731996492890150) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 100065222246416) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261800) (lf 9150666047623862812768) (lf 136352328261800) (lf 136352328261800)) (node (lf 1843357) (lf 1004417079669555274) (lf 1843357) (lf 1843357)) (node (lf 70926889558125) (lf 945857082320945200) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478020867438799962124) (lf 100066832859176) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1459221260487139332) (lf 891817738975625228) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040911015) (lf 6936723444023752441864) (lf 16040911015) (lf 16040911015)) (node (lf 17249018049) (lf 8707836081472738623544) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122437) (lf 3342667) (lf 1122437) (lf 1122437)) (node (lf 31338833174537) (lf 119859653066816) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101206673) (lf 1004418177033715754) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107217) (lf 7969930265536739541004) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956875) (lf 3506553) (lf 9731956875) (lf 9731956875)) (node (lf 7583703057) (lf 123159127523406) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215052822) (lf 1098979471933562936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077753) (lf 7231970444888118886438) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116558702747780) (lf 138548129792016) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227823600260169882) (lf 1004393985495842824) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738332016672) (lf 972891875097378896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 141304224653501) (lf 1044942872669356080) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 778273) (lf 9298023796645367906344) (lf 778273) (lf 778273)) (node (lf 58829979639883) (lf 1044957718492545036) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789388457) (lf 1044909887320358920) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293449) (lf 9003056046445689634876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 123159127523406) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605092925651) (lf 122608700391472) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255332435) (lf 936830091722620948) (lf 8255332435) (lf 8255332435))) (node (node (lf 44533509398537) (lf 6420169578360718196752) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 909834883244310596) (lf 8120901719) (lf 8120901719)) (node (lf 141303956283577) (lf 1062942977795948586) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3825377289) (lf 8855220867485170778140) (lf 3825377289) (lf 3825377289)) (node (lf 1135012671898730652) (lf 936853734980976648) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990887) (lf 1098993765584724050) (lf 1990887) (lf 1990887)) (node (lf 115457138689183988937637950) (lf 1062963868517138480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 105564793733166) (lf 1564823) (lf 1564823)) (node (lf 15906463941) (lf 1004410478975811604) (lf 15906463941) (lf 15906463941)) (node (lf 16846266603) (lf 8707908112678497615880) (lf 16846266603) (lf 16846266603)) (lf 3440927))) (node (node (node (lf 92368171745412) (lf 3539297) (lf 92368171745412) (lf 92368171745412)) (node (lf 7315218445) (lf 113261912113206) (lf 7315218445) (lf 7315218445)) (node (lf 46734814781461) (lf 129755190755376) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 9002857866071852417044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 936836693155233932) (lf 8264925050528321617936) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4362543159) (lf 8265105231896812109908) (lf 4362543159) (lf 4362543159)) (node (lf 1794139) (lf 1099000917779185732) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 9003074050948594499626) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107127819) (lf 113260167282716) (lf 6107127819) (lf 6107127819)) (node (lf 96718788228421268288241712) (lf 1004384090159480844) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 1099008064269221996) (lf 16443547845) (lf 16443547845)) (node (lf 8658067577) (lf 8560136028093227171896) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329821) (lf 8855301942174068244526) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 1004396186532397094) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 7969759128750899150860) (lf 16980517101) (lf 16980517101)) (lf 3326259)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 117659958689846) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192721) (lf 1099000915765919782) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 8707691942095406694412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887580933094851559428) (lf 3506545) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719401) (lf 8265105220901695832128) (lf 3288719401) (lf 3288719401)) (node (lf 134704738771141) (lf 891817741928415288) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130791) (lf 891803990382477350) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 122606687084582) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2072733) (lf 972888576562495562) (lf 2072733) (lf 2072733)) (node (lf 14020102025499227553852) (lf 1098979471933243440) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10537361557) (lf 117659019165736) (lf 10537361557) (lf 10537361557)) (node (lf 47834057990151) (lf 909804096918732812) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 6789167505832317108232) (lf 1908841) (lf 1908841)) (node (lf 9482761497348356702400) (lf 7674728343549600366652) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 57728186064937) (lf 138551351017536) (lf 57728186064937) (lf 57728186064937)) (node (lf 1728595) (lf 1062954526829281322) (lf 1728595) (lf 1728595)) (node (lf 141303419347153) (lf 9003074034455920082956) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11745222795) (lf 3375485) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 936852082962071612) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 8560136018197622521894) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691175955) (lf 8855401004873196158992) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311931) (lf 122604673695752) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272273) (lf 1044957723055947856) (lf 15101272273) (lf 15101272273)) (node (lf 16980549821) (lf 945864778902454320) (lf 16980549821) (lf 16980549821))) (node (node (lf 188431) (lf 119858042454056) (lf 188431) (lf 188431)) (node (lf 1486237360290619402) (lf 1098983321835044876) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9150666052579048063144) (lf 7674674271766769500168) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457297) (lf 7969939303522319876164) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 123159530176596) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 122609103093808) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 1062930883168043028) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849072136) (lf 8855139796094808195088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407855638) (lf 136354475212896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967257) (lf 1004417079266902084) (lf 8120967257) (lf 8120967257)) (node (lf 141303956185305) (lf 8707691958588081111082) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10330428900450144256008) (lf 1277980) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1564735) (lf 972882532000006152) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1044957723592818776) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 1098993765584617520) (lf 2105567) (lf 2105567))) (node (node (lf 8191210140627507527822) (lf 117659421818926) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906463885) (lf 936830092729516052) (lf 15906463885) (lf 15906463885)) (node (lf 16846250155) (lf 6936642381429482881036) (lf 16846250155) (lf 16846250155)) (lf 3309863))) (node (node (node (lf 1812045835) (lf 3260771) (lf 1812045835) (lf 1812045835)) (node (lf 7315365901) (lf 136351656640566) (lf 7315365901) (lf 7315365901)) (node (lf 64327403610133) (lf 134148203995184) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028083) (lf 8560226080294565445652) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1543675923) (lf 100065222246416) (lf 1543675923) (lf 1543675923)) (node (lf 4362543145) (lf 8855446078252865290324) (lf 4362543145) (lf 4362543145)) (node (lf 14698569931) (lf 1004417079401119814) (lf 14698569931) (lf 14698569931)) (node (lf 8255266875) (lf 909824986230177840) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550643867) (lf 123155772080156) (lf 12550643867) (lf 12550643867)) (node (lf 106115557171361) (lf 1004396184787566604) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449944167) (lf 6272523563778688778248) (lf 7449944167) (lf 7449944167)) (node (lf 8658034801) (lf 7969876246530466807864) (lf 8658034801) (lf 8658034801))) (node (node (lf 15101075617) (lf 123156980039726) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644900102929432590) (lf 1004400584578973734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 846753699786522636) (lf 7584211023) (lf 7584211023)) (lf 3522871)))) (node (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 1035927981531660455) (lf 136351656640566) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1513271053890756624) (lf 860290894329774122) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 62129722499121) (lf 7453331359479384997900) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9731940485) (lf 3277173) (lf 9731940485) (lf 9731940485)) (node (lf 35737416622097) (lf 8855419045659984740416) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295802005) (lf 1004418177973239864) (lf 14295802005) (lf 14295802005)) (node (lf 16577880247) (lf 1044926379994775590) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046450943836164) (lf 9298023783451228373008) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 122610042732607) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 1044957722653294666) (lf 778331) (lf 778331)) (node (lf 16980599029) (lf 1044938474622779440) (lf 16980599029) (lf 16980599029))) (node (node (lf 103914386137229) (lf 7084369471799921393704) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468229559387742214) (lf 945860934504169484) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 13282160193960349040680) (lf 828737101985349640) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3252619) (lf 9002893916859104002108) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3293521) (lf 1105927) (lf 1105927)) (node (lf 11342766217) (lf 1785946) (lf 11342766217) (lf 11342766217)) (node (lf 50033618214931) (lf 122607492284464) (lf 50033618214931) (lf 50033618214931)) (node (lf 1085498367919587536) (lf 6789167512429386874900) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13892968591) (lf 3506557) (lf 13892968591) (lf 13892968591)) (node (lf 102816619585683) (lf 136353669906516) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571222) (lf 1044940129527726140) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554793) (lf 9002983976757023670310) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 9298239956233342550032) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 1004406080123928584) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 1099000918584492112) (lf 876647) (lf 876647)) (node (lf 1056887) (lf 1098987168514752560) (lf 1056887) (lf 1056887))) (node (node (lf 1319055) (lf 138549740404776) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 1004393986301149204) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621449384) (lf 7231970428395444469768) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3424537) (lf 8707908145663846449220) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751537159) (lf 3539291) (lf 2751537159) (lf 2751537159)) (node (lf 128654538793098) (lf 123159932829786) (lf 128654538793098) (lf 128654538793098)) (node (lf 1089988771796639890) (lf 122609505796144) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577880243) (lf 7969822183543728963604) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059465) (lf 92368640737296) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107859607) (lf 7896161339924160348238) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930391) (lf 1004421477313478724) (lf 136904298930391) (lf 136904298930391)) (node (lf 9445854497302812360920) (lf 8560136020396645777450) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330573028833030750216) (lf 131951865233436) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 516143) (lf 1044957718224109576) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1098997069152944216) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 1062977062656868400) (lf 2056383) (lf 2056383))) (node (node (lf 6509830173) (lf 6863008546213539004462) (lf 6509830173) (lf 6509830173)) (node (lf 1941713) (lf 1004421474092253204) (lf 1941713) (lf 1941713)) (node (lf 8389501035) (lf 747674507178983436) (lf 8389501035) (lf 8389501035)) (lf 3408175))) (node (node (node (lf 2885902347) (lf 3211625) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 113262583201856) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311307530437) (lf 1004410480989077554) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641205973) (lf 8707836061681529323540) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422773267) (lf 113259361976336) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184567) (lf 9150566962934502342742) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980336853) (lf 1044943978019749958) (lf 16980336853) (lf 16980336853)) (node (lf 16980598971) (lf 1044932977064558640) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 9298113862040845713436) (lf 12550627467) (lf 12550627467)) (node (lf 9445602264933595545760) (lf 1004400582834143244) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927719) (lf 7231754255613330292744) (lf 7449927719) (lf 7449927719)) (node (lf 8657969217) (lf 8707755016679445807160) (lf 8657969217) (lf 8657969217))) (node (node (lf 15302197380) (lf 8265105211006091182126) (lf 15302197380) (lf 15302197380)) (node (lf 131405532717255) (lf 882796792805621798) (lf 131405532717255) (lf 131405532717255)) (node (lf 110620845065368920025317422) (lf 936825693676109836) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506491))))) (node (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 9150593962542034059310) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092566125297806) (lf 1004418176765280294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 1098955282677366796) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 131954281152576) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916693) (lf 1044940128856637490) (lf 14295916693) (lf 14295916693)) (node (lf 1135041812513980628) (lf 765703199339659302) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013707411) (lf 131951059927056) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 9150666042126304673878) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980386005) (lf 1098987168514957382) (lf 16980386005) (lf 16980386005)) (node (lf 16846119099) (lf 891813885987192880) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 7084333443002902364200) (lf 33537050976269) (lf 33537050976269)) (node (lf 178126521409540) (lf 882810539720867852) (lf 178126521409540) (lf 178126521409540)) (node (lf 15638257863) (lf 8707529810309797806088) (lf 15638257863) (lf 15638257863)) (node (lf 17249050817) (lf 7969939296925250109496) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061863) (lf 138550948364346) (lf 31339370061863) (lf 31339370061863)) (node (lf 123709085573265) (lf 909832139498405930) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225898279995991730552880) (lf 9002857861673805905932) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301723147) (lf 3408249) (lf 5301723147) (lf 5301723147)) (node (lf 7583703081) (lf 116562057658446) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587207) (lf 1062954527768805432) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 7969822193439333613606) (lf 2039929) (lf 2039929))) (node (node (lf 116558702747794) (lf 123154966773776) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227824150620029098) (lf 1004379691844468744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 1099000918181838922) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 936856480001851440) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270363) (lf 8265006128515753967656) (lf 270363) (lf 270363)) (node (lf 126458200121478) (lf 1004421473555382284) (lf 126458200121478) (lf 126458200121478)) (node (lf 132506789404841) (lf 936823494652854280) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178761) (lf 8560262131081817030716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 4765048839) (lf 4765048839)) (node (lf 12416524425) (lf 116562057658446) (lf 12416524425) (lf 12416524425)) (node (lf 12470512453668838203410) (lf 107756703440944) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7852679251) (lf 846758097833033748) (lf 7852679251) (lf 7852679251))) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 133053122240658) (lf 136353804124246) (lf 133053122240658) (lf 133053122240658)) (node (lf 5973401685) (lf 891820484734795844) (lf 5973401685) (lf 5973401685)) (node (lf 136905775325369) (lf 936842186350526506) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825393673) (lf 8855193845887406506012) (lf 3825393673) (lf 3825393673)) (node (lf 139101174472861) (lf 1004411577682149384) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925349) (lf 1044957723190165586) (lf 1925349) (lf 1925349)) (node (lf 1007711) (lf 945870276460675120) (lf 1007711) (lf 1007711))) (node (node (lf 1564827) (lf 9298239969427482083368) (lf 1564827) (lf 1564827)) (node (lf 1712331) (lf 1004403881905946644) (lf 1712331) (lf 1712331)) (node (lf 8255266891) (lf 8707800026287440527368) (lf 8255266891) (lf 8255266891)) (node (lf 3490077) (lf 9003056061838852423768) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92918464454789) (lf 3473761) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315267627) (lf 105565330604086) (lf 7315267627) (lf 7315267627)) (node (lf 64327403610195) (lf 127556167467056) (lf 64327403610195) (lf 64327403610195)) (node (lf 2007157) (lf 7969840197942238478356) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 6715398548333900709904) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 8265105228598277226574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221012) (lf 1062972120760156228) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445854496202495295672) (lf 8707800044979138199594) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3959660571) (lf 8855301932278463594524) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 1099000913752653832) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 1099005865245966440) (lf 1908965) (lf 1908965)) (node (lf 1958079) (lf 7231970454783723536440) (lf 1958079) (lf 1958079))) (node (node (lf 6509830161) (lf 8855274920576303972398) (lf 6509830161) (lf 6509830161)) (node (lf 15906414733) (lf 1098959680724262932) (lf 15906414733) (lf 15906414733)) (node (lf 16980484331) (lf 6789167508031340363788) (lf 16980484331) (lf 16980484331)) (lf 3162419)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 10847144907794660253702) (lf 105565330604086) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62128917192783) (lf 1062972118746890278) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 7674674273965792755724) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 8855392024062220468288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564368581) (lf 882810542673657912) (lf 14564368581) (lf 14564368581)) (node (lf 8121147447) (lf 828753594659766310) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 8855256889685120040976) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 9298276029010826690656) (lf 1531963) (lf 1531963)) (node (lf 16980385949) (lf 945866978798223434) (lf 16980385949) (lf 16980385949)) (node (lf 68727329366077) (lf 972878680487821360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478020865789331144716) (lf 105564391079976) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125358554259588) (lf 891789698409218060) (lf 125358554259588) (lf 125358554259588)) (node (lf 16577781959) (lf 7969741112153366380552) (lf 16577781959) (lf 16577781959)) (node (lf 17248952545) (lf 9002983986652628320312) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 123158187999296) (lf 57728185999399) (lf 57728185999399)) (node (lf 16174948497) (lf 972882534281707562) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 8707800028486463782924) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956871) (lf 3539321) (lf 9731956871) (lf 9731956871)) (node (lf 35737416572945) (lf 131955220676686) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441748167) (lf 1099000916973879352) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 7305757421183091310630) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1237015) (lf 8855364976076177129488) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 860280996443275272) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450662432) (lf 1004421478118785104) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050813) (lf 1062957271447273520) (lf 17249050813) (lf 17249050813))) (node (node (lf 221207) (lf 113260972589096) (lf 221207) (lf 221207)) (node (lf 50033081278475) (lf 1062954524816015372) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835899561) (lf 1062924286098276360) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326217) (lf 9003074060844199149628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 138552290541646) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211795902611) (lf 108864469516336) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255332403) (lf 945837291111579668) (lf 8255332403) (lf 8255332403))) (node (node (lf 82208726765350394861289480) (lf 85771570872336) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 31339772796967) (lf 136354072559706) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769429) (lf 1004413780731969604) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238745) (lf 1098971775351783466) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5972860937) (lf 100066027552796) (lf 5972860937) (lf 5972860937)) (node (lf 1135012671898730652) (lf 936823495659749384) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 1099000918718709842) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 1098992666072973360) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 1425454) (lf 1826967) (lf 1826967)) (node (lf 13624713357) (lf 1004411578487455764) (lf 13624713357) (lf 13624713357)) (node (lf 15906726091) (lf 6272559594774731063308) (lf 15906726091) (lf 15906726091)) (lf 3490079))) (node (node (node (lf 92368641532038) (lf 3162467) (lf 92368641532038) (lf 92368641532038)) (node (lf 4094042125) (lf 119858981978166) (lf 4094042125) (lf 4094042125)) (node (lf 64327135158293) (lf 129749620613168) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389332) (lf 7748515297854340235284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 936836693155233928) (lf 8855220860888101011472) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524816023607) (lf 8855401042256591503444) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694859) (lf 909835982755938374) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 828760191729549360) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 116558702215196) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 860278797688422412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007269) (lf 1099008059235991647) (lf 2007269) (lf 2007269)) (node (lf 8658067569) (lf 8707709980683172020280) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813469) (lf 9150449847353957941294) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 105014500917286) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 8560054939110678544396) (lf 16980484325) (lf 16980484325)) (lf 3359031)))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 119858981978166) (lf 127005338443943) (lf 127005338443943)) (node (lf 1513271053890756686) (lf 105014769352746) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186217) (lf 9002839847275296391180) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321394720907) (lf 3539313) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362477615) (lf 8855401031261475225664) (lf 4362477615) (lf 4362477615)) (node (lf 119311307415701) (lf 1004411580903374904) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 936839987327270950) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 8265006115321614434320) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 14965792816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266031145116) (lf 1004421477716131914) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 14020088513050675347516) (lf 882808885621522480) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 103914386186381) (lf 119858042454056) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468229559387799623) (lf 1004413776973873164) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 66527500754985) (lf 6936741458422261956616) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162371) (lf 7969876248729490063420) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3211601) (lf 1220741) (lf 1220741)) (node (lf 57727649128457) (lf 1687630) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033618231379) (lf 1062972119015325738) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419314385) (lf 747678905225494548) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892706443) (lf 3391869) (lf 13892706443) (lf 13892706443)) (node (lf 1378133375436873746) (lf 119860995244116) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 135804116164807) (lf 945860937725395004) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643491687329514818043960) (lf 8707709970787567370278) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838921751) (lf 8855419019271705673744) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 1004400582565707784) (lf 4094124061) (lf 4094124061)) (node (lf 9445746397715736690848) (lf 1062963874087403600) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 16980484285) (lf 972886377069330480) (lf 16980484285) (lf 16980484285))) (node (node (lf 86441664369572614215221262) (lf 123156577386536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1486246156383641610) (lf 1098955282677751820) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1080992019110461608) (lf 7969822176946659196936) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490065) (lf 9002956971651933814852) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 13355901063) (lf 13355901063)) (node (lf 129205167055019) (lf 131955623329876) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092909203) (lf 114354578513968) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662547) (lf 1098959680723877908) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849055752) (lf 6420223621556246741008) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93696104730989123407757334) (lf 138553498501216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449987498068) (lf 945863680263340100) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956185273) (lf 7231970447087142141994) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330573015638220111880) (lf 113260167282716) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 532543) (lf 1004421473286946824) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 1062968272133914712) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 1044953867785797680) (lf 2105535) (lf 2105535))) (node (node (lf 270365) (lf 123156980039726) (lf 270365) (lf 270365)) (node (lf 1712325) (lf 1004417076045676564) (lf 1712325) (lf 1712325)) (node (lf 15772246187) (lf 7969660049559096819724) (lf 15772246187) (lf 15772246187)) (lf 3326247))) (node (node (node (lf 2885787659) (lf 3309923) (lf 2885787659) (lf 2885787659)) (node (lf 1351112876781551628) (lf 105565599039546) (lf 1351112876781551628) (lf 1351112876781551628)) (node (lf 64327135043605) (lf 134155384815664) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 8707800032884510294036) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1812111379) (lf 102264245534736) (lf 1812111379) (lf 1812111379)) (node (lf 8120705081) (lf 9150593983432754987092) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956382669815962) (lf 1004418178912763974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 936846584397054000) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 131951865233436) (lf 14698127515) (lf 14698127515)) (node (lf 141300197728441) (lf 105012756086796) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 630578717843881992) (lf 7986815079) (lf 7986815079)) (node (lf 8658034785) (lf 8707746009480191049784) (lf 8658034785) (lf 8658034785))) (node (node (lf 15369314437) (lf 131953073193006) (lf 15369314437) (lf 15369314437)) (node (lf 114912858300615) (lf 1004403883113906214) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 882782497342357516) (lf 7584210991) (lf 7584210991)) (lf 3359035)))) (node (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583082487942) (lf 138550679928886) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15101206735) (lf 1004406082405629994) (lf 15101206735) (lf 15101206735)) (node (lf 62129454063665) (lf 7674692288364302270476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537279629) (lf 3309941) (lf 10537279629) (lf 10537279629)) (node (lf 62126769446959) (lf 9150593972437638709312) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443416725) (lf 972882535221231672) (lf 16443416725) (lf 16443416725)) (node (lf 16577781975) (lf 1062940778772693030) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 113259361976336) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001394393267) (lf 118760074371160) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 1062960575552520266) (lf 778327) (lf 778327)) (node (lf 139105067245757) (lf 1062952873400696880) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537312397) (lf 100066832859176) (lf 10537312397) (lf 10537312397)) (node (lf 127008023109831) (lf 945832893937762316) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004648) (lf 846751500763267080) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3285391) (lf 8707755018878469062716) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3342673) (lf 1006706695) (lf 1006706695)) (node (lf 15637749927) (lf 1835104) (lf 15637749927) (lf 15637749927)) (node (lf 63228026183699) (lf 105015708942384) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153054011731837136) (lf 6936741465019331723284) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 133603213631667) (lf 138552693194836) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061472918) (lf 1062972120223285308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554777) (lf 801734195516145706) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429642887) (lf 6420223628153316507676) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 882810539452432392) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 972892981051457618) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 936859778536783920) (lf 1056879) (lf 1056879))) (node (node (lf 1564833) (lf 8855392010868080934952) (lf 1564833) (lf 1564833)) (node (lf 13893197963) (lf 1004396185324437524) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 7674692286165279014920) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 9003056050843736145988) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1140924421) (lf 3318163) (lf 1140924421) (lf 1140924421)) (node (lf 128655344099466) (lf 131956025983066) (lf 128655344099466) (lf 128655344099466)) (node (lf 1089990970819895442) (lf 115461539381296) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16846315731) (lf 8707691946493453205524) (lf 16846315731) (lf 16846315731))) (node (node (lf 88520417976457) (lf 8264898028930557345808) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 8043735292514105196622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930389) (lf 1044942878508122180) (lf 136904298930389) (lf 136904298930389)) (node (lf 9445854497302812360888) (lf 8707709972986590625834) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573028833030733832) (lf 138548935098396) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1581247) (lf 1062954524547579912) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 1098997064119607384) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 1099005860212703280) (lf 2023663) (lf 2023663))) (node (node (lf 270353) (lf 7084369475098456277038) (lf 270353) (lf 270353)) (node (lf 1712269) (lf 1044916484390510612) (lf 1712269) (lf 1712269)) (node (lf 8389533805) (lf 6789149493632830849036) (lf 8389533805) (lf 8389533805)) (lf 3506479))) (node (node (node (lf 5033517067) (lf 3228009) (lf 5033517067) (lf 5033517067)) (node (lf 61026049777679) (lf 116561118134336) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771155) (lf 1004411580500721714) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618513108) (lf 9002983966861419020308) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570256915) (lf 116557896908816) (lf 5570256915) (lf 5570256915)) (node (lf 136901614297257) (lf 9298140915524447191126) (lf 136901614297257) (lf 136901614297257)) (node (lf 14698586269) (lf 1044957722384859206) (lf 14698586269) (lf 14698586269)) (node (lf 16846315739) (lf 1062947375842476080) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 8043744272225569259548) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151776) (lf 860288693293219852) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798631) (lf 7969624018563054534664) (lf 7986798631) (lf 7986798631)) (node (lf 8657838145) (lf 7969903268128231079992) (lf 8657838145) (lf 8657838145))) (node (node (lf 15302197380) (lf 8855401021365870575662) (lf 15302197380) (lf 15302197380)) (node (lf 113813078204559) (lf 1004410480183771174) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 945832893065068556) (lf 16175194347) (lf 16175194347)) (lf 3522875))))))
set_option maxRecDepth 524288 in
private def p30248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80284ac73521271244341509190321ee640087b8a11f00ec0fe4fe58b263f92846c4cf0a5d101e29184270166101a845c35f0f2607d41be50898f2607d41bf50878bee0d7415080a30501421605880eca1070d1c840c78706fd41fe3b9836ea0fb146c3bd84150a6141ee0f8837ea0f315741c4504d8df21e043b447e78a52149c1d446d783e6413229bc7930a6d1b1636286d70ed103c645887e681d703c40de80eaa0ef39240a78f2aa0eb00dc0ff45378a4607d429b50738226118216ac35b05a91e763ce8810a0e3159c0fe4f8b86ae3e2a837c021071141b616c8fe4a0d7159c834c03303f94196227845515bd418e2938feb003205c40ea506191861f6a82bc1bf03a203a282ac51b0a620624829c8630f8722e43e1502389aa408a37cc6fb0df21542827c1f1209b02c4077504b86be1e3417e8380a0930d7c1c050438362034a80ac529017a405281ec51b03d23e2c2988f8f901221a643588689f1707a41b94f8786c21c147bfc5ff0ed13dee29283610e0e1da27b1c66302260b1a72ec0b103e2039a443c47701f2047243ec581008e0e723e9c08b0a9609843d4c17900311e7645987a88f37181431f47998f32159c7c547998fa636dc2b88f75207a39747bf85530ad63e341c488130f3a221c2e190430fa636dc2b88f75207a39747bf85530ad63e341c488110f3621f4407879910de16542b786e31f1e3e1c7538f6300b23dec2bc90650cd2290a7b1c5530fa636dc81e856b1f1a15c47ba838910221e6c43e8f630a8a3c3c11b861b0b3a15e48304f878af608c483286690b3d3d8e3e98db70ae23dd481e85530ad63e341c4880f0f3221042b78f8f094a3d8c7c390490e1e3dac82790551da541263e98db7207a39747bf85711eea154c2b58f8d0712204c3ce88870b86410a7c3c0f320c6044c7c3846b08893d8e3e98db70ae23dd481e8e5d1efe154c2b58f8d0712203c3cc886f0ade3e3c2a28c9f19423d8c828864920ca15e42bd8f7b1d4e01641118f0f04e6099c7088ed307be0a1c14484070749410e82185e08dcf1bf43b446e38dce1d44371503d8042414a72ece5d20a540ce42588c30f7539762b78f8f207a412c408879b106e203c3cc8841209213b427a90331f0e3974323844701e613ec28180370255412682487d31b6e151c1e183d1078e0f4c1f68f8d1f0238440638619083540f623b846b1cba3e1c084903ca097154c1c45049810e3844046904d1da5209640d880e8fa71f4c4128e11010a415c76948258ade3e3c41286491ec61f4c00b856b1f1a41241368ed2a093413c13a8f6aa07b1524231846b2091209682587d30ade3e3c2a985711eea40f44078799104a3dfc04680871da609b4708503d870a118c81e48258b861f4c03980130aa6209443783b707da419c7bd85790a85419e2a283a4a0cb170c2a150638c8e19247c381131ec51f4e2b58f8d0fa638441398f0ea0c30e9c7bd505f805a01aa3e9c7d320be3daa3e9cca1193e00b43e9801920c239742b88f750ad63e342b78f8f0aa640ec78788110c361e6c43e81f9044a08f42ce857b1d4d41860cd819d020a036405047d3801a00543e9905f1ed615c47ba8025004e384472e819d01423f7c0fc505f8ad63e341388f0e8fa7415c769804d1d4e15c47ba804f1ef615e401e800d0aa60e2440787990fa6151c12e827b041e417611281f8a0b7204c82cc8a3110d415e2b590551f19066e0cd80df014141561338f0ea0a715c47ba479f8f3e227433950518d460504171504f8a920c6c164504d84da412e2b58f8ca0933e1c823c4f508bd411641288b1101d410e30d8f0ea083004c007806aa07f0384035503da076397400b800f07120094708819f024940ee2af802708ee0e3281cc46f01f6047281bc6a3028212f281ac1dd036e14bc3e588c310c140ce27684f51f0e191c818c0fb088d40be35e86c90ed140b63df886b115940ae21090298c0618fa813c1bd03760a4c3af82e4a04b1814149502386b604c434782d70d721fbc46188a4825b159c0fd4127825a00440934071810a0282037c071001a01ba810c5230a6d0b7636186d50ed101562c4824305ba01541104643820a048a31ec63d0ea6190a80fcf6f04763ada80ec5510c2219543b4501b800a403a082c1050206075280cc23b03f1405e3f388b11131401680287d2a02b183c203429186ca0a42809c87b0b3d40460018ff4a01f192415c47d78a52101a3d2c7a50fad208642f8820911b230c446500d9162209240dc7991035402e00090098af6083a7fcc0051ff1401e40d9005916221ea801c81d104d3b8e2e285c31dc521163cf8844a00300047ffc57907353ff62cf8ffb8f3621f27fcc3110c920aea3f4c79f0fd120763cd881c9fef15c41004ff58b860eda146c36505193fce24b838e9fe322c43e94fef8af6167a7f6c8670f6b224c3da4feb827604fc00c4fe9827a04e400c437f86be0dfa7f3c0a3053a03527f2c05904413f8e1a181ed06fd3f863fb88c311690dc61ab83709fbf019403380188d13024c06746838d1215243414edf84e6099476f4fdd8c3e18747c84fdb820e3f6632c82c69faf1d5c3a7817506513f567ea861d0c323c727eacf1f0c3e3eaa7b2cfd51dfe187c7b24fd58c3a186477e4fd380a201540ea4fd1806204aa7e7c473070d3f3613a827104d637927e5c1e906dd) (ReplayFast.packedGroup 6 0x22fe38a87c98f9222fa3e2c18d0f8a034a8a3c12f03a9451615e82dea287013410f51418b12087a89fc56b03f513ce0b486ed09e544f604f80eca27706d40aa47c18236062a39fc1570c531f0442e46238c521cfc31151398efa0dc289bc7b7101144d60588290a2671dfc1b85131805a07fa897d053031944b6058911ca2571dfc1b88f8f0a6144a60b3818c912f202c44b51278f2e203a892c02d20e10dae17a82af06d5448e88f8532a24310dc278511f90d2225288ec6050521446e3078290a23317ec14147c58f6a1f1288bc845102944562978715222722744315111a0fa3fb406a438186be0e02887c8170f9d44367898ec104da37ca859c87510c142a62498126a11b1e8c430507f83da412282ac0490096075281ec7a10f9d40d62b085b4a04f06dc43c50238abe43ca7f3c88b0a853f3e05280d49f9700b40fc4f7f88d63922739cd771b5e09b46c94e6f9c063d741368eca9be3181414749a38226198c164499d811e03aa465d0a9043d232628d9034918f0d9485948c583ba4152461c99f1ce523061378df091731ddc84648b786ae40f2459c2f320451a260ec868891630a8c73748ab804242aa37dc6fb1efd228e4ce89a291270d5c83f4887837e409a0cdc029033521ae013888686e70d5c1b9428186ba0a0242fc1e51fcd14c628d853085af0d6c16b428386ba0a0a169c35b05a50a161ae828490b70d5c7e5436f86ae0dba1b6c35706d90dae1ab836a901b009c7e744f38a3a13ca3e6c80d0f99202e406880a8fff20343ff47f5901a1fd23f0c80d0fc11f0640687c0836f21ac0db47c790d61f1a419c86b10652006435885a8f6f21ac3db47bf90d61efa005c80100151f9640087e48f6320043d847af90021eba3f6c8010fd91e8642f87a0907b217c41e484790be211a448c893112120c64498830909322ac424484d9156213244ec8b9116d1fe645c87f88fb322e43ec4875918621d23d1c8c30f45215e46188569097230c425482f918620ba3fbc8c30fed1fbe46187ee9117222c44e48559116215241cc8a3107120a645188288bfb22cc2fe48519166214241bc8b3106d21be458886e8f2f22c43cb4841916221023a6c8cb0e992226462874c90f323243a64877918e1d3243ac8c10e9917f644485fc8a8721d42a1487390e6150a438c8710a8521be43785428fa321e42a147cf90ee150a0dbc7cf036d1f363e881b68f971f340db47a38f9606da005c7a300151e863d0800a8f2f1e5c005431586b20c5218bc359062d0c661ac831889e3147427844ab8a3e12aa256c51f09590fd629083f48a5f146c297452d8a3614b2738c1e91ce1437e1b090de80d308f403450c386be430a1c0c1f5070143161b090c4a0db164c836507d83ce41f27c5c77f1f1541ce3319072a0cf013c833502586ca4092885c5651fe5406601b9018851f0d94147440b8a52102a202c5290809100e2948402881314a420442e186c60b82172c36305c90b9e1b182e6865b0d84196432786c20c9a192c3610649130629384c0897f149c25f44bd8a4e12f216fc36305bd0b8e1b182e29fc70d847f144b98a4e12e225dc52709750dee1af837a86fb0d7c1be437986be0de227bc52509ed44262b79074a10707b484150378a4e40da828c36320a1441e2b18680a20b1814320510381de014410f510182b243fe43287bd91561ef287ec109025543ee013838aa1f30474848838a909f21ac42747f191561fc287bc6050c7543d610d821d001a4392879c671071643c640b889ea1df07b41bf50ed8bc617a42a850eb80b2164c1d44fb5817202d400c4e79a0a62a5a738c51b0efe14ba737c2a5054e24624cfc99f08ce11d42388e6e933f267c237846b1ce1267e73c84771f690bc617882f505da267a178ca6705e22692874c33b14d5439e1b280b1204943962a281fca1c715842dc50e18eee133c54b81dd10da062c3e4c80d0f9129ae0f48a6aa1bf1bf41935043a0860622299c51b0a654376017838ea1b716242dc50d98c0217fc2a84a9d90ca22a645588a8952f146c0ee852e933b0be417b82f313392a3e5478a97086e2a727dbc5890b6939ce7398fbb08d23eda869c66321a5435e5f48d4f08da33b286acf311cae11b47aa50d382261172535c51b0efe14bc7c7837086530d841944069805a013403449a394d60bd417689a294d726ac1788a6aa1a3042422f50cf8a4e148c27250cd809a0882865c5250a4e1162864c5910b1a1da2863c10908b9431637e83289eff1e0c7bf50c38f0e0df2860c8810f5b217c3d650bf8b0e0e9285ecf3d1e8a0fbc7a7488d8b1208723edc88d0fb50cae1b0832aa1770d8437e832aa173175c046825e85270d9414950b786be07b41bc4de98ade08026f2cde51be237a41338e249be33f341318df09bcb37946fa826b1c093b7e1378edea16b15642cf50b3851e42c630686090aa142be26684cb15a942b68568153029e374a856ce11029a375a1c0c793070142ae2ac838aa15308ec1718222a14f429c6ce80c71be5429e06580cd1af142967228d9d029e3c3a6cacd951c7a053c7694a1da14a283c17b8a1ca14b0bb4519c2f31465428e01b81229b9b1d643a786e49b2336446d7822b1b99428674982311e59427e1b086550cb20cb284ec025071b15741c6481790be205a847c571211d426e2b78680a13300cc0fc50978066)) (q (ReplayFast.packedGroup 6 0x222c33852a189ea1162922d24514514a7e3568a42a53b0314031529b86c20c4451052998a9e1a0294bc00d002a04a2182c36306be0c12674c36106c60d9416282c30a9a00541114c7986c20d8c6748bf318f14a569478c3ea52749f41b183650ae615e4111804d16894a462eb808d04c14a3e30d859ca51b213c43c528b8b8a21ba944c5c9076d21a611d90748fe721a43f95287818a031c62c4afb89aa2bea941c5572505328e11d8ca2a50b148405581b6a5071924935528190363ffa5c9c7670eae103432081d108122ea45c68b9316ee49fe1f7861f125d49f61b1836524f7164c02c8222a4f3152c0098222a4ef15e41cb5275895e49ce02783a6a4e301fc2e483b8a4df14d4271526d902e0e2a935c6ab08ea19c2934c36306ca0d7c17989dea4cf195c33f526586c20d8c08986630595498e29a84eaa21700e488552618c820f8431d525386c20d94929525f807630362b8838e97f300ec1c74bef86c20d948b04bbb885e03b25b7c19d0691257e4af8bbb181a2dbc5fc827117dd2dbe4af8b6f06c20d7c608c1a306912dbe5f78bbb181a09cc5b74beb94620a744ec4bbb86c20d7c5f5834b17d6289c5b78bbb06c206fc0e3835f17f206940c3925697e719641624beb944e2dbc5dd873717f2061c0df81c7034a0d7c4a98a2706c206fc0e38bf906760694198c33112a1289e2b5909692bf00dc4af918b1819257e5f5917718220d843ae875706be176c5f98bf90e721c3c51a895f06670ccc5134bf397d60d841af834897d745dc1b18361238e2fcc01b83650402151c2b5825b181a2fac0d085db18221d741b0875717f21ce43878311144d128601c84a0a4bb15941c7525b8ac61a127e8c19f1fa149663988682a4af254c4a8833512bd49563558a42a4a7021412c52518d4e0c1a927c579249b010c1ce524b8af242d2863c4af218d49263578a42a48f19440808444a48b273c14f8a40a487042409452418ada125486e523f94220bb451444a18ada1282918c70903020d32182d231060948f601c838ea47715b486e52398c9219c291bc73306950bae4c982eb145548d62b290dca4670d8c1af8302a4631d5c1b1876306be0c0c36f522f805a15bc0ff522d86c20d8c16282c32457152400881fea4530d8c1b2804d0435473e2fb91cea40f1334903522786b21bbc43a522594520cd451052238fde200a910d21f24422ab42098926a4431054207891ea43f24a4557841115a548764aa8a450672288222bc54d074a115c260517b8f1216c431d46618cc245ea90dc6ef0e2948660f984310f1e408290bc1bd0fad48560e184f6a42721142a152118ea21d7c31d47138ee21c4a907c0ad241b02bc00c5137a26e0dca18bc1670dde0c5a905c1f1240b0c0490252098682094c8b2520782661a3425552058f1a412245fc339117d1fd63fa886ca3db47b456c512f83ba05a4897852ea3eb0bcc8fa42d785e604c434782d6a407480c7c886af1f91480e35586b11f25480626684d315d942be8578ac2a3ff177c38c51fd8282130287fc1e321fd47ee0f1815ca3f3132c26a8ac6a3ef1a3435a51f5826247c2088c111021a07528f9c4d1157947c63bb81e309aa43fa8f7c5ad0c79465e12e8607232d47b62078ab0a3d7027c07551e9925647a456c51bd826e46f28f4c41515a9479e04291e2a3cb467c1c451e38ba209728f0c25d01120214076513383d244ca8efcad51256104455845bd8cb21a122ddc5bb0a8a16f28eed16923b73fb406951d9826e1a440db87f305a9423628d84cb0266423429951d7808208428dfc60f237d47562a49096a3a7175412f51d18dda1c528e7c2a10c4946be8d7818aa39b04e416f51cb851a09547f451c9a0aa01aa7dac2bd1f6920c64188866a227078c88951c7820e0b0a8e2c141097d444e26887138a5e444c38951c385aa1fd43a651c19f6a0a4a8dfc0bd052506d60da80d4a37b1a4416a51bba02a42e488d51b990c214c28dbc06b236b005409151b385f641248d8c7510ea646923e4c7c9031946be3e387fca35b1fe43ee48bf82ce1bbc45f818ca35715641c451a98f921c4a8d3cffb10e1468e109828f051a1d7c8d151a584260a4c8d1c1cb05c946862c98059074d446e05e911aa33f167c8cecffb102145f602d82030b2a093a7cbc36122f9399e7d48e6708ee3e5a8cdd1130a5d46660e280eea32f175c3eb44a189420e3a895c1e9225546560838128a32715bc0fd519183f207ec007854704b9463e2b39096a31b00b48c5c56b040146261b8818d230f1f1c40451858ace092483a50638f2241ea0b8c17102e63f7a04dc09b20c5458e0b39162a30705c40b98018a2c70ce48b1508183e242028bac5f70146218443390610f6a2244843917501a5460611f9108a2ff1a6c3b4517d8e020ca48bdc65d0ed145e60f685fb8f220dfa140c5fb050145de01b8de8a2eb09b43125173806e08028b8c753052545be404886990d214ca8b6c04f00d545ae19f877306e145a63b88530a2cf0944843516582ce458e3778318a2c3174412d515f8f2219028aec3710e2a2274402515b900213c2419c83310f1448e8918624a1ff14cc87f815ca2b30b9450e5157851a0a4c304825ea2ab3fb4299515388561e6a8a8cfe905c9453e38384f6a29b1054158912a85831c04160514b815e03ba160c17905820cb28a4c3c307d5) (ReplayFast.packedGroup 6 0x11dc84b821b16fe2dcc12382490b8a2c8c5d488ab0af6443a5a2cb45113d2d3659f8b4d16b22d7c5d7836106c647541624b5fa4ca086c5f78a27173a2dcc2358b5f16fe48b4112824704922c8c5d48b77008222ac2bd827d101e3fc41074b5f86c20d7c5af8b8d8e6e0d2a5afcbef16e6086c1b2835f17062ddc13e836913992ce659c855f0ab62d665c38a2719c52ce61b08363167215745f98b4d976a289c6b64b45902e40ea59fc36106c62fca59cc2b518f12cbe1b08363238d2ca6235867092bf1ab433846298c520572497c46d0715220e2bc80430b3a018c209839a8617010c18543e18af20f6630c859c879b15e41e643cf8af2010c1f7881b07350f3630f859c86170fbc1cd421b92be48a410d83cd06160f3c00e8b9316ed0f3e1e6830b17262cca1e6c21b079a0f3c010802716524ac44af901916710f3e1e6830b07b20f4c1e743d9a56207440df8cdf07b603bc4978c66879f0f34185895f24fa07440df83d9079e33141ed80ef165e313a1ecc1d1037e332c1ed80ef165e314a1e7c30b079a086c1e783df03a206fc0778b2f18b10f3e1f79011200640021e6d22912bd0c2e10d895f24520c2c1e783cd07b2008400e8b8687b32cfc0128b22879b257c91492b124fa1d9c3ab83d9079a415c32083e116b22d1459143e1a562257c93e801d17190f3e5d7801d16bd0c2e00192b112be49f418583db079e0f9c69b8d1f1ac634041f79001103e20a41db85c9197a30d2185c95f24524ac41858021004e2d7c594856b10d22ce2185c95f256249f43b381d10eae331466f8ce307aa0f842058ccb19a20fbc5cc86410c3e2aba10dd2b112be49f4185821b044a220c5a69229047600cc5cc8c25167e331466f9269191e22043d69236984b257c91492b10ece07443ab81bf07b60f9c31c8d3701de358c5af861f019a241a5cccc4907ce31b25a6c8830436089418592b112be49f45cc9229047600cc6338c4f18922ccc2b883db079e010c5a68c5918a621ec1f792809733220c185895f03a206fc9148b2f01de32f41ed826718412cbe4af9229165e24be9588cdf125e0f3c68c4b2f8ece1d5c95885db0c76186c483836506be2faa497c76712be49f40e883ab08161d5c95885db0c76337c67e8b5907b634c430e83ef019a24ba441c21b06164ac4597888318ce358c1398ba89107257c914823b044a2e643b38757256218ec0e881bf01ce257c93e836518da34045af8ca7175e15e402180c500c61ebc4418c25184f0a6c4754c2586c60d7c2d0891905de243a5ccc95f047648a45c98c49166630fc01d8571029a054c5e08ff318c52e4e4af826704e632f45b94b4d8af215542ce859f0c3630fc35886ad18c64abc6394b498af21672597c30b16924ac44af927d0ece07443ab81bf24522fbc60b80e7184230cc5978c2516e603141ec83cd081230a4320927f184d2d2610d830b25622d24633826517512d265c983cd07b2257c914822516922d325c9d2a918912d360e881bf01ce4ac44af927d169a2c8c5c6cb77173203345c94b4d8ece4ac43ab864112be49f45a2928700c61e9c40d8265189e316462983ef1ffd2d264af922903a206fc073927d169a0f345c683d916912e36591804317192d3659f804319892d263b392b10eae257c320922924fa2d1402183e319892d160e8876708122d145998b4d1692187c06583ef125d325632080ed0c3e032c4974c87a0060eda10dc21b12bd0c2e4af922907064ac44af8c8706162d645999293071220447fd8d670b3a186c30f8b5f169a2fbc1f090e5165d0c2e4af836306ca33a487a895f07064ac4643906f10223fec40c87af101e206c93e8c95189e010c7ff857900c616742098c59252a257c1c192b1190e41bc40c87af0086018c4088ffb0615325687a895f07064ac4643906f10223fec93e8ca319e232546124cf1997a257a64ac95f24fa0d8c1b2835f19e216742d18573043a08ec93c8c9499e3257c93e861b0c3e340467883e104ca2e32651d0f512be0e0c9588c8720de20447fd88190f5e0d941af80430af2018c2ce82a1056227a2185cca3061543d64af83832562321c83788190f5e49f467e8c67197a30cc02190f500c603140668ba91a620f841338d62a1eb257c6b3c36306ca33a611290f48617257c1c192b1190e41bc4088ffb24fa0d8c1af8d6704760c2c353924b18ce03145d44ca392be0e0c9588c8706c60d941f08ce9194643d2674d27d06c60d7c9258ce904761a9c18552b192be0d8c1b2823f11194abe24a838e946728cc53352ad8d9e16ca94ec02107161e74031529b847220447fd82f321694a562bc836306be20447fd90b524f31a9c50e5269a4fa33142bc8c49044a321c2ce861b2559469e32491a6a46f1d5c3b1804300c648dc6f486dea46f0d941af82a9053249a44f74d67992a30fc5bf80432539086e1b18365043600346b34b39967215bc1009229166632f4597803321cb09945914b39a4522ce43ab83630ec60d7c36f8a1c9acf0d8c1b290e5043933a66538c950af24a5265ec36106c60d9412d927904b1321e9578cdf0aba358c6438bef1865321e9578cdf0aba358c2af8d6706c20d7c6748c87253648dc65e52af8aaa1564956cce325572fbc6108c49144e4aa61328b86a45308f491452a78fe21f2a092c1a1024940b68168158a54b15a4398867ea547))) (q (q (ReplayFast.packedGroup 6 0x1a8aac43d072a1e5a6b5c411014a079c8aa80d49aab018404a4d478a4e14a42bd85791a6f2ffc8758cc89a6b08dc6324d1d808615e42ac85230a5234dc05f929c99ff149c2948c0921d633ea670c5270a5230548758d08994b15ac2f84c898a46149c2744be1a56e33725d6c5d10be12d761328bc296433fec2cc448b848e44c2054c48b015212446aa849f17c2053c5ae8ae98ade2b1256ec0111bd12b1601682009263148c2938ac3081e2b1242ec5230a4e1354900448b8152122c670856d247a02a42458ce10ada21746aa814f21ba2d7242ec48b19c202a42918527247613945ae86d3029a3292245c0a9091648b48bb8be08fff011c2c0839a8917148c29384e3156a2ae42658d54815302a43ff83e519c102a63ff8ce1091602a442e8d550ec21d5436e893107963472498d2c919fe24c46a384a715ba0fbc1eb8d3495bb149c294915d15d124c6293852909060f5c69a83ef15ca133456e485d8a46149c24784e2815321743ff80a890bb21745ae8bad0ffe338424581d3038234d407480c71262123c24e8d55029e2f82498c7650eaa148c498840f07c618e44994b098a4e14942418afb88b6432c00a854d0fcd21763ff8ce107ae2d745d681d3038214a469a80e9018e247a245cd6b0a46149c231848b17c211d493f48599052329a245c4631ad6148c293848b1a8e119c93f47ff9ad61ffc23192b48fff1ffc42e88591949217642e8d550eaa148c293876105d24a0242ec7ff1ad61d543b084c30dba21649248ca490b300845ae8025175a091c84c47ff9ad6157c1c5881511161ffc32386711ad61ffc42c85230a4e1a9c323855f0716203c42080fb088a133494348598a46149c5f088590d4e4b4c9348d5490b335ac3ff864720451ffe57d8d6b0abe0e2c40a888b101e03c440c8b210a4e14642928d4720e632243278be1021211842a491728c9f19243dc855f10d603e4339867103ae05a432782bb057213c419c813110b221743f887ff0f9a0b5c022916495f735ac2af838b1612351c6b585270a4a41cc6448649102a222c40c87b90abe148c96a870925ae11ec6aa8671099a2bea96bc5270a4a41cc644852323aa145c5f0818110d54b566b585270a4a41cc64492d18c9219ca584cd6b0abe0e2c40a888b101e21043238441088e03ec5f08b0925a219bc35384cd25a92c266b587550ec20ba436f8b0909964b566aa92d38926433a584c5230a4a2bc458484930d5e3552968c5230a4a297409981e309961dc4880852ea59f013c3f352b588ee11ac95a8be0a59b116c86580110a920e3a965c48923f94b2629385291fe91e7e3cf8814a47b48f45f052c78a9a0b1a245c48b23a94b1601d8200a587004c46552c18a4a14a495fc08d0bae0f0a95ec7350a2d4aee8f68ad4a573004c05052b78a46149c27152b5a3aa351a054c3d719c1029e05380a90f2d4ace2888515024d4ac62b79096a55f003c10052a98a4e1494839529586360d22949c2e7060d4a3e00683a2a50f13a46aa52818dbe13a2140c0ab050149fe2718d54a4fb447c29852798bda18ea428c851102149b62178640a45b11dc2368d6b23fa351a88fd11f0c4d457635385230a4e13548574ff3a2ba48b47f950f5809a01b27f9d15d21ea2e9c5d68bb908e21aac7f950118a4e14943228647174204242304ff38ab249b47f98881102e40441c5526d844a15ac83a515d975a43d48ae526b8c2617c28aecb6d004e15645d38473071620447fd915d23863fca8aecb6d004e15645d38473071620447fd88190f5e203c7f88ba70d622e0489f822522b949a626a9237899a296a916c56922e54756293852523a943d687a8baca453041c85151fd8cae432a8eac10908b530ce32480f90716203c40c881501e21ee461951c78ad644c287ad0f52387089489f5189859a0ae28aec56b03f6091c11d8b7b164e2dc42bd8041173316745cc8062a1eb40442ac838910223fec7f985230a4e439635384e8a0af2e448758b70a023009c5b690038ad645ca7fac04f07453fce2ac85270a52492c5c890eb1fde2dc26b6c7710e311c1e383817f0655359e3b986ed22b9193e32786ef057522e628d866d11722a7435a4d638f121b92373c7830dcd34de2ac84330c260e14698d19d0b39347e2ac8d198d6208bc2cf4d01846e4a3a67ec55724d533c6023820e8bf3083c10885f90d1e470a423c8470fd533a63c486dd0ebe18e2003c445000e0e7266fc6ab09ad33460c3903881ff03fc03ac0750f2d332e2758cbd0f121da2662c17709ed32f6275869709c5329e03c8ff4861715e41854ca385b20882647c6fd0e7131e62bd91d698c715e42cf4c5985b20b1a629c4a509cd313e35191fc975f0d841af81a1175d30d627a90d09867222c614c2bb10d60ce43394c2586de2dcc35a4c218da642525dac1db23112ebe39a834c975315a43434b9da4a630825ccc2a1041d2e4e369868496ff1b4c3414b73901622ba5b4d0b51102205c1c24b5f85762d663f687d0808b01ec022800a969b1e9440c4b39842249b43ea4b2386c20d8c59f82c50a922c8c84b8bb496470d841b182c3058a15242a78365002e098410d8b23212e2dcc5bb827d06c60d941af89c905da2732591c36106c60b142a48b2f1646425c5b44b2386c20d8c16182c50a92153c1b2801704c219149168b4d16722c8c84b8b869647) (ReplayFast.packedGroup 6 0x18643548ad887e7356c58e80a90eca1d5429185250a5218e4697861912ee2abc5698acd02d20fcc464439d826a1d943aa85230a4e14942948ac712e22aa45608ac30eee05a4462840d0c7224c2003c13501522db45df8bb30aaa0e745c89177177240443378493174e1aac003861b16f519be5df866f0de30684093466f97662e141388b7a873b0e745df8bb3087e2e84054876503a61d5429381c10a4a14a48758b71172e19bc5dc91090bf2091c1bf8b7b0c760a4c073861b151e1bc414e89ff13f610dc501466f8a52149c8758b71172e155421f8ba1006e40445be8a1511322f2433786a70d564b4c5d34bc98a461494384870f0a2e06845c24b978aaa118c24e849f17162ee48088a1516eb203c1c24a158af615545ba439d8152073c3aa876117020e741728b71142a1b7c94f8bb896eb21bc5ae85c316ea4b045cb4b7d88d630345c54a15887e2e842938525093e3f6c5be82cf142e285421b8a12964f206c43e40078af210fc5d0846309262e9c253859910f6206c420800710dd0e76294852721d62e445c08bbf176602a43b2875503821d848248b7b046a18ec30d839d047a442436f8bb90d5a27121cecb7b0c3615e42aa843f1742074c29381c10a4a2c9c07380431a0221ec40d839d094e2e9c2498a8f05521bc25dfcff307c62e2a5aec555251524de163832c826b04d4960893720062d745df4bbd8c32031c3784937826a4b0449b8bbd177d2c2624291fc926f2c2409a92c1160a2f24054813516122c1449b8bbd258245dc61c8555004a0e244088ffb006e4b0435583c71856186482e85a2977b09b45844937887e2ef460f89371a85307e3239177126e35825ded2c1177a2f261368c22977b4b045e48c31177a124c5e7c6a7219d2f2621f85550b8a24dc6a191771ac211ac84e880f10de15ec2bc8cfe977b15546188493177a45dc61c4bc3a33a42d25dec43f185a148c292846b213a2054445866f0e121c3c28b81a1183d2c4e7fd90b4961304d49608c3704ca31c2582c57122e524d6112908e906700dc82e468b8bda0d4a2e3c107024504d609a85c72006009400d868b106600941398c4c9067127400d8c0c8de3149c29286f08d17339c24e8c0c8b8f04d405485c7106624d43458c70926f124c95b468b806e10fc6a5855704de32fc0d0820103f215c41128ce708d60e2c4088ffb0d1642a46ad468b8a4e14a435590b5249615ec3454935a00604d2499c101057522d61f787fe906704d42e3900322ee35c22e3c1350b8e00dc1398de918ed171e419813504e609d462281a10b8d20ce0548555026a10fc231849d092609cc6268c6518c20e243558647006e205440881f911163fec112866f0bbe168a400c1810e12145a38ac57b008208c410746f1926624dc21b89348d1734148758c0e8bf306842918525093e4af22e3c127026913c62e8825e887f121c8ea43f183d21dfc1b98f8f1ce104d65e9813507e22f5c1f78bd7011e02a43b281d30eaa07042948c9517850fc61ee8be504e62f0a09acbd301522f3c09a83f1179a10fc1f18be4887f14a429390eb177a4b245958041046200745848bd900f248ec2aa85c3087221ec1ec83d717ad10e63cb843f10dd0fc65e98135179e01e4054923b0ab200941f88389102e171c5f285c309e21f3c384864521962f6421c868a8b8f00942ac838910321ec429185250bf2145c0c083dd012a171c5eb45f98ab200941c488111ff648ec294852721d62ef4378859f0d4e1cc45f486ab219e2f721f8c51107e113c640990590ab2170c27885e087e30094054855908c60e2c5e785290a4e43ac5de83f1179217e413a8be48bf320447fd923b07ba2f5c37885f90b391bc61158bc28bf3187c5e143f197a60094054855908c60e2c407900d102e04d403c923b0bf21f3c1db83f10d1702a491d80250ab20e2c40b87cf0c8a204c82c88111ff613c42f085990cd21a9c84d8be889e3186c5e143f18de20cbc4088ffb10321ec4012855900f248ec58985230a4e14645f283dd17ae0fc48e1859f0b3a1dd4345841310f221d404a8801116a05a427887150876103c58245f9804a02a42ac8463071604d45e785bf0b860eb45f283dd17ae204441b85270a52171c20d86130be215141d045c7818e171a09ad1650a262f3c9168bcd015204d42e3d2c9165504d601285590a52149c5e790eb177a01e491d8b130a3208c4020883307122fa4407881123fa3fc480687971ff62f6410883b9026a04042cf859d2536171c3ba85f8a2cb2f3c8b28bcd245b4b24595808f01521d940e98755038214941eb83e317ae03a45f28639018e186449b5165815245942948527179e01e491d8559004a0e244078811201a3fec1dc85bf0b862f949168be90ad21cc41d0854d0d021a9c9358598a45b02a45ee87550ec2149433386ab0dba2b3a8b2c5290a4e2f3c8758bbd00f248ec58985230a3214949648b2b003a45945e688330ab20e245f4880f0922403428b83b90e6248b28b2c3d722c920ce2ab80410462007403c8389101e20644088ff1201a1ebc7fd8211041e0ee41da80630b3e167434780ab0bee171c06386a910660fd291dc5270a5215ec2bc8bbd21d62f3a916c5c317c9459604781d3038214945eb922d179e4b248b28b2aa45b149429483ef15554806293852508fa4b328b2c0e9018e2492003c5410a7a)) (q (ReplayFast.packedGroup 6 0x2c844ff8ae5829e2d0a4ffc87705d527ee014903e92e347dc42588a489c315bc11d81fe876f1ddc89742eb8b2a001c2708c15076e11a402689fb17fe16545728559071620447fd88190f722bec4b88c09039e1d5429181c10ec2149408e8181219e1a9c36985170e6a492c5fb82e506fa08941758a1289c30edc23489fb17fe165457285590716205444584e1180e25c4604864716290ede58d8c0f08d201344fd8bff0b2a2b942ac838b101e138460389711812124460a864713fe300c40c87b9201a03c43b281d307d20f745b88c0519a201e41f78bfb076e16fc2e48bed165a0a4c12d4b2d95f60c3c18d82bb17e92c6e2708c0708d227ec5ff859515ca15641c5880f12e230242488c150c8e27fc60182d30b8621ba4ffc2d325820f445f68b5d181d27ee4b88c09091e25c495b8c0889c311a44b88c090b2a48045ff855915ca48045ff85270a4a41cc5fa852309c211fc60a864913f513869008bff0a4e148c27091fd21961a9c60a864521e525c62ca89ff17fe001c4b8814f165927fe2ca80070b2a2b942ac804d0a4e11a41c58815111627fc60384a7147527fe293852520e62c244ff4afb8a4e149407d80f9180e41cc5fa4af3848e01b2572c027000d27fe5fa9283182925c60178469009a130c3aa85270ec216544ff86dd12e22af45638483094e301a4ffc56d09360e3a4b8cc150d563022234c5970b2a11a44ff8463022e149c292897115e611dc86b8ae518292bce23185270a4a2ffc66c8ae58476116c91590ca940715240ff497188c6280c676847512e23372501c46308ee11cc4b88d6093ff11a423191fd180e27fc43b8c9d029a2d4a4ffc56f047607ea234c59708c611b42348be0932f15bc5c949718eaa148c29387610dbe13922cbc46324bd0136026855913fe154c962404d809a0e7601d8ff6809b25c45bd8b0912e22dec4ff839d08c6013450188ab102a222c2cb8ce092e3149c4ff839d08c6013450188ab10223fec2ca80070a46265c0a78cff12e213a24cbc4350a4e27fc1ce8463009a280c2ca8007003e045c2918ce10946265c4fdd0e521e5165e2ca80070a4e1494839847b0b2e4a0c67f439d8b2a001c4fd925f073a27fa4fdd25f0b2a001c0268a0313fe2bec0268a03115620447fd89fb05a6148c29384e50d4e42d411b8c5093f7149c294928f0b2a001c5728ce10ade2bcc0268a03071e27fc45588111ff62c6c4b886850a9a27ea4b8c04d14060b4c35386d3216a08e44b84b1b94062bee0a78cfe95e72bcc5bd846d17f227fa572caf316f61654003846f0a52149c875804d14062b9411b8bf095e7149c2928afa95cb148c2938ae50d4e1aac2708cfe95cb265c33385290a4e43ac3aa87610b2a2b9495b86dc95cb0b4c2cf852915ca1494579804d14060b4c43d888110de205c1d688ab18060f2c4ff4b15979e19c2547c6d3191127fe29385291a6d0136964804c932f149c29286470c922dec8398596809b3004026854508c308f4898404d8eaa1d842ca92cf180201342cb846112e221dc67086df253d15de2378670809b4b3c600804d039e1d8415a857705c608f41104577a59e15da43bc23d245d208e0a780068fcf005416345978a4e14a45be42d38af615e454782d31a8e15cc4fd8c010476423a169c5790af62c841698463073b11dc2368ce123fa2dea169ca8f0af215ec1ce8cff05a6338436985790af60e746448cfe8aef30041238489805a43d2169cb21004e15e42bd8a8f0aee15d429c853f0ae6149c29490f30d52165c411802707162054445867321e60ba424485270a3214a4875823b0fce21dc3f8893118fe0b4c16c898c9263009c1c5880f01e203e416b82b88fcf08ec29286ed132d12262938529163643ac58a439d8af215ec1ce8ce1098627fa230d2c9180209040268ca2873b24c454785790af614e429f85730a4e14945c88b7b20e60e748fe84890cae48ec6a38461004e03cc00a838b0fce203c0a78c01168e31fc0788bb297232e442b68a8f0af215ec2b9803b03fe08ec4fd8c00976746243374b91926214e429f8d471722127c91d80fb004e0e2c4078841088a132c2918a3e972f045c0034b91926228e25c2c81320b21782498c5790af6118c5c28ce123fa24c45bd84651a8d2e162ca8475000d24c623185790af616548fe8b7b08d204d41f28930951f1654547800696fb31fc8758bf4951f2a3c2bc857b19fe05444b84b7b8a4e14a460390eb19ed2c862ca8006951f1d5429185270ec216549408a158a46149c24884e29407149c2948b4721d62cb24ffc6670af215ec3aa87610b2a1b7492a8cfe93f7149c29483a092e3149c2948c9721d62fda498c5270a52415a411c3a1180119be12090cc89533fc43d3448d810a09721f9c7af10450e7624691d4800f001c0198de9073a2fa41ce83f30152155c91d800707a60f941f483df17a62f345f28bd70b8618644388b2110e61f3c82c88170bc219b41c243f38a4e1494323864917b241cc5e2439d800e0fa4003819f024e10fc00380a90eca1d5429187610a52124c24f86dd07be18e41ce8d4f1a8634ac35592ba873b001c1ce8761093e1d5424986dd01521d94293852907be18e41f983a10a8a45ca1f9ccf51a0a342467d86190d562b621cec761093e1d5424986dd000e067c0548765073a12a42538d611ab60f7c31c8d2f07e6) (ReplayFast.packedGroup 6 0x26b2751c5710ace3a8c112823b048e09c47cc8eb51b820104010827104e6388c2a983df1f4203343cec0630f3a41ba75cc1eb013e039a751c56704e609c484c8e2283ef15bc1d48ea303ee3ae2875c0ef07be039a808c0b1051907de3ad87530e72159c0fb826f04c640447198eeb05560ab4875837f21de07c403850eb946a0d044a9809f11f13ae61d48ea304de159c84c8e329d47159c7d543a98ade3ae41d485950ebe1d4c36f861b06f63a8c86bca3120cf0bdc5214ea38ae2419c112826704e209cc30d85470aa63d9c7048ed1010a097413d828920163a8a833c5950ebe1d4c36f861b06f6419c11a90cd93520bdc4e2506784ce09c4139861b0a8e154c7b38e091da202147fb825d1d4609ec115900a9d7315bc1d487530eb61ce41bd8eb92022407e1558a289ddb4a7c7764eb98b2a1d7c3a986df1f5e4a7c7b749ab938a0aac4d54eb3837207140734eaf804238d602087150952018a6ecc1eb0349220e01384770c92408a2eec13321fd0ea62ee8dd91c6a08942a385530ae215bc11d824703ee09cc138826720ce0ea42bd88831b7a3b5c680808510f6407c12e48838c3e151c2a98e252016365c13d848c8753187c2a385530a8a1d7c7568eb91b1a3a240668c150042021458a880f1032204412e881b0f5e1f947fd827b0c1e220c03182b30b463abc01e83670d4e1aac1d48019060e3acc25a82bd05cd38d630f8e34a0fb013c1d2500b8af6402a71ac2e90aa61d6c3a985710ade091c39c90111c6937662ee907d1bb1402e2ce887b11023fc440b900b071141f6138827320fa433411590991bc1433613985710aa642647e59066a0fb3fdc84c8de49bb3187c3ad87530ade1ce48088dd8a07f1924717c0f90575376630f903f1371177671785dd1bb209cc13882250aa615c411d824707be419e70c8de11c4a35ea80fc27b1fe21c526ecce2f0bba089417485530eb61d4c2b8856f0476091c39c8e3504de40441ef8e291bc637646c0501194ca0cf41a0895d21de28c271ac2251f36407c7128dc29c5734c41c443f987f22fb2712c57b20f937660208021182a203c40c8ff10f5e1c5415080628bbb42642b8856f218e1774138826f118238a471a8dd91fee40ec6f1880f04563fc486b87152012360402390671c551776863856f0ae217741158237202209cc6f28ff71bc117763ad87530e72154c86b8e250c3609cc4e3898b1bca389c70c8dd50bba0a2481d8de1101e20442bd8ffb0b3619a44374e259c4a3e6c7d78e6b1dbe40ec7fb880f1d6e3fc486650d78a8e151413d82990536184421188e0a19b1c548048dc3008e3e7c833c3f920cd3fde2a385451fed431e01b81f8a11b07ac073503f846e40467e58dc29db703e480742d985b21f9c6514e2f8a8e404481f82711db638bc84682890919423611285531d7615ec2b882471f66371c83ec02120af30545ccc041101e20644088ff10f5e3fec5cc503f8aa63e8c2b8823b048e3e547588dbf0af641bc8ce8d00a0234264717d01104e209bc71750119c3e09cc7d14ff78512087c009825c9fe7022c12e4ee78512096a76dcedb04e2098c7734edb9f46099c76d4e2d855a236a6e2c55923c9353e28f91d89a8f078c8464d37855a45d24afc55712bd24be013892e87b315541ec4d35804a0e22267c76d099d34062aa8d009a3f1dbc8ff4d1d8ee2444a5fbc58317ed2c0e2698b029643079c5904d098ab243ea373c3610dcd34162bd8d1e99a3008c6684cfb804a0e2a1f0c55507c133de1ae928499c313548f94c9783ce45321b5c1df06d522ce3bb88b2992b1e448244be1827a2f8263cc23118f10c5e19c831698ff12048634c4583b645aa605c1dd22d1216e3bf885a85d70bac6054c39837207140764c2b8696307e1a98175065930562ac906e981f15c484b4c0d88e60e2a604c55f0715049601b8124980f04140954c05805604a2601c6a3238922e62c185850ed1133e26788b885ab1a3c16a4c018ace093a418c08501020a421fac53110620fd25ffcacb124a10445554bfb80ae0e8a22bc0150276115a5fbc5cb0ac215425fac24d00dd2fc6289850308bd2fb62c583a497cb014c0ea4be184320b925e7cbcf17a72f4c06380cd1c012f4e6bf80cb1b552f3e7a48bc99b8a03147164bc583d602bc0ea4bbf848e01ba5d9c24b22490c1688490750ace0c125c9c66105912e4629480b303a92df60f0815895c713245714b7b92a6046c5154b0389a2131c5814b71944e18f25a3c6070aa12cb63ad87d696430a84051841523b641f245bc77f116d2c6e05284130bea0fd258ac08504bd2c463c086dc95f707740c64ae38eee47da436c86d10163e2a4ffcd27258230e2326c23b227d192e0268595142a192c32689ff174e04d423487650eaa14a42ca849b07960f8c1eb8d171ab618e45718d2e93ff193432592cb009a1d943aa85290b2a27fc5d0813509360f2c1f183d708d234446a586391a562b8e1f7861915c527fe2ca804d0c96129c293800708d2126c55a464d87ca192e2ca800713fe2c240268afb08d21564013838b10223fec40c87af101e210440d85230a4e19340a78b53094e03ec3258ac28c9b206c01384690ab228540268b570c9a34744418d2e8c9b285469a464b83c60b4c28c84d5029e132c2cc8b5316220e5c22285f5081e1dec325864d10ea46e257dca1519ba)))) (q (q (q (ReplayFast.packedGroup 6 0x69e0f9842d01d9063e0b487c923a1057e0c781a70321056e35d88ad0f7e057c0d4815a91c306bc0c543a98fe20b520fbc3a501720a320cbc1f7123a0ea44d088e1032d270627b851691c31d4c82481bb22ca0e042a3875f0ae215bc2b3823d0dbe0b944708a091eee30444e04b0789962c1a608d041182210ca4e0cf770a8e36e44e08e250c1e487a608c60f04b9282648782ad1d5523863a991651ced065e4d083a9123a07dc0cb88e0904316040238821041d23863a9875f0ae215bc2b3802d047a1b7c93580651822238450e924523b22822470c0dd01ca49147bb875f0ea61b7c3b3876523b20754751879911c22a241558ad89d4714d427584e90a224ae2608c75f0ea61b7c75181bb22b23042751c5470a8a42148b74c119eee1d7c3a986df0a8e06ec0f98c110c1e389612e808d07d530466dc8545074a2fac3cc88e115b12fae27584e908f61302504c5490ebe221c1728c1123fe0b824e0ce0f04e63e120cbc9a1075224740cb81f68a0f2a1c1768a72832f00a42a385450ae215bc2b3823d1cee019407080d901be141c30889c1032e020c1a489cd82f23f7a4e0c5450ece1d940ea89c102823fa41d38087080927062a3848d0a921d6c7518bea8a0f036406f8029237203843af87530dbe1d9c3b291d9202207544e08085143a3f7c7f58db902222b6428390210f32128c941450789d2139c28389c583460d4a4e0c5472576468a4d0c3a9123a1d4c92a89a891c33e0c90186ab04e6384a1d4c91d03ee1d4c4e68f91209245940dd83a90ace30043a9875f0ade1b7c4708f7713423aac1098fb49277282414c893a93430ab414d890f04262392487ca4305e623d2470c5470a8a1d9c3af82891f263b9a1d4c5671f221d4c8b28e2d04f641241c085530ebe15c42b786df1f663ddc7fb88871fba10341d489a111c224e449d890f1d5247d24d0c2a5216627044e289a104e647d46ef8e131c4a382a1d4c2ad075209cc30d8e129fbb1d7c3a991650dbe3ecc6dc907a9f673f747d988e105f224ea7eec2ad054e23627c8c9a90ace30043a9875f0ade1b7c7c892449f270c6c961825c9f23084c1448a1d1eef3ddc70a82651da93e0e70b82731f253dde13982671bcd273648e81f7139a42642b3875322ca3ddc7da82ad184d3dde3a9904903da4594019854723921d7c2b786df180206e41c0808f065e15243ad821323120cb41a8850122613aae52182f31435273648e89a90ace273248cc91905560ab414d88e8939b0f7c3af87530ade1b7c6008a4105560a6c6dc8a1d042627326dccfdd1f0a186c7c14d8b9d5236e41158d8a9d5308dc1148ea887533e446dd8f7707523abc75549ab93560a8c1538aa2923b4ad448e52bb98222c528b7d16f01d94ae67f58255069549fe274850509cd49ae942926aa3e7020c8f951c9962a0d0c0384e77a08200a48f990410ece1d94014819b239105ce0b9817d06a138b693f82ad05360a9c46b48b19cee22c41558e2ca56b091c7e5529385560a6c4f4498b93160aac14d82a7130d27b64f689b9052a27da4f6c29b054e26224d4d28f2525262e4f689a9052e262a94ac059043d4a4e4dc82a3150d4a3e15382ab13494a2e56c84d515a540162bd8715200a16721b7c77903c20dba943c0410f394a1615682ab12294a0e26a84d315e94a0634784cea3b307148ec828ca4ff49fc470829511dd49fe14c82a51315472e02b84b5074d3ed6494829913ed0c7618e82c8982330440e591ca98231d9c3b2875f03aa3ed41734beb865a304248ec91d148128c6518829713b124665f58919052e23ba935c92905522a1a4f6c2a3052a27b283dc9291f670a944dc4e77a0f622c44704e35803e38d273ac61b1f6539c673b8e74923b07dc48e83751ce23a0257bd23715ed44c65218a3f12aa28f426a83b69d030ab447d491d9d0207dc898829b055a0aac48a89e904761d7c48e4e8183ee44c4180901e9cef187c30e8e809ceb39dc30d8e74a2630a9c14d82ad05564264935837522622372935c1f90022003484c85670ade15242a287530ebe236c4c391310c1e06ec0f581f3074a0c341a986dd0a221404271845f098149568b2806ea47b1db491dc68f0262409a916c05503a948ae3bb81e309aa14ca911c00d257147fe09c82c8a3fb2d3468451f3832e0282410c7d5104221f28b5c1e922d50dbe16b922306dd479621684eaa3b30c840459156a38b07848e24ea38ece1d9416382c5063a042c0ea4e71a262151c2a28ea2923b39c448e51d5a20214ca8e2c4d522d539c62a3875f07be39c28dcc7670eca06743215189858a0b1c1a18d90a26344c48bac1cb01cd45be05986109ce302c480880ef162a0c6c0dd929290b739c47c7885aa2d71dfc8b7885aa2d34304031516583e241228a6c57b1b89435e021879ca16736ec0628e148def1bdc8594ea39d46184405983df01dd3a8e1ef904e9b23005c050491da02202c40738307037607ac94a82e691c7027c1a943a9846e36420fbc3a903ee3a8c133827104e61d4c1bd85470eb61d7c2b785670e721b7c7b68e231dba021412e828921ae09c41398e2306f6187415582ad0bbe238c7d0891d01c23002898c5470a8a1d9c75980e7172202c430851258da613aa889c68f0d711e76010879ca1f7443c81d50ef809e42fa83dc2a9054a26a2471c2ab055a177c15388e320f6) (ReplayFast.packedGroup 6 0x25ae17d904906f606ec4b2c35125e20b8a49fc8cd054a24fa4a3c94d1c5a07b417d904883131ddc0c447bf8ba6096a153c18b0536273a0d3c4cf13b5062626a81e325a6046c54b910104de218c0d787c30311062e0c5850b14e9062e4f08605032e29d4153818b135614140d3418b94ea14140cb860513c2062c53a82a70f7e0a8c89881a705ee271c4df88930a1a251a3dfc605150d069e0f980b10ea610b40d380990dae47dc810418b8316142c15589e10f7e2a120c5c2ab13c21efc0c5850d15090a9e4f0860524d5062e15589e10f7e062c2828a2e83170aac4f08a89032e1efc4f082a7055643fc0c580b10c0a4b8c4b2896b1522046c97092d91ce125960cb89e10c0a4b8c155819716f6049c3418e83117719b4515418b8c121d6c3af8a9f12ca269c5508a8d03ae42c41a084d3023619b468f88bb117a1ef442487c708f2062c21a81af02c205a40ac815715360bcc02d84f714d20f1c96550ff855a0aac47c89e193c2290a738c42d1ce1278630289e114813a8e50d895d14ca295c740c76d1d4527863df89e10a1a28fa4f0c7bf13c2142c51f49e193c21d4c740916505d229d43ba8a11148a2554751902d8a0a28e2751c1d709a6046c336902c94eb1efc51f49e18ea63a0496f82a71321261e08d89928f7f1efc3028ad90f7e0aac544875313c2459417487bf130e46cc3bd86050c1e47b430681970ebe29d409890b11d46016c83e90ff0986338426592c3158d3a8e4f0819723b127863df916e930f0a9c4dd47bf8f7e181452047bf832e4bdc3df928f05561814970898705d20bcc5338213049e019c10049878f7e3a8c15582a725ee02fc13d89e1130e299a4f0c19725ee1efc75190b1251e0aac304860d0c1e1d7c8ab92d500b647c40998a808f7f4bdc26a852b04f61d4c0f8916506fe0ba47f591b3228e413c02d82410f7e27828a3c75325ee07c41bf91650162065c206914723b3425c72e514785d21d9c3b2805b048247c48ec9146a5f300cc03852f78c0a41ee7408a409dbf3a0483d4ed59dbe09c41318ed49dbf3b441338f6e9c6b3b7c6f2498783c6261c43288a909aa1dec71a52d3a20206bc87052cb816203bc07581bb25a5438608d90e08d770bcc35d51ff83ce104429948e18a9a153c30841638d6a155c0b148938236078419f8893100e20243de87c711c11fbe96590d882c71a3c098835d0eda075c3f787a310ea0b5c16a816323fd40b6098868f20594bd60dd84bca5e741a40fe802d01d5216e26a885aa5e30afc86c413d85c60b8409e821e9fe70afc1938ff306511f2e1d487caa5df072c07752ed828211341739295189d4bae0e580eca5cb1d6c3af82bf25ca0b9a54ec42f01d51aee0f18987153a1aea967c435259d1aee26a87770d754ba622684bca5b307cc96c8031034d4b9e1d28c4ea5cb070c1964e8583d602cc04f842301d91fae03187ad0fd53a0e3098e850c363a0a971c5cb0be146be0eb852f10ca218c3de87c311c323840ac4317862e0ce40b391ae9d073a0c970c5830b654b7e17d9164968f182c5a352dd89c61b82965c4d925954b6e3b6866d0d694b663b38765180d4b5e0fa9204a3ef139c307875f2162115c7ef4137915204dc33391f6a5ab084c8ab814120fa0b9c8de8c4ea5a7084c1739011057e2c528abc0b10426425c10080e7001e06ec8ab82bf05cd4b3e3338664a59b084c17f824ea597113409fc4bd097204fc1d24e3582621efc3f98e3522254b1684b80eaa37b198c2a851b385f646cc443c213110d45f600682008d771fcc8fa917d222504de34881370eb61d7c42687f10d751ae60ae82370d71440626881e30236440454b4feb832e07ea39ecfeb097d1aee25591bd086a0ad433246b78d761cf435b52c3889a12e295ed2bd052e23aa95ec9e9243f0a6448a49eba43e0a644f552bb8bd64a4a475c8eb055227a2829d0530a5942ce25f90b309714ae6044825ca52710bc31e528389ee070c26051038236252a0cbd103032e17ac2b3863ca38b0bdc8e25255a4aa0a8c14a89e8a4ab262414b89a4a3ff1bac8a1c20716bd056e08d815aa20747fc21781969a3b450c88144cf83c6133c33687431a39487e48b88ed852e23b20afc11b02bd40b681686b4a4070c6c12d51ff91f6065c3028299139d261e26a88e98eee14ca46dc42b0c79235e4c388d705460a5447448d7930e235c14b88da930f0a941548299130d47ee0a082e691b32364152829511c9236646c82991309466e0eb876d09aa35b68cd8d6ca393257408d8a569c6b38d48ea48df83c6077c46f5053a0a62bea2eec77b0bb90fce021924f07e6018a8dcc7530ebe0c0436f518985360ab447847bf82621dd48fa91fb0c3e1efc456911293c31d9c3b289e114e2183c05891d914da0754207812f23e145be156892aa27b07ac89e5159886e12aa898c4d3157544a60f58b90a06740cc0ae50b38276117a842c13105a93fde0ee833722513f763bb87f29f671a3425647f383c61fca7c9c77b0a653e467f38672832f15ac0cb47f385ae13543f94f8580863e0e8b48b489eef29cc54382ef15b13b9e04e8fe89d531a3c17986b89d470aac20792930c1e29f273bc10f03a938960598083010e2e448e5840499e313ac22584e8982305fc0bc845e93430504172491d89261bc23e4c37b209207b41a844a98b0233c20d4c4a90e29)) (q (ReplayFast.packedGroup 6 0x10bc8f08a2b027e0a5c18a866d02e50c5626a84d31519055e0ab850502b2055c21881970ea60c5416b9164862b04fc14b8a35027e0a5c0c08191035f0d4c3418b7b024e22ec7364157827e0a5c042819102ae28bc09f8297032228d426a877703ae0a5c2978863113a0edc27d8a2c83230d0451a415782b210bc042813f052e28bc14b8a2b09aa1ddc0eb811b152e43844328863035e1ef43e181570322016c4ce42d7a56a4b1216ac1bb25d5069e17b81a682c7482416a87fd04e61f1c7fb415982c6062c95e815914850b561a09209050b3f8490d41a789a6224a0b1c1a70316058c47541a782c6069a103c0130749069e14b921e8313062447882a913dd062614c82971235058e52181618a1604da0acc13707020ba4153818b032e1d4c2f9813f053225ac7da860302b2242447e88f50eda1484347850511fe3a0496d88cf114a3f8c91388f682b31804301875f09a6133449087ef124504fe0c589ce826f065c3a985f3026e0d7414a80850e12420c0b78603034e459484082e9065e0d140b1895b149a266451181d70a4202ac96f825302ce286409f813119ee1e8c3fe87bb0632056439d811b02c104fe30086030ebe130c2699237027e2ae422690d882c702140d39081068a1d4c8b282e902de420c09b8295040e4b7c4aa85f30c06288412984d50eee078c28d870906ba06240b3828514221a3c0b182d509fa292a16ac13109aa1ddc0f1851b02c10a165098285148d081e4a081890a22264a0d3c137053224140b78603010a420c38481370532062c2f9851b03c61ddc26a81a7040e0d14467890f03120b52103d0830532233c3a9837b05d2069c26a877703c6146c3018709053217cc0c4820705ab23f447b88f504a6059c142c13102c1081e3a9837f0372180c2ff835d0eb60cac86288fd11ea09740468f63015604c427b815d1205069e30190830532065c3a985f30ebe069c4b5904906f606ec19782e305ca23f446788f7056a080c055825302ce0a148d68314834f17fc3ad83451fe643620b7c085026e0a9c0c58fb514c642041a2875322ca0ba4841829506ba17cc3bb84d512ba266c512818925be295c50d868f02c613f452f41638a361bdc54b41618d1e0d740558cf70fbe22b443c828522261ad437986f5040e155c7c84085947e021409b82a703161d4c0b0860302c6459483182e9065e05bc1a88a45099e144c51c4173832e1a0c2758ee904ca425c718416f83160a9c0b085ff0c0618040b1875322ca0ba40cb85f31fc605bc4bd830f09aa1ddc0f1851b06ba255c4a780ab0d1e04c42a886450a5e219443087f1115221d43d182d7210a444c35a86eb01fa081c2ab8b5e82df1d4c0f886010bfe4b7c35c416385321d4c2f981630f920ba446c82fb12121ddc0f1851b05320d7446788f711ea23f4377868f02624a04055887911fe06dc27f816f1205058e14c87531fc6233a0b0c7531f6a07c48b2837f05d20cbc4ae8a65099e144c52b4085830213543bb8137052a0d74153818b032e1d4c0d381f122ca0dfc174835103120b542ff860306b20c2486c8645010a29645278a1f015604c40ae84fb14c105760b488c8810b1ddc26a818106a20c3c0c4832f03c617cc297886510c61ef43f887c3113a058c1db808502c205cc0bc8afb1fbe023c759408589aa078c3ad80850dd20cb2042c7670eca097404280ad03aa039c097805b02b91ba615a908509f6285a1dbc777076e09cc8e8416383c61ddc26a852f10ca22a4430851b1426291c34791130156058a1acc60105d213543bb81e30eb61d7c17d899321b214bc15f886525da2134454899515c64b3c90342d583021d4c0f8837f06a20c3c197916505d213543bb81e30a360d742f98a6513364b7c29791af1436219443081190d1e04c43f888a910ea1ad416b82d50dd21bac3359142834f060414c82a70316065c3a98fb506b20ba4487837b11b20d440d390d886b3180c26a877703c6146c14c81970be6242446c88fd21b202ac297864510ca218445487f7241223dc0d388f50d1e058c88941a78ea61d7c17d82bf209206ec17141378316275c09b90830316252c09b82a70316069c1ac83a985e627221acc18b026e062428889d2834f065c3a987f313b2180430185ff0eee065c3a9875f1fd60bec5f0904906f606ec1a282e3237a23944e889cb082202941ac816725ce351c4ea41378316275c0c5813707521d4c0f8837f065e459417481a70fc627ca3f9d2df03f51f8e289894a8d73154421791e11a3a4b921d4c753026e07c41bf916506ce0a9c0c589d90d72060419782e9017e0a9c0c5819706a20c2411282b30fc603c44fa830f03ae1ddc26a89c921b204c429791af0c8a219408c82bb07511ae63a981f106fe459417492df13ae075c26a818913a61ddc3008181032e1d7c4c2852f0fe6436443287bd11524bb44ea868d02661ae209bc2a7031604dc17482f30ea60dec82481ed0376065c7da89c90ebe25923f9d2f106a104de153818b127e04dc7da89d713b6239426a87770a36180c3a985f312963f8c4e4868f13a2272c8ff922710c104de49f81971f6a27d446c822511ca13543bb860303ae17cc4e489d10a5e436420880a510ca04dc3f9882107e924fe3a989ab128e1d4c49f81ed209225ae17d88d8927f065c3a9875f12d624fa4d5cfb50302065c3a9875f11b2) (ReplayFast.packedGroup 6 0x34940278087003204240838d4d191a194422447aba22635a43d5823718e9444e01b9071176608943d58b64a203444c5b28025006e148428d8c75019610648808837049620448d58d68a2030094290851b2201444e01280370a42146c3d580c7044a440620c8837102241e453a8d6e8f5700dc01085210a3643fc3d580630082304c20c8837102230546b4823f20e11eae290851b0f5620e420c50ff819a31d215cc651057143f63c3837aa1c3007403147cb8af6203c94d8ff123ad03de20a8413149903d607b80f501f21f2a86bc6750cf22d1a842c3630d321da2524c2a914912c9e3028b2680b3016484250d58b5616942a84fd38d2e1b7a111cfd3044542be03088faa10b164c1d250838d3e12fa831c32323a5414e2a585470b713fde21585369fe719841624f93948a3e4c51c4fe180c225127e6d22d20493ece1478291017208827d1c013016a08848124f938cda290a7c8c65f0cb61da27c4c69b0ed2197c2604ec38c0a1e447618f7f07013e0e85f8587052a01648124f7f849204b27bcc58904413dce20e8ee79072204a761c42b0c81195632a86530ed13abe12190da831b07641a0809303193a8e2b7868699431bf41964a4983ca0dc619e8370948f02ac88c44378a4e14942948a49149610dc5234c9f9942327c0ea4e838ac216ca740c6950d261542157c78921da1a4c33a86de81ab079403082af226e0352212c4250c0639ee3c786409cef04cc2668fb29ce31e348b24e61881a1902299c77b03ce10542994e5b8d2e12fa72cc54b0a9e117c00a83a4951b163c3b44a19917216ca4f8c247211d1bce2fa85f713e1183e8d082930c1e1bca3edca4111f6104c51b462583ca0dc2141c5f70c4a1f6c1414a17951a286450b4e4f94520cf45224e318a9a0a52707c5450a9617c26f6c3a1074e014c3eb418f83b20d04049818e9b6b17342f84d478eb61d3c31d4d1f8eb61d3c670863a99ef16ac2d286f899c3169c2d686f8981b192c0544bc98f164082593c5b1161b1e243204b078086186c2aa82371f052c0e64a81bd20492c063bd81dd24f92bee2c192ac95ef2b5c542833f12e92b8e00f8c0c9543156469a4a07833e281a468c1df11a12a6e34d92e895330bcc84244578d36115a4d0c6a313412a5e2c99294938f271c7c949e18c56278254ac9950d5e1ac47af4a8d942e11c42398e5694ef230c4cf847308ca39ea500cb27101d2666500899921a929d62b581fc94d31bac172458d8162039a10ec58d043929964d282f7137529866ce8f1104623a3a52fc5830ace16da4cdc9a50676251244bd139112e266a52cc07f2511293e07c9126946b09f45124a319cb239842358e5a945b3d8423b8e54944b08c47574a1f943e11dc2368f88943f3de42378f7294333d6c23b8e50942f3cc479584751c91281e018848721f9280686a846f08ee3ca24fec6470ce527ce6d58f5704623a6a4f7c1dd20a527862c185610b6d276e35c813701de2e4414a49b3937626dc26489b293ab0a240c547c99b563d6474d87c91e55274601384772045273602180411d292446331891086630cc44b0833714ed272e761826d1e3d09a61348fcd1d99271e3bd911e86630cec19846b78ef21adc1b949bf8222116a4d5c4bf0dd1267670186ad1c0d266e3be862493333dfc72749959e1e3d5c3568f5a931f1dec891489183d21dfc2998f8f226518864488620930b0eec202496b8efa18844b2c8972271255e04c8ee692a706ec0e580e8929f124c275473d89861cf24a3c41114f91ade5b986b6927f383c0628db49267011c108452f8eda13542974285850a458a39ec73d0dd123460f081d711a1246e0f485328e23227438849118226117a484ca4305ee23e247bc02900d523c647882f705e6242a478c91b05da2442475c1ef204110c6315843082c333840b084d3157123265e98bc89177192449948a58926069243ac75b0ebe4a0a3fbc42f07d50c763b387650ebe0b9c0ea831d0ece1d940858e768fe705f44e647ef848e08f417244ff85c609041734315821e3f7a16bc2d709fe2c1c18a44ff89fe0b5e26a84cd05ad13fe18a84cb09fd1f8e7d1861b1f411f7e05984048f93157494347c78aba435a3ddc1f320411e8e60186e88def158c97046f5802e0b22379c58b07411bae0dd9174876f15141db46e9a3f242ba35cc1bb25dd18465818ce115ed06be32c81ae89ff280414f8a9885af0b5c4fe44fd95760a7c4f944cf820e483a218c56125c10ede2a3861086b315743ce41598ece1d6c3b2875302b10c565868a9f053e281a16bcb01053e2a52160c65921350a9e041808103a90a5602983a48317174c12e416f811607520acd0c90445055e23688aa827f45f4111413783724662042c157054e062c518808502ae05bc52140858a16055c09f8295054e266c0ab818b248a04dc0428a42826f1434521875302b2459417492df026e14140ab82a71d4506be8de84a282e70b0486c415782ae290a0b0cce115a9055e0ab813f052e0a544c78159085e05640cb8201212e019c075415782c205cc09f829702ae06bc2898952835f05cc282813682e705640cb875302e6459409b843105ad05ce09f82971516055c09f829702e614344a9417382ae17fc09f829702b2062c18a817304c609bc4a981eb085e027c8f084eb1bd905ce0ac813f052e06bc0f585ff0316))) (q (q (ReplayFast.packedGroup 6 0xd400283e907a2155c290851b10a62f9c5c48ccd16b620ac4138855103a20dc637880d1072106423a8cc7168202fc5e5802b22d9214e66d8ba5107f2bcc68a403587c600d241cc5210a362c9201ac3e5176200d4429438f895e2ad201ac3e5176200d441c8d5904860014290851b1056209c42288370882352423e883e806b090c2318bfd176200d41c74bfd8486118c86e8b610a42146c0638419106a4034429cb5b0796348241cc2430a42146c1f1883908c60f941e58bb11a422d6c4138837107f106406390dd16c120e61f180050a42146c6378853107220fc20b4b658b9e1542592c0c7083114ee1d5853a9633148428d8811106e105c30f8b7895e700945ad9045071105ee238847708d605ea577cb9f17562e3c592854d19d511265ca8d0f140e2f420bdc54f0b9e343c6778d1518fe2f42079c04f163249d4257854d1fea116422e817b0022043403584e303e62e42036c04f0aae1034625861f15e63244356823515de01b42cd887b01e221042248cd724ea12bc2a6859321a611745fe8c7b01e62d92224c51d0a3e191c2378449179603cc602406d805a013c2bd8bfd047a01b2577c04f15e632442ca8aef19ae191c22088411132257a577c51f0a3649d4257858b15da39ec5774af3805a2bca675d2751749337e290851b0766105c41b8826991b1e2431c4c6f8a3e146c66f483f8c3e31ba2b8c51d0a36140c2868aca848715c42b5883f0a42146c6728c8d19d620d4121841699d740341d98cad87a63332646c83f17123394634c273189530d64068cc697eb148428d9122976f147428f8ac0907f20fc00285490aa6148428d8bb7004a2f9c2b28389101e204440d900d106e20345ad84170c3215ac6a48d031a42356427a84af08f611625dbc0050aa62edc2358441108a20541c24bb7800a20fc5fa83e9176d304e40f881b1052203c1da800307112ede002883f17ea15242a985210a3e146c609880d17ce2edc23b903b102220dc20b86191a92356468184af08f6116427c8aec97cf147c28d84710d560e1442884d6976f15242a985210a362edc1c28811106e2f9a609c5530a42147428d881f103620e4414880f082e0e2430c8003076a14ea5dbc5490a42146c5db8be7882e18646a48be31ab231fc6814bb78a92154c290851d106a20dc80688110712000c1da8be7176e0f4c6878c7f19dd2fd62a485530a42146c2b58bb10c32105c41a883710362044406903b070a11c42358baa96b7148428e9138907f001441f856716b52f9e1e98bd097572e7c5b58b8f18fe2e925adcb5b0aa600842b28d450a922eac5f38bdf08ee2fd423d814f1aa52eae290851d09ea346c837880f201a0ecc1da8d6500f20fa45d5483f800a154c41f8567005a304c231847708d62f7c9218d449827148428d8385102220dc20b861d18d12fd628e8ab697cf121c8684bb788c611c46a08c351a292d96167900e8acb11ac2b2483f8ace15ac6b245658716445c220453b97620f4c69044418a3a147c32384408733021c00c42438c3a312a017c51d0a3e11ac323838d222e1102002c243195a00146b4883f046a31d2002c39919d614ec5b2802f048632b40028be70aca44640a88d5e907f0e64675853b16ca00bc1218cad0a42146c1f18d6f0c32155420b883d1102168c35885712232357a29dc243195a00140a68be68103020404387d684870e6467582430a76423a1d9c5210a3a170c1d94243848644c46b4453b844a14ec11d8c128a77090c6b4883d110220fc3d7800517ce14ec5b2801f073233ac020857b00c60f64063911e848700145f3853b16ca007c290851b176e08941218c7518260334020841900c61ebc41f4bb78a762d94290851b176e207c41c90ff08312ede1cc8ceb0aca14ec5b2800517ce147c5db8eaf0b72304c2c3887d1a0d2ede36d814f1abd14ee1cc8ceb005e14ec41a881b191a2edc6b4824d00d92ede29d88351036323441e8881073233ac01783e31ade18642aa8bb70b3a08940364bb78af6304c120908e901b148428f92768a77148428d8419017e44c45fa8d68873300145f380270a42146c29d8d5f0732154c1c48811106e105c4068d690ac240046b7480d8a3614840028be7004e14ec6af83990aa60e244088837224d14ee0028be70a42146c4068811106e10640a8814f017e32b45df8b64873300145f391371a9a148428e851f0a3614ec40788111036403441b84170c262edc6b786191ad20e6468384af158613e456043998a42147c1cb839910fa15cc0218c130b6e09145b24bb78a4214741e883e91a4a2edc89cc079076914ee0028be7226e353401385210a3a147c28d9079071235bc29d85390ab235a41e883e91a4a2edc1d98827103a20dc1cb84191a0e031c2c384af24e62d9289bc02708da0e1c88b8442a233123c1c744438a3a147c07d8442800b001467591191ad244ce2b28039093a0e3a891c619082d44660028ceb2232349489188352263148428d9127882e187c63a51238a42147480683b3076a170c03c911f9ade0f9c5db5119800a0f2c67551139036493a880c5210a362ab2800c61d18e93b9e021839890ff20e443f4c8d8a42147c01e804f0732341a3d5cee708310016290851d0a3e146c01b9101176e444c6b485590f562d9463a861f082e20d441b881b201a210440883890006001480083b51a0e) (ReplayFast.packedGroup 6 0x2e1a25dc36106be2e3225cc1051809114e1c290f112bd10660e98523038214a40769220881301dc3cb44018ace45ca1ffc0c5160d0f9e1f3863e87fb11ac67d90f113f90f063b88d6c876b03ec23783998c8e111a19ac7910c750c5e0dd9048848719f433b8550835b436432040058b0e0e82001c0030a42147455584f9000901b60148398800b4404001c06d000a06b412180030e5213ec34341ad800a147418b81ad076a1e4c17b8a82836707c41bc41ad8a3a146c565851d0a3e2b04002878f0a3a2b3400287930f0a0c5c35382430006199c3a4851d0e820cd426184d90d6a19fc45785690ac6202c54181ad0e8206cc1b9861f1ac90cd60028793062e090c001851d15060cd42b6856903660f042828ab68367000c3338749035a1d0430c861d03650cd60028785062e1a9c12180030a0a19fa18bc3b5000a1e2c28e8ace848700141fe87850f16000c1ff86670cb20c5c3c984c30486136434142438e9214740d687410a3e2bfc5498afd066a090c61243ff862e0ffc5db43358a3a147c197833f066a25fc7eb8a7a87ff00141fe87850f1e1e2c18b80030cae15242a690370b66141400186670e921d1c28e8741156e2b3c5668ad114de0bcc26986b51aa6229c30c871087fb0ed418bc0030cae00143a9874f081a0eec20183ff0fad00161fe8317000a146c27d8ab887fb0ed418bc505000a147427c8ab68487147428f82f71525001612180050e05090e27c8bb7000b001418b41b386e62dcc359400587fa001428081d10a32000c32a8463036615bc33f41b387fa14040018747036606b43a0851b0d2e3dec27c86670a06090a1fec0050396146c3af8401097e0ff426e8a3e87fb1d7c00281cb0802130425f84f919e1001618b840d09760c5c3ad80050812106425783fd02fe331400186670e8e06cc0d687410a361404121cad712ea090c53c4419881a2612204c4f9062d090e19c91a90f81069e2b1867e82f7182c1cf8408800b000c28e851b081a00140bd875f034e195c25e81bb20422b2a0d3c0030ade2d1a0bdc0050006147428c851b081a1f5c2048243073e114c20c85db02f6158c31c8acb11d6142c206853708c614745418973159a2b4408d8619034e2f7c56790d10891114e2b6817a88330f441e0c46319ca3564239846517c643446a442a18ad22d92002c40d000a12ea121c6550cae194c0e684bc800b01b4001840d000a195c5a3406d8ade000a002c75f097212f41fe84f680070c5c27c85210a362ab418b806d0006090c002874b0a3206b43a0851b081a14ec381844b08a62ae45a38565096e0e7c20c8551078240543eb89f503a202cc3b489270cca2b4c15085710a022b5c3368ad50f1a2a1457b896b0c4a176c40185d920c2459a332c5190a361bec3c48ad70cda2b522b2cb47080610241e081cb2106154229dc51f0a3614ec52d44f78386072c59684f68a770c5c036840d097214ec3af875b07fa485425e453b881a0c5c29d81cb097514ee206806d09720c5c25e875907fe12ee1dd87d687ff07141ff84f6897312ec25c81cb0ebe1022224cbc90d2e4bd218bc51d147905ee1de855080db05ec28e851b159605ec036851b0a022b5a036c17b0a3e146c52d806d081a090c37f853b081a01b437f881d089212cc0bf856502f6090c0d6851b0eb633144ba8a79168e199415a811b062d2076206824300da05ec37f8703095e114c387cb4708051c0e28f851b14b51bfe290851b02f629320bfc17f229d15960bd851d0a36297427d817b0a362ae20bdc4f9176e001426c84dd0a16147427c817a8a77100c3eb84af073e071422dc41909ed112643a840288331bfc3818550882f02cc204406d8a3a147c0368ac10a42147c28d84f907762b9a1c7c55f0ac901b603680050a3a105c26c838e882f01b41dac51d0a362b2a1c7c4dd0a1605ee55b8ad10cda2b3a036c5210a3613e41dd8a4c806b161434d8550800701b40028003006a05ec5c48cad0c32337a0bdc06d000a000c01a8c6880db01b4121848f17f101b60028003006a18642ab85210a3601b43558417107620dc41e8855110a22042cc85a30a7a08942f0870f211e31bc23a846317961bc4658406d800a000c01a8cdb0c32337c1e58d14806b18642ab8bf519be2f9c41a883710362044406903b070a41e4837846b004a2bbc1e98448800700142ab8035000633945f38d5902f611dc2358be31a920e3c2578d03101a206c036880f1a420e24012853a871f0424231851f0a36116c27c8ac282f7155c6728be71ab2147c28d8385101e206c420880d0882340c6a484af176e13e423d8aec80070fa400140f380660282036c5210a3a304a001c419006a00142ab85210a3a0f44079806d02f6214c406881f103620a44078389000600941da8b9482f700142ab846b071e11dc26185210a360e44257817b0c26105c41b8811071241bc0128aee82f700142ab846b071e11dc231824302f62bcc5b58bab0212153c22d85010be105ee002847708c6090c0bd8bd10be20424280845a871f2e7c5798d0e80db118c5c48ccd16b6209c40e883710722d04406806d198d03ce01a83d1083200141c78b89199a2d6c4158827108a207441b84411072335c5a0847b01e630d21c7c3d1083200142ab8385101e206c420880d0882214c58c851f15e6343c23d838e90a72e3c5798cee8833)) (q (ReplayFast.packedGroup 6 0x1f5a5f7c003196929664148a5896df476c298473b9dee0c44763471999420d22158c1e50561035617a80d4862f0b8416f8751062d13fe19281b916de0c9a18ac0b306c6050435184ff17220c5404180ec8e2f1c6439d8716970b0af41964b7d895e4682067c1df2276033a365c4cb16f91afe35f86cb0ed114f629e8b84971b18b431a865494ef295420a88fe933f1d7c3a986dc9187267c4618a7717192f9e51f88b714511c16380870521a92f8e3018b0c97bf07740ed81d9122d2f6e0a086a317d6300a5ddc14d02a236aa452c1eb114921b63bf886c976f102c219491b8f1216c436f466b8d320b92334c66b0cd243ea21ec8670f6a034a1c9c393087a40f2436c86d12352ec60f191d4975f15646848579221d2eae3c391648a67079c2994b7d82662df25d2c2f9148529263b88a491f1e47fa3bec203148d0ac62fa82b08c4f1df414f862696530aa40498bb4914342441c347ed8abe192415c87ed11422ca25d1c69905c12e7e3718a42964b157c2ad8fb886672c941994b9d8f1a0dea5cad113101d2e3e2ae906e926716044994b8d9cfe11b47e24b898dbe2e1e3ac873894ef130c53b4b7589c632f42604b7383da48121a3c1ed068e430a5b7c74f06fd2d962fa898e96ab180c20143fd8abe0ff25a0c2fd06f52cb617e869905c606ec82544f78a8a15342d284f68feb078c29787f515312c9619f925686670ccc92b4b1fa37e2fb41494b1989aa28fa583c56915810ce619c828495ff18fc320858721c52bf62c786a324e52bde059842901d92bbe3c086df0dca19ec2714aed8b1e1a5c93942618baa0c8c1304ae78b9617343b44acf959e262a41ec83d06fd2b3e45880850afd2b362b486570d0d2b0685885510ba20a42551d18303d6075407680971fd12a6e3c086e49527172c2e8913494f7151c94c4a79a0c60ddc3b44a6f89b2044c81b4a318ebe1d4c3724a1f8cea19e42a849e5837a0a4230ec61d0c3e39d230ecfb10c3a3ef24f1c1f301d927761de87d6930b399c4c28e6308e239b24c2c47308ea3e723f1cfd50fc525fe22784a292d71e1c647495184ba0964475c5d5065123a61c2857b1a612306123922e914f1a5c25e48858f1206b243cc293204a21d60cb92e290171744405485383960a4a41ec1bd052520ee0138388907315648054835804a20b62ac857b1c55209e3c18640903b1d443af8640901713c412d808905251fa64d190508e27133409990331ced1bbe7a78f4908e23c9a2bfc0b1052515f60f388e88a8717b43c190f684d30cbc6f288c104d1136635191fa89772f0c60a44079ec2381c1368ece87ff15ec68c4183890a060a1aac01d07fd0d362d58e80862715342a485b28417088444680510521060e32b904682ab0294290880710121ef43db81b702aa060c067410182624a9c54c40458936497a005c00b073a134a005c10117b60114047800b1aae0e0c0df81c7097632ec0d2820b030e320c59f92651aba128c4cf89588417002c6ab84bb19762fbc617831102022f6c022808f06c206fc0e38cbb034a1362080c00b2006355a022c00b1aae289c5d1400b86c20d8c0228d5d00162fcc641400b801601149588d5c80172e8c005826d185d002e0058cbb24a609d45d1400b808a35741b283612522344c0808bdb0b86157400584071a7e195c24282098e6a3a8a005c10117b603e49298ba3065e01146ae821b0b0233e439a83130016082c104834c80170d941b092911a2601e401285c30aba002c40c882d071624bc1dc8ca708c634fc27683ed1cb2096a1a6c36106c60d941af89dd13ca277c28686ef13c607a4389431386c20d7c1a64101808a2ebc6ae4045808a11ac69f847717b6042423181011fa22e8a080c04508ee2f6c2358d3f0212118c0928275197501162ae836106ca011461792911a26170c9298ba3004a427403c880f10322054806888b0772329c1f6810117b621042e1821b163e0d540b58c8324ca34fc32380fb088a27f4277915510de19c43468e770e1a15f4946416b81e2192407c886f0f2e082c807410184362c7c1aa8b2f1906192443785810af615fc2be8cf91aa243bc5aa8041001604040b586710ce61db4385915b10f101160228543101501162e2855d163e086c1aa8bdb06264274022881d19050c4e5ed85c50aba0e0c58f821b06aa2c8c641903b008b03e43248027101e206440a80f110de1ee4022888b201e0aec2be886b0ce219cc0b3831303ae48f22a1d265190619242e2855d04360d841af826d1746463c6a8857b16ba150c40787e907163fe45b78cba9017202c84b826d174520761c1826d1645202e69f864708d6202c2b38d509017157410d857b16ba2dd2401c52722fd1f362a685490b711e4e058843183d6027c5dd44138dd22a6c0b042b18562104c44b4129820a04a2203c92f0ca2443a0d5c1f3010e101c3a987670c1638943dd40d7848a10c414940d181a206ac06b474b86b604c43e647498c06108432040d38532028c06947478f220dea3a0ce0f20691c463c891648e07426472e46ff8e46347a359c0410ccb156494e416f84b202240b745338ef614cc20a8d368ca7287c51846259222313a15cc101057117662ae85590abe3f222b8c2f5154515b65538f93217915962a585470b6514ee34c82e289ef436431d44d9830e2542269d2ab19c631241398267173a) (q (ReplayFast.packedGroup 6 0x165429185270462208c0ab84e50d4e42d44408817115605342368c9c82af074c0e781c10392327c6a187cb02ad059632581d3039e07040e484630922047445587cb029e327a08ecb3b01ef05445ab40f58a46149c1428225049208ec054800705d60b4c07b80270ab203d408e816508c612445cc8b5724d2353a0b2c11d16120a141128249000e08ec17580f701ea02a42ac802705a6074c3b282930a4e14940b28b5308da10dc5298a5113a610ec13e8b3125822d2c1d6910f071505962ac802705a6415a08ec285044a0924003823b05d603dc07a80a90ab2009c169816520ae08941748b6708ee04745b38b370c92274442e86a7219e2d5a0b2c285044a0924003823b05d603dc07a80a90ab2009c1c182d31a16118c5cc8b6702ca128c5ab84350d56220c59b416581ee0a1412480a90ab208ec1758225000e03d401382d308c62e64174847b16a604763238559004e0b4c5cc838b07622744407881910821ee465a903903ae1c4a07ac0a90ab2009c16982e90a322cd458b8d3f198e2a3c63b847718124a744078819102a20447f888410f72222c7fd900918f2167c2ce85f701461a3c0a481450d4e1aa407a90cf0f2e047423d816518c2409c4fe86ed073103de1ce8285189a074c3b2823b0526092417580a90eaa03dc513863b1a0e276413e8c23057712342a3909681ef0a1462681d30eca08ec14982490eaa070407382bb07ba335432080f6850b04b484c8285227e423c15dcb43171602a43b281d30eaa07040738c4d0c76341c0628906850b42641aa92b7025a001c1aa849108f60a145dc8ae317410a161aa847b0922118c0968007004e44fc05482bb101e20643dc8285258210e4663892f186e352c07d8408925f04b4054913f06aa124423d84630576203c21c8cc710223fec003802705a6340449780fb0812306221cc2d316ce2d4c5b18b310c8e2d7215dc8ab213a2d8a142c12d000e02a489f846306aa124423d8439125e1564169828516ce2d8c5a58647213a170c887428588c6009c07d811d03020cbc2488559198e22ac407881501e210244458ae51ae230dc32389fd13a21c243b6828506a20aec6664ae588c622ac4088ffb09220b4c6808c7715c7148c293864721ca2742497c35508f6118c89f812d01520b4c5a98d4b115620447fd8d0118c110e6013892f198e22ac40788190f7210e40c3811d01f609d46a544399082156401382d3197e32cc6618cb900f2170c07d8439073124be59e8b6716a63344848892e86ab44fc847812d000e0d545728cdc86ab04b405485591a1642641aa908f1a320e248ce8ae286ab02a40e787550ec22c2495486dd0612290c173915d18ca080c5ab8ba71ab60d5467f4ae3a11e04b400380a91a162b8c6068469094628e2571cd0b211e3464096800719de45745718b5699df02a41698cef216935162f2863e97f3123c92f4b998456351259bc5270a4a2cdc8398b528763011c07d82d30a4a14a46848baf101e2e642df88410f2e40c403983b107862d2a0b6c16d17f135468fe893295c702a41188ae31a7d353e8cf838a9a9b124424d8cdc9a8b2e64455492f8ab224ba571cae30ab23512571cae31a8b053c66e4ae385a62e6457188ab08da350a69fcb35029e319269cc00d236934de01b849f232934ce2d889189a63003410f4d2d8d62371256ecadd058d34a66578d1f17d134962b3823f20e9346e81d880f01e2346a68fc14d16cd346e3248edb0abe40ec40a82f32545346668c802700422caa68ccbcd003e2d0a68ac2cf0571344e0e981cf0a46149c0e081c90dd2287464f4c5d8a4614a42198c5c99d71ba464f43e783a6073c0e081c919d5048e015812287b70f6c1f34d0f8b1216da685d185172d341e673861b1899309e40b8d089143009c450811c81ef3ed4291852901ee309a67ccccf2582308a679d15d0ce1322e2938525191641cc6a54b5183a6148c0e0852901de48845a84cf1858e00441004c5da4423172677c22b04622cd2675cc9f16ae05345ee4ce38a46149c30886d119be2f1c0a98b2a99bf053c0a88b3a99b31f2c60a4cd38a8e0802640c6450c8e19248658c80999b0c6c64545d78d9e433a186c6db061907a60f485d6998f0104021804c998b191c3248c7d99b24aa463e4cbd8bca17ac2a84cbb8bce17bc7404cb581f611b42224cad81264772647c6970dc11f160ec80930f892f960518c8e88071e2c3eb8403037a408426e83a6831b1f0c0c646878ac61a1a262ca3b147e131451c48978ac217c202bc05717c9175e1558896811b02342eb825c994302ec00c4c99867644aa648ca97202a0162647c41503ce44425d8c1311761320e546863a968b157c5a28670951b1d7c3a986de8b4717542a845a18b4614e42d0458b8b162a3249dd18912752d7e07c864916bd31fe3ad8640835f15240d746278bee189a5eac367066506ae21381aa8f9708b43e54afb8ac62bea5c2c17917092d063c68b408f371e443cd444989ba1122001c00317a9316e0018c5a98f7000c6694b4f80062d3a637c0031a6531a60018c989737000c5cd4c4b800634e2624c0031a1530d60018d28985f000c6794c25800634b2327c51d0c9d304e1ad923a835f15340d74a9585d22a523e0c1d70f812ff63bb92d282c71dc40b14bf986b6353a297c1d70a5d0dbe176836e97eb15742f04bf38166) (ReplayFast.packedGroup 6 0x3a40e081c904da35c44608caa839303a45c088c11771070607489ff1182306a09ac04d07a60f441d58c0d026a35c45dc826d13fd04d60548469181a01341e983d125820704034813501eb03d43558d5b186209b45d341c180ee009c05491ab102a222c356895f0c8e03d2034c4c3009a0f4c1e892c100d2070407ac04d07a203d403b8027015246ac4088ffb0ab20b4c2cc8b450c32192464541c18d4e433c23d8ba1185a09b46a54069809a0eac03b8027015246ac40a888b10321ee440788410ab203a402d81c0809b03d403b8027015246ac4088ffb102a222c40c87b9101e21042ac82d301d2016c0e4804d1a4618642cc86a700d230342348d270d561ab468b90cf08f634440e0c0fb0c8e40e41cc89fd196a075c27981330c5101a6054804d038203da026c1c9009a03a401680f500ee009c05491ab102641644088ffb0ab20b4c07b822518e218642e185e10b3207f42b7866918ed013607a8077004e02a48d58811106e03dc074861f0456013417583ef083602fc03441c981ee08948e380e8838308ac62a40f780ee009c07b8165235602a207bc165038203dc4088ffb101e03c403b80a905a615642ce80f50152186430f86a701d20724123823d18e231dc62082eb0e622c241608c611a2a30f20e4c0e9005a03d430c91c703fa15bc6b841c190223fec03b816501520b4c85a40f781d22ecc4088ffb01ee070403b855f01ea02a416983cd216a0f843568c7101d200b4620824714e9070603b855f10223fec07a816501520b4c2ce861f18a105965d980e8826b01dc23585591a12206440a87b911160e4a07ac0f502ca04d4291852709d207040e781c903a6327c07487550ec200b414287ef2092344a142c0e9039e1d540e0876121ea0b9482488a2826b059407a8c891a5e0f7c1428ba717ba461409a428580ee009c0b280f501d2016c291852519122c741aa82851ac211dc604880f1032205407887b911160e4c6a192a9190a19243278edb13a247d4565439380ee11dc01381170706148c2928435207227f4251880086ab01dc074855f11823582142c8c101d105960b280e91182285407487550ec22ecc37241658d4e01dc3aa85230a4e1d840b286df0dc2138c231849308f60a141aa8bd717b22fa41ef864716da0094811435580ee03a40e7875503821d841c989d10c8e0d5464e439381d2073c3aa81c10ec232bc1aad04905e212241724285849603a20b2c16505d21a9c03b85230a4e138c36d84630152001c1698559004e0e2c4088ffb0b3203d4074805b0a46149c51d85dd147d059607487550ec22ecc36e40f7a59203a203bc07707c601dc1eb87650eaa18fc03b80f707ca0f5c20c40f780ee0f2c1aa83d7050a34f469d8d0d1a5e156c2e1816501ee34aa1aacbf900ed0596142807707ae34f432380e9259233d4253846706aa02a491a849d17ae03ec0b2844486ab130c03b83d7050a34f43aa85270ec2165435586dd158d03de1eb80e9087e4aa4900848317ae3204697923501520b4c7f38cfc80ef03a45d980e9259233241428ced198a149c29280a905a6155c07b835519aa0f7c51e8a3b17160e5403b813500460f1c66783ad0f9e0e4c3d080f918f90d5607492c919920fbc66792c107a20f4c6118ce704da2e2a142c0450a46149c07a8d4d09c6337203bc07900ee33e213ec8b507de216440f41658c8e118c420889919e504762a485b481ef14a451b40f58a46149c51d84cb147d03a607a80e901ee047465785230a4e059423d849309d232745e3848f0d4e191c4e88c9282cb074c0e787550a46149c0e081c90ec21b84675411d81ee0474249848f1a3211ec13e846301d203d42918527029a34a45e68bd90c8e059208ec27d023a03d4142856706aa41d41f3435586aa03d4074811d04fa1d843aa86e10a46149c35789b3046631da1aac76101ea1d5407486e114850a160a6800684fb148c293827d09d203a45b380f708f62d4c323848f1686157c2498d1908c61a9c879427d8ec203d43aa80e90dc22d9c9248b5682cb439481141578c920b3c76d901712bd047607a87550382412407480f50eca074c3aa876102ae1b7c48d823f052604720abc0e901ea073c3b08a43143a0b9411f80a9000e1ab468f411d823a074c0e090ea823b246462e40f78eaa070407a811d172e41243b081cf1a4a0b9407485230a4e055c2728a1d01ed055e3aa85230a4e1d8496e411d8a46149c27180f501d21d5429185270ec21b8430883e681ef03a407a81d3039e1d542918527038207243b086e10c22327a074c11d01ee03d40e981cf0a46149c0e081c901d2131464f40e981ee03a42eb80a8823b03dc07480a90bae047407b80e9015203d43b281d3039e1d540e0876107ce17e469b91092302049c1be82e30526344c0cf8c6501ce34ca08ec15301ee149c291861101d202a40e98529023a442409385b116a23ae4219411d81ee03a467180a881ef03d4248849f023a2cec07b8b2a823b124424f80f503a6073c0e081c9023a327c66f8bc6823b03d424f849102a60f9a074c0f50b2a001c08e80e9093635340a88c9281d303d42ca8007023a2c243b281d30eaa07040ab8165193a324c1f283d707c62e0464d80e90c722ef465541658b2a001c0a6815781ea1654003811d24be2d0a08ec64b1612148c293816502ae138c08e415785a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3aec156900481c7425c0cb88310ace00cc2bf82030476084c10a801913be4aec84b8547032e44d458a8179036602c41b285672562289c1b7861b01c602a4085885d0651186e3f18a4086df27947b78f6d0c362a1c539836f15b1277e84b81970afe08ec0d98567144e393c4af90970a8e065c89a8b15006620c42bf8215003205e411d81b3042602c41b285672562289c72786fd218a1ce40858781013e02a44f2861f01c636e2485c9df0532242a519cf9f04e6386a389ce0f0e25276e07781d113b51f4e1d1907d096a1f4c05447559706099460e45398a721d547d686af1f4d1d5635686b11f510a5e3aa829714652a3e02c8a7494f338641328ed694ef388c1328edc94eb386c1328ed894171d5c3b3863a940b1fcc19549e7804215647c24765847a080c3eb87e300b224a447f876493cb3ddc1558a32929b23c41548a32923f3a0436f42359c12388c7138e19046a38823b2c0690eca247a11ac46b046924f61bc897d13c9244e1bc837b037a45c2473c0cd06b1187672f8dbb029e3e3229ccf711eda1aac7b542ad855a14e430e41639182023c038832b07d23b545348163019a0a64156894d13ce28140b384d513dd204e42c8a3b1412204c1398fab0b3a3e6a0b1c16305360bcc47348ef8a8e153c67848d59dba099c7d5416391aa244c49c893d02c623ba460c8c114ea0a645058341129929d646a8341127929b613182711d163bac6cc859d1dc929a66e182671b2d294e76b82671f35294614991c1039602248a2825e835328ec0d488ff102528ee6e182731af506a60d48539003a3862409ce230b3a3862339c26304de376c6f78d750b3a37aa16dc2db218908de11b88130ce606a250cc9af1c3d06a6020853900c606a47cc48139b8236f44098dbe846f36346f08eb11d6a08dc756485984e209bc6c08e331bc638a42cec8590536167250ace8904ce3ada504cde104e63ada041c083014119ce4d7867293ff3a241328de08fcb18343f249d99b2e09946bd49bf951a45ea479c8f322f628724d9c6990dbd26be06580c51b7d25f62b58bac92c71514110495f8f0618ec0cb808521b219d4546494786f624be3c68a0891ff09cc0628dc291970b24465406980d219ce0668e1e856709bc3f2856b1132384c6bc8e0b1ba60a1c2e88bad0ab241bc56082b30e1220543228e17111611dc33948b9917209c41378e148ec31d8471148999132098c1378de691e74a1428348cd82a6053473e48c1855a0a6c466834111e522e670482731edd226e034814d1ba9226670482651da121e60a68e6a90731e0439c42a3854620e2435c4db234121763ac874f0dbd064642e819112c1217619e833b12f5216e42d833d067625f242dca910682258a41bca7714ad1f963af8753032e02142e592e3143e1b7a30fc97706762a1a20ec04f00b22c7a159c3650ad22c1c3e785f0846f156406282370c3e34d440c88110fca3fec41b82b30b42107417b885a90b316741568a24854b42dc93542a385460a9448a483d94fe0aa449047058bd21e0c234871b0e0920e64d282a911b9208e48a892b06de24322d1c5a31021204e30f883890033a040e047cb8f961e1c180808510791e863d084328f9f1c9c1ca47cb86f243f40de88788f5315e43b447a7a4421e86844926a85b70b6c31445398082008403187a70f5e3fc440c820f0a7241ba3b4c5591c551676020857b046e00842ac90050b3a0a648b446e78c561b9a3b2ce1d1c360fbc70f47618d5a389a3aac9e905ee27e2389c78d1d051c160e785508df7358c37185691d011b9e2d385610c6207f42a846c5885e4bcc2b392ba8d7f10bc2f585e521aa2212334c8ff0236233a1d4c3a91485198e58c8a428cc31c8c16945858b4e32f22a0c66b05ca16142d944ed89b613043a887590ebe1d8c31f83ac888f15042df844709da0f0a32ac85509ad193e3b187570dc1192e03580152381190e2ff8d448c5308ac163461191ba10444d745f9921a104453645e1928e24522eec92d1566104456b45d786c21c1407445b5948228dc2078a3e82fb05f43d442358d5a257c11a889b0b473fec2d045998f1216c487b458b983e0c9a294d2df05f630043a8909714d1149e18085b1123646e434a8693197a45ea292c31b1345148e31a82d48227044c3318c588a33191c65a44838906497a279c49524bd132e2ab8fee897311dc43590911811129e1798a70893b022c054417583da05d41a181a489130d7c59683930456168a003c0070b1511a60038b8c888b001c35f443f800e3fca21dc00715cd10e60038a78886f001c5514129800e04a216ec00705b905be003816e8833001c25c43e7800e26fa1e6c0071f110ec60038b92875b001c50c43ab800e3f32153c007054d0e660038f90872b001c32a4223800e088a1c9c00721090d560038c0685d7001c5e242d3800e22e2142c0070dcd08be0038cca8457001c3304111800e04420fec0071f2d0756003905483a7001c37d41cf800e43220e4c0070d890706003904c82cb001c8174135800e3e1a082c007203903de003864281eb001c08240e9800e1da2054c00703a901de74086e080af001c02b83a480d3378411e8d7a809b1abc8114007809a0594003404d82ca03dc03b8027015215648d58819102a1ee4445804d07564b041e883d3026a08bc074866708ee01a41c980f481d3) (ReplayFast.packedGroup 6 0x150c0bc8069045e18141b2917b0f1215ac2e88e8101d20c8c1a5422f82f201a421890f706960c6c12b82cb049e46c4117425589d21672117ca1d040601a41a5825506a643dc3c7874f0ea218f43028365085e108402c8539045e167601990970e7a1e62117c513045d10c60bc80690ba20d4c1a58a270a1a0c6c165824f0406084c14384310a732874034832f10460aa48538538859708ec18390250596072c2b582e70ea243da29cca67150a3f74544445186ca0954191801901d2045422784510d4911fe016823d051e065c1004469a26a1d4c8b2445da13e2b72214ca1f151905e6214845d049e05e405880b920bd1176041823d20f6413c1ef8e5c8853020c1808085047615fc83d436f919a361c0a88dc886d342b46b981511afd0b6e23f899685974b34133808510a60b9a0bcc02d047a05e410042c99d720d4a159c11108b90ab615682730c390ab68568d7880e3068c03842718ad64abc4be834509e1099613882a51b2a053c1328d78855739041328dd6854b3b4c1328e1084e3374c1328e3c84df001c1d242678d421a742a842638a9e0b2a11bc60d0c12090c4cf42358d821b3407441fd8afe192a0a1c80b051d005e00b8142835303a4196822b0d49038e190808b09e1031619080a88107407c520406980d2031404180e30ace41c4834800f1c6a062c12e82590a96175482983610b6e07243a3925481c7020c03480c501c649547f5833481c7038c041c069025a020a0bcc1970525020e0bc80c521ee1e44034808282f305e40348edf21323f2c72e417980d226a2071c06913d90316034913e81071b141514069818a01a40418e35011a0e74071824902f21d1c3fb92bc82f3020c0628e3500d2038c2b38201001e09742a5818b049249142d981b30549058e25980e881c701a404180c51c6a02341ce80e3005a091c100854704ba058c95e87f72489058e0d9904081c701a406280e30476058c31e8747085e4af20b1c0c50106038c11d8163147601a471a808d1172491484490b721fa0de41bd81b3037a1d4c3c6893b0eca10cc205927b2342414491482c10ec209cc43c4163818a01a416d9245216e43f40d988c081c70314041839d1025031606282490ad6080401680690106038c319874701d64af2071d24521fa1c4c1bd40c580d215ac100800f23c600b4041839d044a031453c89d914ee16744ff823b01c6184c3a392bd017e03ac21489e7151d038e062808300d215ac100800f23c60e7453c8a77005a27642ce89ff04761d54008800d248a43f41bc837b1b6a17c470781b903761d44195854f11950316034856b0402003c8f1802d2006020c1ce826304de35d46e786730476053444c40698106089413d80e300d203142b38bb3047e09241009173147646fc50488b9001a006c85f8041146612a43ea87ad029a018c47f8dd4818b020c034816321ee1e243c880c5117246c450e4163818a058c016823d0402244c164416380d2020c06288b9049e084c0b1894724d5058e72e8a290556141a062c06901c609ec041839d044a08ec12381a9141101a62b58201001e01a411f82b300d215ac100823f02c609c2034c0830ad608040168163049e05e430982030036400c071839d044a01a488d889914f229dc4ec80590ab229d47c280c5113501a6041856b0402003c0168163049e085c0bc81fd0c0a1d1c30982130406038c1b2839d044a174427885510e0201a411a863501d2200c74091a1129a3da47b68db31ece03144f342358e8e093c1098203164e26bc41140698c8a18143a3861306ca3824034863508d20e6411a4069964e01a4478417982c61f940bc856b04ce08020b1c56b040200b400d80e304f6020c1ce8225049208ec1ee823681c7020c071816311720da4156823f122628a2156c16301c60ab416dc74712be393a156c0e3055a093c489802d04020b260cb857f24d50ab6071808302c622e41b4821314520dec0d9892e82c715ac100800f02c608fc15682b39be240942e884f1038a1b9a156c1630ad6080411f80e304e3244c133c02d010649ac10ac3dd01d507f63029135016203ac75984f1158218d40fe416382c6038c3a385ed1c9d058e07187e502c605e687e893c82c7038c3f2856b040200b41278213042e400c1b28083073a49ac7278a931002279415940e381060e74124823b048e216411d83650ad6080400880e30c0a37c4812880b038a06f42fd8e4f0f060b6c14240e3873a020c138826f049208ec12380e324d619cc3e5897c81c709ec05f80eb07ba38a47198de3144a3602041d097144e4ac42a38567032e038c24681791daa085415282ad11aa020c0c486ad1f5e099c7704083944e4ac484b85670a8e038c24681791daa065c10a82a5055a15240199089216e43f41bd87470142020c3a7893b002e4104195853902c60b2482884e8855b098c1388eed1dd50a968bd8b9d123108560bc909701c6159c0d992bb248905e684b854701c612342b38a27073a08ec1238a6d11aa294c50a859d14d1038e84b8a2701c60f7c8f740e381c6425c0cb88310066028451385530ace05e4152827b044a08ec12391bf0f4e1e847d08eb11b7e1f8c8024179a12e065c2b38a2702f20cd431d87831c9d05e613880e3212e065c418803301420a9484b80e304f6159c2a98a27073a089411d8247237e1e9c3d08fc31b8e)) (q (ReplayFast.packedGroup 6 0xd94122862b0c6215840348f7f047e050c8128df104ae0c6c0e5855105be0e541cc8a1d0ca60da41a18365048a02743158631018a148c41e43698b6218ac318859d0a1a14141b4880309cd16762d884eb09d2144c1b48802852717941224055839601541494245848a14e6096809c899f13e48a4447d88fa497a156c3eb09f24afa139c2570636099c1734245848a031483d4245813a2ecc15682450f1e454a122c09d04920ab4122809d047e2c0a122c09d04920914156809d0b62021427482730d464692139c09d0b62091427484a50b3a0ab413d85a7044a031411f9025237e0a5450e853910423df41398e0c855b02745d982ac885f07b464a42ad813a08fc7bf85b106860e0412284e9134202143c8863f081a0ab21d4c4b3053603a437f8350855b02742d88a43147e1aec5084299818a243c14c83a8848b02742ce8f7f0b5a45cc12282ac86d316b42d3875919c20a6c1a74343818a4af2155c5610e823edc3968acf06be0da2062c09d17660aac1a18e5d085e03144d44343868610bc062809d13163dfc7384343885e03141a1442f885e0aac04e844f976603aa1b4c3690e810dbe2b0809a86d3198481a43438b760272155c09d20d6031606284010139099606c80f51fbd09161b4827306dd0316062861d070201a404e8635018a0d7c90582a9089e159404282450c960d0c12d8bb30a2613ac0b08265099e0aaa122ce5d048a15fa325c0c5175601a41a891650e9e027431a82a9241615940f88567176608fc10085b31d66039c29480110a9a4ae449b46358552031404e8711049a2a72314d10313a51876124809c8c37300484b459d813a149e2d690968a470e541cc84a2889f15847418e0f0e5a1c8c1d643238ebe1d4c37040c5818a020a154d18f01390a6e1b080e9026b04d42ce42978b6e200a062c0c5013e01a434580c5013e10bc04e85b1010a01a430d863e831322ec0b9c847248d031654e8bb3013902d6062816e813b02747e582a9013a0a5c14d863d081a091c11e802d1bd226fc04283350c761d4405a81890f1e05cc04e805b016a01a4197904122a247148fa890a852f01a404e829b052e0c8c042864a852f0a6c1918085052e1e0c93c429785364a4c14d8069052e18a429342978536187490c8323013a019c05a81eb15ee149c3a887910c6a148c07680ad23c6193425f84bd00b2483c537844f02c2091c14b464d816a07ac07680ad23c60a6c30e92190646027437482470fde0a5e14b82a48c970384320915f0f06238a30ec323010a0a6c034861d0f061cdc31d461d8646021414d80690c3a49b4314c79106a51876191829b0a4e1e3c2eac51309d5149e14d8323010a49b2191c29b013a019c1238de9137e246c34986be813710ec2f84097812e026a0d6c5d503590aa68c6809c835f1e0c31d41978af615e475241798ad229ec2f8413f8bde179c1334099813205e204ec0b50536027409f81af0f06257c31d8197064602120d7c29b027e027405a806905521e2431d8197035e0c8e19181fa835f43642ff875b151a19640fd8201049e0034007815904ba2cb40d7432386024af2154c0b5013a0a6c09f8085066a4af209fc0b5013a04fc46c40178026005a09fc29b055202d41ee813e835b0c8c12d413f8bd61e440d686410a9a02141808527027e196459642a9816a027495e417393d60aa4476409d85362a7404f829b25260a6c54e829b0bda0a6c30e80b523ce01a41a881f1085e4aec04c809d22be03bc0b9920c8c3b01a4345829a83a31e2464141bf837e0744073461b8f060d4a306c42f25764b12304c74f18fd17ee12c825b001e334a2c5c7e9206d04fe127856b027d0a6e05a8233939e0a6c52042278466089c6c744cf86d205341398dc884ab0954100800d00224b1c1d242558a8a15243f383a4842f00dc2674179970a006205ac0b502f2085c12a912d00dd095605a821702f209540379135202207c423480850c1a412c337421782f202d410b86051be244b488e81bd05460cd43268c94842f02d476f821704a90a2613380e8835f0d2c15f858a80a301a414487870e460d94147829100a206ba144ce0f10ea3eca0bcc0b51f9605e210bc0b50e0505e62fd8179042e0a241458335016a3b7a144c289016a17ec8128ede851305e410b80b505120cd476f85fb816a1c0c0bcc0b504aa085c0bc863c88ff1e041c9445d83f207ec006896284ab02d44d44217842e02d42f781fa842f25f410b860507ba457a117c3dd0a6d088630283650f123a040744217816a01a41a982170f260a8a10bc8b1016207ac04f83dd01d9073e26187a2835f073c1104179854610bc4d440b582f202d41178df1223a06f411d8c94816b05e403480b5035e43dc3c1834a835f02d40bc80690bda0d2a05ac22f08fe06bc0bc822f1be2084c88e81c521ee1d3c1968f630f1e1d44302917b040602d40e5912d223623cc18380590a72130412a41af82f208bc6f88213042e44740e2912d0bf615ac801839d040216dc008832d058e3d8c22e854f035e230c41e45fb845e446c0bc8df100b2084c10b911d0396071430283650ad608042db8011065a0b1c314865d0f121e3c5f545b78b9a167638085508a87200c34f8550845f08bc0bc8605005a08f48e090e7002b005482f443189d63f4c271422f82f208bc165c60522be0f7419a422f82f2) (ReplayFast.packedGroup 6 0x23744dd898911be10f42be47699af2382c0108ddf0af6384c3b48e0a90eb290c17b8a2e8a7b0e2429e876890b3416c5fa4853849e1fa2418c4c30fd230041ccc03522e61882114c39908b1014e0298f0f1b6e3a9c020883080a7014c11448319eea3e344738f8080a7089c4184005874e001402989dc87770eec28b4621a14a18843b748478a1a0d4a41ec10b058d09a601a82688c2318444db48319e1e20866d5822d1d351dbe7878bbb1ca11d16853893f1e150b961698550853726841d08bfb0b1e0b92133c2670535195634b83a684171624105462182a605446c1452f902a1aac32a418f8bbe1dbc0c74371806a0dc21a1c5df03c61ddc01a852f0682466c1a188670d5a1d1431048138af612ea349c6950d251a1e36486bd03820e5434347e9806a1fa440081f9006e4292401c0e311f51fa68c987e890032e944c847f7806a3c3a349c69319791fbe087832a8fd304b4371433383e21e341be4205866608123f3c7e715711bd62a786f48fcf0fc453f47e5a44a2912350c40f16c9070e0e186a08f5b1eb478847e38ec61d5c36e47d586c6042c8e642f394860be452182f313191f2e24886848bd3009c87c410b821617a23d6c6191e2508de11b857e8f4f28fc4368a288547043c08582a305891e8e3c086de8f43090c50f85168f3316242bf479391c20e523b2c6591751008e0118761804e00946e8475584862a323a0c99105ea28a2396cff524e6182c5f947238f02247a144c36305111c6623b8d1a8ae3433417c85708e271864788426181d215fc13047118eb21d3c36e47059e3609d470042918a6a0a4208ec54d02391c0e3c584df0f751c0691c86710c8e3be237fcf051c8a11b478646f58a9217c2373ca95132a3c443558f14804737dc0118e488d9b2e9453246c59e163a3c7838ec100fe3c22360c26722a11afe071806e8d4306ec0d245d78f12175a34fc5b1137d1a2e01a8e6e8973009c25c4689806a43a233fc0350d1109e601a827884ef00d413b4673863615242a386f504bd05560ef815488a7157c229410186b60402337c33b1651198623191c88cbb3e947ca84771cc90f0e1f584fb0785194e5ea86528c973fa417146358c9618d2329d2251515193617b894280771e24315803a8c970bd417c8a9e8c6b269c17b89c289db3ba46e58fc71f763af451a8f5a889b1134276461d898626aa176ca7105da2a12214c5ff0c0210a2306ca1f0dc108a67538f0f045236da2f4c10f015116763c486de8ae7362c53044578586115c1624205934a27a41028a6689ef1a5c54d42af8bd21e0c87686f91005074e2d882af03a615cc29141d38f06282c0e942af8f061904157863c83a7484427b89bf03a6287a2b9c20304361e0c2f485e30e0a247a157c601055d150e85f90ef229514e607280dd0151148e8c6824e8913150c074445199ee072221cc78909ed0876302821c88273a3c36d8e9a880f0d4c78143ab872a496a1b6c77906d90da638c835281c7038c36243438ee24452190c789103a22142b486de862f255c4a942aba0a2154415f834a85533a042eb42a59e6e3d2474d8ec900fe3d02151c361015103d607a811109450a667b98d3485271b7c92086e485232f6c274428f83f607e42a28d30850f15142a6867e84e70be417a896880ff172403f83ef190e22d2115c3630aa2099c115813c840f269443689b6839f1ba40e7805909b1015e0d6820706c2001c103832100ad09c678e8d9f04623a42134cdf31e2609d4781426584d200d44e58de484b7414450e420784b609642a5820681c70994306852701c5099607180e117662dc2071ca9d231a038c54e42459d8a37dc1368f2e846715642aa8f2e844300d47394189a41e4232071cbb3252503162b9857b0af20e9474a409d806a101a041c035221901a66cd8db1031236a2028c0df04c900d6034809d018a091401a80831c5a22c415580e304420bf44f080508443038c04180c5006a01a404e8245055622c4716878d209206f44f082908107038c04e823f1efe0884147828d0ea606f48248082844300d411940e380d20314122803504e249aa041c035010501562e787d6806b00d429c403b8456435201ac09d1efe0274122856100d200ec1af8381085e18c402a85e50c5616c427485a70aa2200c391803501af0a6c1a84055813a08fc04e82450c6200ec82481bb00aa0c5c172865d0b09015604e82450c6200ec82481bb0702169c2d8856105261544209809d048a18c401d8055209206f488e85b105520a641524055848a0274315803b018a15842e8806906be035c15180e306ea0eac0449063087200d4278822100aa0a1c1398ec3055218cc184824d09d21ba446488fa852f099c17140d780760a8c64a809d00d209140de90250b1206ec2b085d10aa2035c2e8862b0c62158429190e320c612247d140d7813a40942c4820300763b0c1af82a9048a18ac3188633018a16542d891b301ae0a5c1e684e90dd22324495890d1166249a151c24523c6091404e800f0ac2080201dc245200603141518343013a00ec11f8df0807701a404e824506860da4318862b06ca15842d385d10aa208ac07185b11efe08fc01d925f0286409452881cb017211421b4c0c506d20a8a291c3650c62158411082d321c50a5e1b2862b0c6218cc2b08f83017a46ec14b860e86d302742d385b10686))) (q (q (ReplayFast.packedGroup 6 0x1fb2266ce53099a360a312c62520a11f9e7c98f208fa726643f3468992aa28a43448a3e8f932b5c4488a8a8f5f1b3c2dd47a78bb21e9c7df855b1f791e9e2aa85571f811e7e6cf8e9100823c5c6cf86651e391e5601a87a68b230384036872c85bf0b7c17185911a391dce2af879e8ed30cf419d898284c70c6c13192028ecb14441a942c5907a4ae416241e183c2077c48b473b9e5e3d8477f84b91ca91c9e1188f5e82ab01840aa471f8dea2ea2321cf270c863d2237cce8d248e3a62362c213237d1b062ac83848d3b28ac45b8a548d1b273494e465f9b42031c6fb465584623a62329cd7704623772321c4731c9918de1678a0c850f00d4143422b8d9e08aa1b8c77306e1183e1a2896a8517174c14545e1809e1f4a0d4c361035110de1b1843686430c8431e45b792b228ac19d84e682430dec1bc8753242d047e090811f003116c62e78896858b0b1c3f782c4821f0b1c162810f21750a2e14592b88b5b084c4d044fd8a9a1a7409e44058e763c621a7c751069d0cae2db832a8587042c16143a78fae101430583a687770eec52044cd846238da256c4cd0d1a04cc4b884ac88333b3c7508f3d00fe3d12126c24d1f950e8e0088c590a9a328a146c4fd14fd07de2ac8b68834b10640d241ad86ee1e5205ed27b223606b205cc60f017202f41d141ad851a01642a281f6819b41dc6d040cb819a032c6be4163835a058a2d5c71b0e4e0eb22d2c5a5147d169e23b8f268b4b290c7ee8a1088b31164461458588c6049c4c241899d6606246ec45278f261a12278ce3f1cc639a46c28a351c71139e515916b14a90a3688d8059118e38c4146449d847641b2244c0372329113678e8d9f1e2e204c748443f969a31e221ecf9309d9104e6c18da11b3612e46d84189823e04840c443cd9f263d6a1e4c35f06c2194a1e1c8dd137210544db40b7816e32821ddc8fb082a28fa1d8c2fd09d508a62578228864f26c40308920864b1c1c4888327064a197c60843a987922eda1c6c45911c208a21c3c2c511c210fa1a7c7590ebe1d8c24442a385460b1a1a6c01309e10aa64ba841112d90a1e0f38cac8457126492d42079d2624cc79142058df21ce20d6ca19019603346bd41639bea3c640638d9e8113022424e41438022364209cc3bb07d502d695c80b4800b06b40a185eb027200143c785e5123e14142f681630eca2e8a0b1c00502720e040b1824f05e106b609c824f070e058e0d6813902c506b61f481438272236c0024139828604e42d88204828704e42d38005071a18ac319878f0a56184c65e83a9006a30fc1ca8206827300141c68143035a0e0431585e5069a04e20d6c387028700141c682870b4a0e042b0862b0f1e038c28685ed0bca1fa415484c302860d3c11588d703590a1e1c6863307520014871852b0c2617b41438035040f1d1410342878a0a0a1a1d4c3e90719081e7828f0b1e2a37cc2af8298827316c41788363174619ac09c8206871b00142158005071a16c41d4838d0b6241aa102c20500bd0ea63c7863f0bfe40a4267800f20e10e361d4838d0b5a00143c7842b2056190c95784ce8753149c1c6c38d070f0e1c10287e911462684273438d800a1e3c215838d0c7e40a404282ad855a44321c6c0050f1e40ac002850d01c6488c215878f25f203cc31f8087217e021436243878a0a0012102c381000b0814127913f040a093c00287892422464c36f42af8d2a1952142c4290509099e38f8444840f1e242eb83b0840b00142d585b103f506b678182050825035e01a83c280bf419c514405390b20e32002c053000a093c400400580a620c407181ad0c6618ac2b0863100be169c06b8a1d12122684103803509d22f3c00283d50549035e41881ad00be32540dd85610e8e45cc217835f0b4e18c431580350ede13a406b83cd0b09035e31584e9055e18c42b084b301ad081e2e88267101506b602f85a7035a081c31b862f1802014c01a839909d613a44d08a1d0e8e10bc8b9802307520e1a1e1c3c31ca90e1e2528463006a0e1a1d4c35f07510f0e71d826d1ba10e1e1e1881b101e0e1c6d0814d1c910f0e1e1814d1b1221f46d143c39c6e21f47254207835a017c600822500a620c410384eb09d226841008a1d001a1e4464a863f205206ec86c8bed0899081e01a8bcf0f9106b630d805f9002014e0298573049e038c30980351e0a36747478f1111ba017c416405380a618cc8c787450c6218ac41880351e1e3c146ce8e8f1be613ac27480210082118c2528387101e206440d87af10fa4384783822515fd058e2b986130bc200d41e1405382c6093c31e85731062014c2068035040d058e21e81ad0c5e18dc3608831006a3c3c7828c3f1d1e3c4c6f984eb09d2058c23184a5237e3e0c84e8a011e0d10f63608268835b1b043a280351e0a36747478f1300820d64112812c80a7014c2b9824f0f2241240de90251062184c01a81ad07873c1474788351e2106b631e840d01c610f2029c83100a61fdc274862f0f2241240de90250e8e0d7c3608163894a00d404181ad02c60f0a360c61b20d50f0e7828d9d1d1e3c4c7838a01171d014e3c8904903da20c4071863f2052014c2ff84eb09d2129401a8f051b3a3a3c789802120f2203c40d887d1e0e42fc0099223078517863b48e1285371784542400593420a6c1d38081001a0014360443d936e) (ReplayFast.packedGroup 6 0x8a20d3c5630d9e124417281a6865300dc0e7431f8eb606ba102c7810b5216bc102431b8ea22e1a172c7290e3a0e5417242eba16611620b5c24902d50b9e07190db00de001216cccf71a8d0b163ba84ac85671b4c2de42b18f2243da152c5490a8a0b6214fc7830ac61c6c2f1862b0f9e0b92130c1692241074e18081d284b33f2c3f442558dbe1a4c31c423781c616d2114cfcb01d5085e844894e839f120492141a985c219642a841a1853e2594313417f8f0232ec2f3860c81a33fb4068416f80de1fa20b5c23f0496001208fcabb14fe2a9c1588920819b2ab405589f480d328b4797401b8036400c0b78069023e07ac2c6801b1d664234056821712a20992034c01b230a047c07580cd0036049c0b78511023e482c11d90a907ae08dc034816a82df006c0d080cd2416006c09bc765024d047e066920b0036027c09387650a2206448c286a7044a08ec582844c80c7018c8608c62819b03348c2801a819b047c06680eb085a006c0f880e701660bec08b82e9026d033608f801b017e03ac216823b006e0334275816124be049c0f5908d0b1a08042a392b909da14547c940cd80360c1c08f86eb1d660ba406680eb084610b42069229039e1e5208fc01b022e0ba4018809f023e07c417d80f7024e02cc282813781c6290c3318a110b6a28fc3bb8bb0823f027c00d8225017e049c231823b160a14441a9819105cd0336175908d015a047a00dc249003502d60f980b3084e03ba048ce0f175a0caa03fc769154a0d044b4401b8036289c03f801b006608ec11280bf016a118c04881f105f642041bf874f0ea615fc1ce82010a8e152424682c509fe0b9c289921c816b01fc00d8033047602fc04881f1240a4224840837f0ea615fc1ce82010a8e1234275817e8123033403f801b047602d41ce809f044a038c0c880910cba3f543308115806a391a05ac0cd00fe006c019823b044a1d6c2bf839d0402151c24681372176027c19880e3017e024432e8fd50cc213c47234091817e0b9a03fc16f0036425c2a38545181e00cc11d83d3138a07c490282fb07be1ae482780ef016a483c03f8505012225fc4ed86e9006a0a92048c6b9026e11ec08a82b50122291203fc01b138a413c84b80e3026e07c435c8b91076e00cc077920f0346151c05a837705f648141e98545181e08ec05f807f0f7605fe0b0843c80ff0d440bf84f9006a01fc4cc8115063e03a40d484b30ad901fe1148f931e7a3a847a28ecf00fe3d3a0bfc51709ca11540bf421189620aca0b7c5110036303c0b780350313285c51c416f8036142c0b781f1240a13aa0b7c4c303461a22066c3df00370e74066801b0312118c759823b044a02fc28880350f3e05bc0f882fb06fe1d3c12a84a31ec6084212ac01b02de07c41bf874f0ea20bec9028225019a118c11d803501d6108c2168511031202fc3cf86eb1d662fac12a8211865248720b7c0cd003600d4288816b831202fc1128463047606443cf4091947e290c3fa8a1080d3038c922401b81d60f740668513073a006a02bc55b0aaa3d7a00dc0cd047605bc17d83770036141411281f1240a128c07380af015a118c075840d017e015c25b83f904c200d412282590b49015e11281f1240a128c7b180e71cba118c37580bf006a008c02b80b50f0a16fc25282110bb21a341c58d891b62360c2098d9b1aee203c048816a80af00d43458221048a08cc346401b82de0ddc17d80cd047608940f892050a22039c0578eb30dd62e4472e846301d602fc23d853509d20d442528069074a015c12a85450402006c01a82450bb20e2c40788410df2096634586b3044101a625286eb017e130434d8069058e0c6c00882010aa600d411080230d1a0842034c30f01ce1bac75980bf022a483c00d803504221764346806884233cb46d083f31e4505be0b7835282eb15ec108416f8a22033607583dd1d6605bc6ec86eb03d62e442c6818124be038c12c817516e60bec1bb85fb070e202c01a80d7013a0884066814f09723bea12cc0eb085a0d14075925f081a0ba401a8258868b3acc0b78dd9211a02b40f586eb05d603ac92f823b044a498c35386c70db20d141458260868b3acc3758b91006a1a2c11080c50976091212cca170d3906b64e6835882df03ac1ee81ad0dd63acc12c81f105f639740738265257223bc0b74259835a204c92f823b044a038c05f82590e22267c41c857f03221614146879e84b306b4409925f0476089405f825903221614173c0350f3d0966075842d0eb615fc075925f081a3acc174850102c2096417385fb218a244446180350d390b9e85d833084b3161427341ad902608ec17481ad133e15fc905832f01d6497c1a9878116221a5c21680eb081a038c2118501071a230c26284e6835b03ac1ee80eb085a204c92f823b044a06b41bb816104b23e4c01a8f5a84b307c407380af015a3acc3758b911cba02fc1a2872504b209bc2768b25006a088450b868d048906b618386eb06a6058419780eb24be103417480e3035a108c280858f05ce244401a87d28b1f0584071875f0d4615fc1c688c309cd12de25b858f0cb61a92226c0350899204e405920b098603ac216868890174794075411d823a496a3f7c23b21311d6e3a9875b0e711e16056825d0516152c2a786a504c105be95c88eb02dd1cbe3c28738835b1cbc0d647ed859e)) (q (ReplayFast.packedGroup 6 0xaf632b8996854b089415291931b610a966d6905d0066194c8e18daf054a19243238d9b1b5209b46c9852504ed0a966d68833099a41740198653044a36248478da108ee15642bd909d101e03c45ae886f1b26170c6d290b903f60c3c81f8d9b0ce609de13a827084a736c43938ea084473a346cd82311df9071e32c868121b245ea0e2c23b054a07fa0dfc14b0ac21b2435e85a90876287c04d419d94520cec4aa40898296022209bc14b07f1036e36886f6815b3d2c785929f1e9d00fe05981bf00b2036c05880b30066483c0df81c7038a1fbc10180ad039606f411182df0c961d448248137044a00fa09bc19d026d00fe05f80db016202cc06c80350066483c0df81c7038a1fbc101835f04460b34958832f007e094c6d685791b4509ae7a585791e65094e05f82531ebe394c79c8efd003e3b6c02187ea84a715e4135403f86be1fbc01f85bf04ee094c6d78da71b4636c46cd805706c1094e1298f0b029a393213bcf5d1ebe15fc7298efd00ae2d6476d425384a6015c2ab8f6084a7094c135cf07029a392a129c25304d63c4a129c61907b23e1443d801f01e212dc80d8e42807f123401f4223865e00d404782bd139e28dc5108a4704a61f743ec8276838b052c0de81c50446151484b403f807e36bc6d68da71b4636c46cd8d9300ae17141b0d1a707c100fe62d83e50f4e00fc1b183611c9239543e38e4a86c73d8479e87c71e610d8600f836306c2053477743639e0a3c8c356806286c311dc03d821b829a3c4a01fcf5f1ca63b2c77e803f1e59071e0df835f006a036406d81c71e32086c6cf435f847e41aa10dc7ef1e063c7c78e8fd504720e749588f171e42008483c86ad0b45071e0de81bf0fde0de405882bb0436071a188cdaf04d7053472a421b82961fbc019920f016602c40e581bd038a038c84c92b1212e08fc2a283b70446017c29d885d08fe0af43f241c7806a3c4c1358ec0837f00cc6f480d92132425c2b3814b068a093a0d0c3c50815052e1ce8035029630fc1b1835f247d052e95a80350436052c2bd84d306c60d7c599823124a212ea0a5c0350342052c1b083651886305c8b0925318da09d45bb41a1834200d46338bc10bf630fc5d9814d166506860a58035165e086c1b0836318ce310c61d85fb062218dc61f414b806a17045e085a5065e086c10183630bb2023c0df814b038e30ec2fd8c3f17660b3c59980050342031c47a41c789a60d841af9265167e317c0e38c7301f6157c81d8815111617a491889fc82972f042fd814b187d17ee12492328bb3463c5bb45c1880216920dfcbb3037d169601a8c668aeb11dc0ab41a186c60d941af89c9141e068450d44fda1b2181427e821c89970b4c372435b810a0cd2159c49105650c6601a8f2e80a3192481d89d1101e1a9c0788051061109fe23b855f1865059e11884ca807f11dc324801f01f212e481d89d10b4a05240a7880f0eda03c401f8edb207e059c2ec407b8ab6192400f85a520762744386870b101e01ec40840a7804e11dc2d2407b8972075c078903f02ce3b6c32480f908ee009c0a780a706321714437803f0bb215d4609403f807e01ec3cb40a78d1e0d6c09880f9004e1fec3fe87f90fe222a40db888912623aa405385750c2a170413f85fc8673059c90d88bf067222f4204803f036d178e118882c8b7b11dc2de45d98e9622bc75445bd8abe03e43248c288b570d3458644ff832213fc90e45a58ee630222c7cfe111a516362ac88e88aff3d7c3248efc80c7010c031457783c6177c3504103a14648a4081853a8adb36747828f071e222e5460a4051859a3b6a005c00b00a115a61a686fa8aab15645a441e183c607822a9c23f025914f62aa853c8823158c343434389aa0d0a04bc1eb012d0eb6320834d0c7d097651f8a370b6a10444014089811209720bfc5ef075a0b4c0bf4215a31a289c10a44f1896602e2276ca3f14d628a2273c4e70eee1de454244e795aa1dfc54444dd91f6024c4aa44c9a0be093a213c567084d12f616e81c90fd112de01a8e56879308f47e5436989ba396a182c499224a049c2878b7e85af4504002428d848e42da0e6c19f0286428a0b5c64d1291002e1f4819f06d2002c8bb875d0e5e0f2450383e506d2002c269816b22ee0d941af8cc1196e11ac62185050519071e639846b18bd002e1b4816b22ee07343b1836506be12dc50381c70926002c25e82d70c9e1f8c1248304838f281c0cf91770eba1d5c0e383d307d21ce44e044b7a4a6310c60b826b07d231b21b4c08f07ca2c8c1b443db892e497a0b5c7670eae49840b5803120e105ae3b3875707b605aa1b4d253038e0d7c0ce8368853f15a414f85aa881f1584707840f0b650dbe3b387530ebe18ac1b744ad8f1e4412255ce9f1d0e09b46ee440f8daa1b0c1b7437d8f0e07c41be417d82fa42ea1e0c987128107760ee84c9078107a62fa840f03d1128e84785671766104a00bc01701111166323857688af080c4d0444d8266075c130811b0e7d0d361a6843d873a05aa1a6c56103f5082e7bc834d04150d6602080bf06b1109e11f8d0e88371a9c34244138b76436c00240398072125c8ca41798e6605e21fcc5691b6a4b8c11a817887e72bf417043a590fe106a07fc84f036e03fc25543958d321e8a1c3c0351e010dfe396806a868b091c00d432b9346313c22b42e5813e) (ReplayFast.packedGroup 6 0x2cc058810482b300340ac43f9a39614341fc4411948a177c52040d181a215f2207c43d20d50ef632c8ea28743012420542e7887a038c1d084c8849b10ac0b04135869604d4615419b84960932014c029208247cc0cd83bc849b490412685630d9e0b9a0d3c6cf15f6159418981a68553425c132407b8552234a001c00300f50ce6001833881ff000c07f4101800604020dbc003036d1026001874c87ef3c2c72683cb829a369a1dec1d511ed0ece7828f15014e39121d0c04f049d0e3e2b58ac0869f1864010853c868f0b641c9425b8bda48820cfc0ed016608da0c1ce85046d0496093850f068e096c272410d89861b8c0b040df89d205ba017c33d0535000e00192b1005d01165fb85631d06037c2a84003874213e41d080030a42147420f8a4a800701140928002808b01141c78c4b0aba00bc0cf8c3509a61474242810d184a11cc2288409189104361c78c4b021a31bc0c18c2f005e067c61a8485008a195c1c184af25420faa0c1c4d3008a009421d410d805e067c61a848509a601141c78c4b0ac604342398c250d9e499c39a83f6821b00bc2b1819f186a12142698045071e312c2ae86570a4214742288c4903064a840869065077a2d1c1a78551034e161c25f438f805e067c61a8657071e31bc24292a50d9e1b44612815118d10e3e022855909a60f445798c48833f134c022846d0886210c4228829102a42746258b5b07a23122022c0450a4214741d0841f09f22aaa022cc7b008a00ba092d177005d037e2e68164805f037c01783df09a5037e017840f1736037c0928c35033e31ec23b8a070005067e01783e517350496235812481bf00bc5cd80df024b0f9463d40df805e2e6c25e8c4b081e037c5a780210ab604941c540df805e2e6c20784bd1896037c001903b024b203c80683b307a6312206fc02f173600cc25e819f039a00fc06f80f6805f0e3c20784bd189600bc61a83cb184a11ec092841124be31ea208c02f186a0f2c612847b011e14741c184770976102627a8ab6824b0e3c20784bd189600bc61a83cb184a11ec001812507ef09d45f743cb8ab60f2c63d802508e20e2c266881518de2154238851f0a36135c3578c69176646145a7814f00050f2e0178483186904960848124805f00bc63d83f7079631221fbc02f18f61484653882b108a165c220402f804a00ba1c7c409071e148428e851b0822144428984fb0a0a2c2c4c08aeb0842108c1fb44118a42147420884f9083e2b7a208c5210a3a146c5708af10842140457a85df15f11026204838f081e1044225846707ae0424231812504ea32c2233c44b08ce11d41eb8bca88cf0f5c66d444b8ab611c41e3883e88230f5c208802508e200bc6a0441199b6119c66b44098a6a0e821fbc5df012624e21d0c51b147d0e3e25e838f07ae33921c7c4bd081e157c01284cb1ab211c420884511aca34841fb8d0307420e3c6a443f7897a103c2088d6508e2147c28d8c09101e205440d88550812135c5b086af049a32a21d0c5210a3a161c1fb83a11556112c55344cb804a103c2af84bd0a3a146c579838f1a42352429a84f5159510ee21d9078882311c420844bd87c612f41ee8c7a897b132c207855f15e612f41f4900316d5134e01a8b78899b147c28d86ab09ae214436044cb897a0f448018bd08823147c28d8410897b103c1f483d107c60f7425dcb9b189231ec2af847708a32d6c8228cfa888b157c6049023102214fc7fe443b904a2032208c52f1811103e01a8c748813148428f8ee687f3144c281862509c50f9e17a8a8a823b04743414085810a0eb21ecc0351931069601f80ee81cf07ac0b880e1034900c6094802b0062039a1e2c4eb1ca10d867c984b6823b04743c18360876f12dc3568e528297052c265417f829605fa1d5c14b2251005e0a58016871b052c207429f82960a7a1a2c14b0689069e0a581a68037052c00d43658296149a108c14b04210d8e0a5838c8587052c16141a582960692133c14b04cd0d860a583aa86ab052c20840f5829603d2085c14b0215026e0a5809a812f052c04b42df82961e4a01dc14b00750b760a5845085b7052c29c426f829609ba11ac14b04690b5e0a585e0800f052c00342d382961112153c14b087504a60a58128854b052c16e427782960f9a138c14b054d097e0a58b9084a7052c1aa423182960b4a088c14b022107560a581d48393052c0e441c1829607020b2c14b02c904160a5810481ef052c07b40e9829603a2054c14b0151088e838908f001a0b5a087c10f21bd073e0a584bc826b1d6409a400b80163f2a08cc791075901761ef8d7680a308cc3ce4009844a3f2c01a82250012014484c8e0280a300241128051227e3d72028c277011e00241528225211e42840e7913f1eba427440780f10d1608940fc800f03f6151c86384cd23260024339825f044615fc1878e2e8013089400490c70999002615282250462002484c8ddc80130b6c12982a5044a0d842b9908f2142073c45588190f62203c11882df04e20184112800903f60084112805d00a2102474686731d0d002601080090232025216fc8ab10321ec40108187114200246aa42db844a464a15ec65705b5073e23182a506c215cc0e784cd08ee11cc236825313e60af416f41cf854a089401b910904a611c423589f3039e0b7a1b0c239045a3a7216fc6551ea1)))) (q (q (q (ReplayFast.packedGroup 6 0x3c2c1158659022505b601581071e95045e0158f4b24be041a01ec02b1b4e083415b802b0706041c7a58249132500ae95a8bf91e1600ac7268f2717663d2c08b8ef7007a3d3c2ba83c91d2d00f6785802b1c9a045c2b7802d03fe21dc01e411780560a24726402b97663d2c8bb8f4f0056120424b8f471e4e4ad478586ad07923a5c3f6811680572ecc8bb8f4f1e96497c7e582471e161ab479383c91d2e00ac1f992431dee1fb47a3411787e63bda089c1250d05041e6d38f270b2a044c726816d1dee041c08b8f0a820f041c01b8f270b2a00840e28e97001215ec1bf82cd1fb23d3c8ca8493074d05b60898e4d1e4e369c45588151116156451c849f1e9e192433886ab09263d2208bc021025628e41e58f4f0932054c7a441139b4e045c08982b50419044e6d3820d1e4e044c159814f1e91044e455880f1082206c2ca80211e9e05b4799826b008649347ff81131e8e0ed432380fb07da21048aa8baf00e60ebc2238f3e822716547b18113059a3a5c0048d50856715bc15942b59c9a3c9c6d388ab101e210440d82b51e9e053c7a482c50da615e4926849118a50ad67268ef701f23c9c6d388ab102a222c40c87b9101e03c40108c570c92220c25c903f0b7a029c00186a9028a075c19c416d9156203c4208ff105d200842ca82b5093a0ff474b80091e8e0dfc020871501f60ed428c86650f2e028c0ef816c87fb3d8c24e82cd18f23a5a162cf271e9e12447a782bd1e8e1b4c1748595132e191465a92590c7a295c1628a4287e70a24726810707e6118c60243f39f960f2474b857b1e16089435681f71e4d0a261448fca807b00f474b43cb8d5a11121d3c6671e4e3d2437790ab0d562f0a1bfc43f11550d8e15e8f470da61244849851512b20b0623682b7a4be3c9a0c3cdfd030e308478c429797663dfc145cda7041b053478542098ace161c15c403d8796092c7a5859505d23bdc01e8f4f253e15d43718bf91e4d00f601e81511e9100f62ca82e90406093c01e8ef7059e089492084911e4e354479983f3142500f62b7823d1d2e091c785824b044a00b4231828b24823c9c2368f470cae082420d8f271e96156477b82cf01f215ec8098ef70af63fc4078893302ea083415b8f33007a09ec1878405095e4a441bf428b88c6045c86e8642851308f474b824b1e96091c7858289015a15bc32c82c10d0a1cc4248849b04660a5a144c2471e160a2c14442979e92045c7938643004e08c2145c24b048e0a2c056856f0cb21f2a145cbf91e4e091c11e828b1e8e11b414b849114710a5e1258f4b05122fe47938559047a3a5c35382471e9e15d423b8ef705163d1c22c8c27113d0a2e23d843a8513092c1238ae90dc508c61ff919d215504fe4908ab914fe325c55d40df8ac20ae2003c5ef0bce1c84395823105120f741e885110a1614040bf8731000e278439180df0c4a32444d040078bde179c390872b046200d41ee83e307d2144428585010bda05fc3988709027e18948288007237a0ff209fc7090e6205fc2f685010a1614441e883e907c60f7411880350bde179c390872b05120a2c09f8be106c6182c1d381cb052e0ff61dd83fc86c748841b183fc85171b142d691a3110e4884145827707fb37f47a78f2707fa3d1a118c73721fa48fc118417f8e561cc40bf850b0a220fa41ee844f086105fe071872b0e421cc422d817f0dc5116e39b837d00be08c2228c12705e2101e1348a3884631cc439582310bce17bc48f85110a160ece27581610fed08c638487310e561c84118856107c64acc2f380350aa219141d941718322101a073c17101ba038445280e683333f7c06c810a83270fe48a0411d8b120d5408e40a983260664054444b8a96151c15c44438f320ae2152c2a504620ae2204d08f00090ae62dc843d0b6505ce0b982b887f310f425183ef87de04b621e812c87df1814586878907ba43da1dec6170fc21022190c43d211d0a5e8de829685e300d472241c786160fbc52c881e8387144427541a9a11e104a0acc225025a089422e8008827b3d843568f5c826b04d4174842f00bd04d6174842f08861e2409a813d0a9a153c2a48569123e196491f83f90a7504f6174844306420f7409ac4430f1218ec87b82e903a204f409a856f158a08040ac824e826b10e422182e903a21e2431d85ff242218f41ef813d085e145417881a9038e14ec8b982010386003c4ea813485e30ba4221856f03a104f6174842f088614542258789227e484421c81d121ee18ec17885ff027a090c1de444b85d210bc36642f985f20bdc4d6444388860ba4217843d0d99110e174878920fe10f43a0444182664562201c43d0c7902ee3eb80bb080510ee86989a11ec509a608d895482573d2c11c8da6820b00dc75185150255036e1ef80e301b6159c97040db97661bac3a980e3020a1b6c8b280db084e19ac91f40db842a10b43a981050db6459406d83d7081a2ecc21d80351be6367400e83c71e0a130c05f8f090882247413444419be601e478a8e4504ea11dc81d8f0310321ec404a81810eca16da21dc215020a1b6c191c0351e2504160718bb301b60c8c00d8a5e81b7038c06d8bb30ac61d4c08285d30b96459484b86eb084e150401a923f221904165d980e30ea61bdc2b1842d0b061d7c2a88657020a0f1c1ef8eb91d66116c3d04031824e07ac018410581c6) (ReplayFast.packedGroup 6 0xf7405640bb842a142c09b839d227e141405d8301037a40b47c990030a1a09a425b40bb8a1602ea08fc247227d02ee70781fd0a0a176c1838205039214344cf83530322161408f841f07a202ea102c1fd060e1e2c36382c083fb08142858e4f03f90816285884683fb49ac89f82ff0a0a142c3f341bfa4963cd20dec50b0bda44fc18081c3012106e64b0897b1ace25ca0c5c62d000105e62fc8a708243180c730409b8f0208145c4407780ee062c1ee809a817b05841e6409b806a000403b800f045e4ad451388fb0cc62f4a048c3dd045e01dc01a8001001e0eea03bc259231a01dc3c88787013608bc70780df012205e41ee83e901d600d40fe4091813601dc3c387911c1e037c429856b0be2173c5d68753045e041c1bc8121037206f404883a9017a162c8d0409b8f1a01de82481bd22ca15ac11781bf00ee026c2e585e5054e0ea48be82ae837f15ac11780350cc645cc3b7409ba09206f48b2856b045e01dc2e785cb0bca1f5c0df4077841a026c03b41218a6e041c09081be841b1e3414440778f1a01da0fec6e300021b9c8f441c9869a225c1b785cd0392112a0dfc0350335062e180913e82e705644c8409b8ac610f40b981050d7a1b2404d4173887a06fc14f413b82d2083206ccad709aa0bdc1f840578a8e153c2e7870e806310f41864029976600a41758031006a3d7a018cbb3256a1b8c1c080350dce3d6c0188bab05b6177c56d4031879200d40cd91bf1d4215ec5d98009256a3c54018839d1e6100c66968ad915aa24ac4fc8025164100a695a802d070200a40838b9d06f20dec03581bb0ea2013c5f54029806a4ad41c083c9005a015c0f8806b208200a40cd91bf013a02340c5803080af0f247508bb31ebe15ec17580571f964ad41c0802d240a412427584e90ea6118c25289a103fa036404683051e8a04ec25885c304c63d541c386512426491a06cd2b507920e047e5920509d21294275846320921d4c7508f150636019404e89fb000216d404080d91fbe066408883871eaa0b3c0b9431b80520272182c0890a8e2b12175c0351ec102a60548d3885bf05fc18d42db81c64a2a0e2c1c5001a0e8a162c4e90fed06d60da91f0858315ac04d42899d021b9212ac6ed04a90986130874305110af616d84b124dd0ade6e88e0708ee37da15ac6770cfa4362095ca8d0255055e7968e491e623a4c0ab8ef28553289c15442b3944e103c154c3df0c790a5e0938669022a23e419d88ce8353159c7bf81a8851700841c5411d881a0472144c4c70881067e206819e850f00842f1414b8d2a052a13cc03f039908460e5821083b300d404981d9208509ae23182ea809b11c40264255898e1132124c04f0b21032e065865e842306ec1084231933a37ca0c6c287181606c40c688628457003c5d5421fa15e2642106cc45067e461c3e041a5834a03aa0ffc00f22c907e619d809304f1071e6fd8e03038e37e20d0c34b0a2a0d220cdc433244200020c9c1930009061e3c589b2830b10f4037417587d6001c28b416d8b520d52094c12703d604a2095c78904a900ae0158432823b105c11b411795922b0c5548a491245044e34c915081070f7404140a78c92009407c80a7207612e4441880f030a1db40a280f1067240fa084c00f1ce1041e00781b2803742649588344801f4ad408382fb068a006c2b792b104023acc72e800f00223f6408489510551042695a8107068a4ac407584230ade397418080e306ee0b7c1b285112135041e7bf92b503f207ec84c800d0a8a397410f80091321041618991068037006c18080e3026e05e484040ad806a000201ec19b0f5d00c602783a0805702dc0d040018056497c000402b807a3d3c24d8001822e00c40008e4d1e4e009c0158643007a3d3c7a48f4b0ab215bc2458f0b046221dc74b403d80563d240008e4d0cce00f4056814f1b4d02b60158bb313e21b8c056403d800239340158f491e4e00f45d98f4b0d56220c1448ef6807b0004726802b1e9211d46d381071e96054c7bf8f0a806300ac7a48da70002053c7264001960a00c40008da700563d243778107007900c60008da700563d24018803d9e9646140a98f0a8063044c000802b1e920e0c083846308ca04147a3400180563d245d98f4b256a3c2c0189109044a08f474b803d1e4e341443d8ff1021200040ba82cd059e3f6c77b410980563d2495a8f0b0062442411e8e9717663d2c01e8f271a0a220440b900320f23d3201ec4a100634ad4785802b1e922ecc7a58f4f0d560ba45cf402b80620ca4726802b0516393408e80310056092415e8f4b1e9e00f47938477020d0416084865702090476095816d1c9a04747a7803d0b4d05b6095802b00620af41fb412b865200c208ec02b1b4e0474018856720d211ec0758326823b00ac7a5908f020d00f623e80318062118c015803d020e3d2c08bc2970802393201ec48f006300f47a78f470056045c726803724be3c9c23581071e9604742ed80311bfa427440780f10256465477b412ba30a3c2c68a8d251d2d00c60e6803f006104767a681172006393208bc297007a3d3c7a3846f022d00f67a3803d22ee0b04726411389423c9a01ec03d044a044c1828e4d0ade41a40c38362822700f40158da71e1604ac11686cf1d2e044c32c925a822708942b78fb709fa047201ec03d1c9a12840b686cf060a)) (q (ReplayFast.packedGroup 6 0xe6c10383ed059a16d496b850680c7031417480b1006a3c8c79680ad0d4e368411c80630b42053443d8e4910360c2c79280cb07aa09e40e680ef1ce207ac0818506819703ac065892880c7368435386191e5e018c2ab8f31029a45dc72440639b4208e40318c6307aa21ec1e78f24818b00d47968f05010a02b4797861901622902031cdf71b42032c03140b1806a1e24320863d103a18042ff80850b3a3c141218135024e101c724409da00e1ffa04ac0b1001e03ac4f183c9237e08da044cfcb0811005e751865716e90046075800f812a00d42068089001e0ba445b400f802e003c3a080110a2a02540448035001e103404e84c3018902760088515012a022401a800f081a0274062c19d11210276008842d0cc6144404e84c4802f02542118089006a0e7400b840d10da130c3f48d9d029e0bc42008f8b100e1ef412780590d9615b204ec78109ee323c06d816c812b10b451f408b8dd20b12044c00f14510046216800f01c610440084051813e05c2008c4231c9e28fc5148a4103d228da007c011001e005c045824f175607c41ef86eb1d66097c04483dd073a038c05f8059006a10447978daf1eba3cec021805081172644044c0110012089400b90991cba0a3a008c10901c616ec2b381f107ba0e74216801701c6003c08381ff01b60c4c22582b90456110c3a8874f020a161c2c490970a521bac759861d011210041008011058e0cb41a8850317d609ac3fb80350315018e11c801d00c501e6282925c8033154c1704017802e130c5748fcb1766006400b842d0cc500661a286e2802f3f2c574834500322ba45d986e31f96482c03380dd01ca01e400b82c3006a068407380f7066204547818f21073a3bc438c8f16802f037400b8ae9176621747e580e50fe60cb41518549158901e600b8ae917660064546885d1f96482c1c9847f0f1600d403c8a05065e13b203cc7e509d9006601a8019002e01e42348fcb1756108c2168ae9081a2ecc071808b0dce13a404a89f7155e2b4c91586bb10c202745394095885a2ba45d98019084601e45d5808b0dce13a40ff876b002e11a4070840d012a27d40668ad70106177c2538457050502562118019002e01e423486f3085a2eac04a808a813b41843be89a0812b2ba400c801701c2103404181e3131e271c2ed86ad0139022e0718ad915622b542bb8ada80f3038400b801900be020a00ccfcb15d20d1200bc39d084608541288ae91f960194033822501ba03945d987a7078e065400b80351e623cbc7968f25048e0f2478280c5012a006403c8f2908f6022a03ccf230d5a3a4c03c85c3188e191c3e8887310e21e944148ffb040e12a41dc8ca70b360b442fb828109de0ef204acfcb048e3c145d98ae9085a03740728f2b021a3cac07a851302a2428c7244017806a06540128bb31f962ba41e382150f4e10b420680bf02520e2c4078819201a1ec400b81a71eae3d747a18079194e025412386e70dc6043416d85110bea177c5808b0e834f065400b802508462ba47e58065044a2ecc12383c90dce03146e24017832a0094574821517661e9c094838b10223fec07280dd1f96019c211842d044a103407184c3034e144400c801705d63cf47af82750aaa177c01487c88033107416b401797663f2c57481a708f6065401282150f4e04a41c588111ff620544458225002e0a4435380190c8e19c2085ce532496392a00cc1bf1ea1005e5d98fcb15d2069c23d8493042a065401287a702520e2c4078841002e1a9c93f84a5068a006428c83b705e100667a886ad1e19005e5d980e501ba3f2c033806515d2069c23d8215032a00943d38129071620544458a4309b6005c00c810b0e01069e51c812981ba3f2c0338ae908c6069c04581291331022e7e580dd01ca044415e808b1fbd069e23180dd1f96019c5748129142d065607081a7006a37dc2318ae91f96019c07080dd01ca0adc7038253032a11c42358e01057a37fa0d3c42315d23f2c032822501c22ecc12383c9006a37dc7018231018a07da082c78d0f0e04120c5c18b1e6e3d6474d8dab1df63cac02385810aba00841678b388317089c41040f3a1ae0702043c08701e500f601e843d034d00f61ce818b007a1b3c2b187cd132e104a0c5c03d0d9e158c24a8f7f082504663708699111902f6319862f0f0610f41a383ef05ba2ecc44683d70009001e04280068123079c5b740858122021428685150232144c92c80350179046604880850a1a1752048c09107ba16ac01a818b227e038c042850d0602078421e8be30a2a176c2818bff0536393c6b385dc817709a41b04085812217b41ee913f012210f40718613044a0e740e4808506a6064401a8f171e3a37d401288fb105a02ea042c091227e06f4180879102320214301825d000107f644e871683930acc04841bd81220acc048913f006a00041ce843d084a1e3c256852b0c12184c0de8301211214dc84a823b0ad60804957800d0a0a0f448f1826f1f2610620dec001044a06441a98f171e3a37d40128559105a0a6405dce910482058a048c21507ba02ec048926b023f0eec0004091837a047c1bb8215227e02ec09b92210602024427483dd0392015e02b8ca4839312cc160411f823e06f44be411f8176085489f830105f60244275811f07ba15ac1008a270022144c0de86f511f60b1c27f8162826f) (ReplayFast.packedGroup 6 0x1e9c01f81cd006602540c080a10286021c1a88073058e0c3c04b8099063239247498ee31de615ec5af4099870a203c078900d01320374324903f1c6e38ec2bd8b5c81bb366c77a8ebf1d1a4a1c143818f24e1026672a903f1dfd025e25b8f311b623a841c380271a120104527409580ca426404082fb006a425c2a48a2725620e7401f81cd0566068c0a182c70e76177c4bb40818e122712038c03f006601c2032c03f0566019401a81a306a60f7c00083810775019684b8549073a00fc0e682b3256201941ef80ac80cb145428081430a22117c2858035133220da01fc00f0016039c10a803f0e120194075801b175603d41ce9099044a48fc036c03500ce3c44789834f1b39019601f800f00da1e1c96f806480db003c00580eb003600cc01f90972132186c0d085470426086437e848d0131019e01a8f0480cb4264114403f8016003c0758215007e019400582c880cb0854005800f03e20692028c00f001647aa014d19305be1e8a008c01100174ad401a800f000200a411b80b300a2002c5d9800f01c644f4032875f0ea62a3486b86070c160a4c121806680cb2ba403240678e3e04e2032c029046e003c5f9800b023a2bb45d987a3005208dc1df800f016644f4028800b1f96482c03380952316465c1a9826480a3002c01480351766003c000823700a20f4c5f94051a5622a32014c00b001e07cc3818bc90a1a142c1c0819121520372005c035001e000410a80290702017c005839d006a003c15680290a160e0402f803500a1002e7e580b3005207cc00780ed00520e0402f80b307da07cc295839d006a2ecc05f81ab1e0a3c440058fdf0ab20bc408880270dfe1eac1c5402980523f2c5d5822500ca0e7401a8bb3001e038c1e480010a2a3c442918f130206186456c8ad312ee187c5fe406580522eac02f40299f96039c014811d0ea6003c11b87df073a2ecc11283ed006a07fc02f8f0501163c1c7888559094a15e41cb881b101e21ec69a83e11be60f54789402980ca019c0738237016600d40078029086e01b40f880f7062a46843ea824880db017c0b8402981ce025c11b80b303e22ecc07b8065001e45943a98bf300da0444040800b0332019c112839d006a038c1e48de907aa00a44cc810302ae3aac7b2864908a61c6472941039e0a3c447478f130c32163204bc06501ce08dc01a800f00be022c04b8c3905aa0eac0b84097816600d404b817081ef07c41c0819e81eb003c2b39097089d039e00780ac81cb00d478e40e1806a091206dc0e105660064071806f087a4844820802d01b60f24173873d00d6089400a861301ca0d6c21790a3073a012c0118beb1e6e3cac3d48f5681cb017c071806f087a00649089041005a036c1e482e70e7a01ac0258beb0fed038600c80e300de10f457481d081bb101c1a9811481b710ac07181850049032e21e8222819309cc0b540c59efe0fe421e922f044502ee11d81c481731a0c05d40b1a37e066a01dc43d005f006446d40258c7a006609b840d017200641e88b5480330064042834d026e103440e8d630172038c309802f07020fa40b78035044a0f8c02f8024805f0064042834d026e103440e8d630172038c2ed825b23be177403b80350dce0a6c01786670076300c374808b026a21d408b81dd00f500ee0718137006a00641a68085081a20746b191df0dce199c12d8077005e0a6c2ee85db02f20bbc1b681fd100900661598019026e038c042803b016203241c08791018a048409b40c9810a17b401a874102e103168e1861081630e7400c80b9006a184c04281352386009201dc019073a00ec0428225017200d4309809d826a00966f98f05004a02c201dc5ed026e021401d83810322038c2ed84f90192031404e40c9806a234c48a892d124a076c6b3409d870200d40c883531be900ee01d8019026e103405c80350bda130c07185db07a22d5403d85dd0682027414d8bdf06e229ac4048805155a249c3db87d9014a024c33f81c703f1027609b840d01720f445aa80190bda021464a81bb17d604ac04e8acd16e903160c880350192024c0dc403b803204dc206881c803317ac21e862b0c620a947e5908f0eb210f431585e50bd6021400284130076175c00c820a805f00bc2ee40b9a27e10f405c808500b2148a05cc0b9079202e40628fca8173021405c843d049e108404280cb0e8e0acc2f680e31c9e058c47d40cb856602e42b591a10b26080c21e86030bda038c042832f0bca10848af82ab161a0d4c09a8745104502e604280b9152e0f8c00240b98196021427880b9237e12d41cf8fe505c610848dd82bf197903360c8817d0661032e06580cd010a15ac23082e6819b02142b5839881973f2c04287e8818b02141a6852281633c1c78887a91e090276206809d09be097204ec0b1013a323415a8ce8816302143718dcd0cee02743c4814b1979027628285b4811b023440d880f10f641e479d924b1eb90236046907910223fec04e8e9d24963a5204ec7ff229a3ce2046cf3b0ffe3a7a031c10b1c96027471b4047815a1a9c01a8f2d1e4615e40318fcb047a08947498047016237dc06282331e5e167c136827d10f63b147928ff1041e09ec04640c5a31a018a058c0351e5a02b40588619144e3cba058c0351e46018c7e5823d1d26011c11280c501623cb42bc80ad0d4e168443d881b1fe2))) (q (q (ReplayFast.packedGroup 6 0x39e40af4033801e0b92014c0510066002c014803f01ca08e40114029865e01241998029032101261978033009606cc024404b865e0df43664049805a038c03f86350ae203241a182f88067085401a80e706461c4c0718a40805b0e74005800f01d6012401680e3148200cc01a803f211607cc073800b001e1ae407786d71e223c0c13880af0c323c4c8f1809f019900b6024803503e6002c00780bf20d60d7c01680b50a86019c6ce8f13044a06b2024c03f2116017c07a92b1030e48fa023c74108a100b60f9800f01c6158428585f1071a2f24225402b808e00d40058bbf01b600b40358049009e01bc125822520820f2402986a70226012c0cd83ed00ca48fc3c68b73013200ac031840700f60f1c205407b8c0e182c3aa402b808e002c5df80db005a01ac027806f04960054015875f052501960058bbf01b600d404a804b80162efc01690410792014c089803500d60124027804b07020da491f80650a1207bc92f929703aa05dc51c82770dfd01961e4800b177e00b4820805302260e0491f806b009e01bc12580351e22065c3538225011a0e744088b131e09014e00583c9177e036c01a8065016201bc029805b00f623ea04cc02d001601ac024804b00de46dc054828c812b066c1f6802d00d6013c037824b07923c447478f070ffe206c407839d1e0a1564360883b08c64a5c178408d80162efc01a806f04963c4400a812308a20e7417884631a123c12032c047073a14d40058bbf0702017c01a8f05079200b4035804f00de092c7888197044a2ba43fb8f110dce3c5423881f6808f002c037824b005a014c01a8001177e036c023811f0702017c788861923163c4a023c00b00de092c016806b009e0e74029803500022efc06d8225002a41041e486a70226011c04a923f07022dcc5ce819b024601948c583ed0ec2023204acf11032e186485a8f131102289c40b8aa11be501ee01a8a3f17ca273a031c0631c91014e01d8a40804700d46cf4017802e00ec8c94017803204b418f80170a221bc200bc12d004a0f5c00c812d012a183c15881af0f7e1e0c01a9211004a01ec3848023078e005c36e8a1700a6144412640538032184c7958f591e823b242e48052802f145403d80190a6a144427583b102b2005c1e080d6812b04b401a83810032074418f80db0a221bc4275862080f70f7c01280190a2a038c1ef8035015a14041e9850b011e10f47e580950c0a1e6c80a829b00f62ffc19d8169176a139c67b81ce812b038c28a9223087a3f2c1f291411efe0012043c03b0d7d020e206805c80e7464c7b0405d815a10ac043807305d21e4483f80830076039c03982e902de130c01a80ad00ba25d4469858f0ee235ac210896c80bb039c47d803b01060254073806f006a02b4049806100b9025607388dd128a06344db408380e60ba401d80ad010620045228699017a0a12041ca2100e602b4073803b05d205bc0378801148a255410f84dd07be02f41ca83371af610a41334073810601cc01d8035015a039c04a89a5122a2a140ef80610a2a2a2c3b8842114fa3f3c3da88670a61025604a80830f22039c7f1842f01323dfc8bc814103da0064158803b0f2218ec3018601013a0cac14784d8813b2a5c5f68295063a00345014099807601bc01d8035003202640d482b081331ba427490991eb2380413691911d91025604181ed05fa3252041c095010e00ec05682fd07be020c5a08b2d0ce607ea04bc0351b39025651f803b012a25e407388d303ce00d42c7922b10ce1ed40da4095812a039c47d40958cc6025401d806113210256049803501a2290a043ca2900e701cc0438a3e80e70d9c01d8741006a22da038c92d00e602b403887890032038c04a902b0bb902560f2803506ce00ec4de83e706e620243db88070f7a0184286850512f62afc08d8093019d01ce206803b137a108455980a501a901c603884f900e501c656880730a1a25ec0b4866e807710f4012842b087a0094206803b00e20d9c02f8035116e28fa043c42b015901ce01a80d915b501c60388a29087a0094215807301c623ec21e8025081a28fc522818d12a901ce21e879100320cd415880351fc610bc3df82b3087a0064309868b073a4ad411d822109560a1c0704071807610f401a8515004a10ac288824d024e101c1e2403b8076005c00c80350806103403882e917cd01c6309801922f610f4154803b00e21e243a48017044a00d40398a310986021c06d824f00b213cc04e4087806a06442764081824e101c08a407380321a7a038c43d0f121d2400b80e30a2a14040398a83053625840b4807101c6005c48a80a30a2a258401a80810f8901ce00b80e30a2a10f43c48749006a01cc4ba807b010244aa039c43d0f121d2412e80e300e2021c0518072810f0f644934073802e1404039808102d200d43e240818a2a0672039c3d9159501c600c8599139d005e3c4843d0032074c9028301037607d40129211066a10e406d8a8d0dca10842ff8243049e016400b4003806a019484b8549073a00fc0e68033256202041ba800308c6285c4cc81a3042201ca001c03f231e0e7484b8065256a00d4040909905f6152451381cd25620cbc0388f5d1ebe36b47968e530006068c77e8143058d01ce13880a080e3019484c808105f601c438480350fde4ad411290970a92289c8c792b1073a) (ReplayFast.packedGroup 6 0x30406180c7003a010463582331e5e3714837882d0eea203c7f88c79041e04c48e7888f112a1fc40db8a9901fa01d2002c00d0076001400c8308800b0034005803b025a001416586cd0766118c00984a5211e3f2c00a80250842016401a8016803304b401f4015807602247bf803b001a0112009c6cd01150036006801305fa00ec0b94013825a00341658005810e00ec847828f000900363c4800d00da00ec4c8800d004a103401d801b001100360068f7f00450036009801500322ecc0068004803300ec18180830051004e5d986db0aa60c84002400d8f1200ec1fc80c50231002e3c78077005e165400680130a1a142c01d801900161414366802d151225e44498abc805b1b343b6803114fe00b44b089a50cda01840ad40318d9a019c01a86b70cda28e2005cadb15161de40054019805e0034286842b0a1614dc2828031017240b2006c00d005e1b6c282850d00760e04023400d89f23fdc01d8505006a004c286850b006600bc006801909f23fdc286850b009200b45458a8112c22a0c030825480930bd47bf87f6806700cc4d240138a1a142c01d84c31fee141427c8013134a00d4019c945136226f409d89b4802710ac3c780130759006653f885b05ea00d455a8a7f12de00cc553813306d60d5c0aa4013805e00ec7e585ff126a10ac159803b0032133c0098f7f03250036215878f204206ec27c8505056600641b48449217e3964006801300f2133a022c309007f020c01240298f120eb2011c6050119006e02e821c802f0094206803b0032017417980971e0a3c4c7888f070aba2e5414540158076423a008c4c3002a130c00b805f001e1454197804f12aa28fc008850114790056007832f00ad00460498054801f004400a800f010a145441c86fd0602144403840158022003c003809a8023142c0078015107201fc01a8fcb002a017c03d8001004636bc1ef82751aed003e00787350cf61454040400f80c619d433c805121b242c428a800f12ba252c008850b12b5004628a85330021003e03186750cf2014486c90b1168e17cc3af808f0cce046c0eb8045003600a401f835d0156142c2da80490a5a1dec432886107ea21344248857072211e421a8501001e0574130812f0982012a022c50b03ae023c08d80630cea19e402890d9168e16d40228a630a5a218c43387c30f6a0762022c6790cea01445a390d90b6a075c047867b21621cd401a8045149a275c19b80931446034c03787b2808b046c3bd8093008901be830882f1096215c8438b1b04a20e443838325021e2974627826114b5018e047850b00c5014639a871d046a01443c0837a80a31c743c080e90e6a025433c8e81072619d408782570122142c28a87350cf601bc38e878102ca0b4c11a8393011e01443fb806389a228fa028c67b0a2a0bb4028840d082a209c283405180c600d40288e50812b145419840918a2a19ec093408f8cf628e2013c02704fd01fe00c82d880ef0064815406d803218ea035c2e90249015e01a84ec80ab05a44f7405380aa014c20f801480a702b40428053006a00642ed804f148a017c51481e509f228f47278d6680ab04dc00c807e80a70e0400a4045918a06c404840158032001c7078053071a16c437a808f00da015c04a840d0ac201540e580df06de37b4453808501320fa4022850317e2434400a8620808b00640038e0f00a60e342d886f5008a023c0368057012a10342b080550396037c1b78ded114e021404c839d00ee05d422a80b700d600dc50b406b90b601aa04cc085090e2ecc31040958132023e003801900a6225c2e8838d00ee491488d809480a7015c0298019000e383c14a83fb006a017c000405380ae0214029808f00b2001c1ee856b00ab00642f892e300a9014e00380190dea383c1c780350032015c54b800900a602661ee800080af006401a806d000e0f7402b4095806a01b2047c02b049d018e51c84d105d901460318051147e2dec314852d053a219c43687b5029a217a046cbb3019500c604686db0062247410b4031806202365d9910b0aa60012038c3310101002e005807080ff002c3ed407b8016087a037c00b052d01b6005819a80d7002c09f406780162342032c00b0399018e00581e080bf002c1dd401580160052029c00b078501460058668809f002c47d404b80162402024c00b120900fe00588e48067002c490402d80162452014c00b11f9006e00589068023002c467400f9206002e007800b01d6006c01f8011005a060c0734011809600cc0d98029005a003c024805f01661a643c080110dbe2bbc33c817b01e5004600885af0b5203cc0bf809a809700a40d9923e806706cc014923f009600cc0d980290016003c071804f1c1e1bd402f83170cd6014c028808080a7003c07185b106de2fca028c00f00f6105c5f9886b05421b8a027c04b00220fb401981b300520894073805f0d4e03d40728fd501ce02fc1d285a0809700b4024c23701cd00ce0d9819080530e7410a8011005208fc0338035002208940058e8f1e260d646ce4029807e00a407180110366039c01a82250016003c03681a51e060d0419e81eb12cd00a607380350f590046008906b001e002c075802d005226dc01480e3137200cc4a2808f00161fa4261877b0096012489789b109f626d2025c02900662514197834113360df44de40498ef6)) (q (ReplayFast.packedGroup 4 0x381400e8037001a3d7400a8f6122121384112914d1d3d00561ce800d1eba3cbc60a88111ff6000c0b390191d3d004e2508002801b000c01b800d0912144c2e3400d800a004c2ca8f7f1e26109c74f822d001a3cec1048eff17460b3c5084013a266000e00980031efe3d72001c017073a08cc01585951e5e004c72a8daf003e20ec4078ff100063bfc05d8e9f001201048a68c790e2a002c166827b014638140a48015057604043cb807d1d99000e1ce823300563cbc72a883b1b5e006c7b08069102a222c6358019004e4b4470280031e3d006e333801b044a01ca00dc667073a08cc0158f2f1caa20ec4078ff1002e004c1748daf003e31ac00d8e9f008245341438c790e2a002c0a78775059a1a3c13d80a31c0a05140a480150d6a0aec3cb88ad1d9a01f40db401b8026199c11d8072802f004c00b823b00364264702401b802600ac6d7839d002e02ec77f823b1e5e395463580730033009c0534017873a08cc01585951e5e36bc74f8009250d005607d80f91dfe3d8c7a940138056395410d8dae801b00147ae80431e5e0084635805b001a3d842af879d0712077c407881b1fe2004c7bf8f130622051c0328e05018e030452084270c463a7c44a887d12661a4407f4013829e054c72a91851e2500367bf803d1e26054c7ac400b8af6) (q (ReplayFast.packedGroup 3 0xc00c856f00160054353800d1eba00244348f130d62005c7ac806b0d05006600a8003001a3d747b0813d0d563c4c7ac83db20320022005c015001a3d740018489002e3c4c05d8009007245dc7ac86ab1ec1002600680091d3e000c0328e051eba3cbc119800b250d005e00a800d1eba000c358813d09323d6200ac01500323bfa00ac0171ec20e740068f5d1e5e30544088ffb002a3c4c11c924b1e76000c0328e05003a371429f8cd91d3e20544458233247201342358f5916fa3d4a00cc0171ec2000c0328e05003a0e74797800d1eba005478982391b8a14fc244846308a5005e8bb8002802b0e74797800300ca) (ReplayFast.packedGroup 2 0x600040294003806a000c0008a450bbe0012000c511001200041ef87350a16001a004c50b0012145400080350a220f5c0938188801300440e14007806a001c001800f09d6058438240018a1600d40048000800b00145204009800a017a001c003005636ba001c0190026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30248 : (runProg 6 (evenMask 217) (s30248,get4 s30248 0) p30248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h76 h82 h86 h88 h90 h100 h102 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u22 := (R (R (R (R (R Z5330 u26 26) u36 36) u86 86) u90 90) u100 100)
  have good : Claims4 f s30248 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5497,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2022,Z6260,Z2022,Z2022⟩,⟨(R u127 Z2837 127),(R Z6954 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,(R (R Z5711 u36 36) u100 100),Z1153,Z1153⟩,⟨Z2166,Z6428,Z2166,Z2166⟩,⟨(R Z3013 u90 90),Z7170,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4820 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1438,Z5857,Z1438,Z1438⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6594,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3163 127),(R Z7500 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,Z5183,Z671,Z671⟩,⟨(R Z1657 u88 88),Z6056,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),Z6729,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3291 127),Z7668,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u81 81),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z2059 102),Z6310,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2881,Z6986,Z2881,Z2881⟩⟩,⟨⟨(R Z294 u86 86),Z3849,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1192,Z5749,Z1192,Z1192⟩,⟨Z2182,Z6476,Z2182,Z2182⟩,⟨(R u127 Z3062 127),(R Z7319 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z503,(R (R Z4861 u36 36) u100 100),Z503,Z503⟩,⟨Z1481,Z5942,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6623,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3211 110),(R Z7521 u88 88),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u110 Z716 110),Z5244,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6080,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R Z2672 u36 36),(R Z6796 u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3325,Z7715,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1004,(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),Z1004,Z1004⟩,⟨(R Z2104 u33 33),(R Z6356 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2910 u88 88),Z7077,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z354,Z3880,Z354,Z354⟩,⟨Z1280,(R (R Z5774 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2241,Z6530,Z2241,Z2241⟩,⟨Z3101,(R Z7399 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5059 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1520 22),Z5991,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2518 49),Z6655,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3235 63),(R Z7541 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5307,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,(R Z6114 u88 88),Z1911,Z1911⟩,⟨(R u49 Z2701 49),Z6836,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3439,Z7768,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3758,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1075 u81 81),(R (R Z5580 u26 26) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2135 u97 97),(R Z6380 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2956 113),Z7117,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z392,Z4781,Z392,Z392⟩,⟨Z1389,Z5819,Z1389,Z1389⟩,⟨(R Z2289 u100 100),Z6560,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3120,Z7443,Z3120,Z3120⟩⟩,⟨⟨Z618,(R (R Z5138 u36 36) u100 100),Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6023,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),Z6688,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3258 127),(R Z7566 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5433 u36 36) u100 100),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u102 Z1966 102),Z6160,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2774 u38 38),Z6921,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z936,Z5506,Z936,Z936⟩,⟨Z2028,Z6276,Z2028,Z2028⟩,⟨(R u127 Z2847 127),Z6971,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3820,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,(R (R Z5715 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2170,Z6440,Z2170,Z2170⟩,⟨(R Z3017 u90 90),Z7296,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4825 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5864,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u110 Z2387 110),Z6600,(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨Z3177,(R Z7504 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z5212 u36 36) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6063,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2624 113),(R Z6765 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),Z7677,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),Z976,Z976⟩,⟨Z2066,Z6322,Z2066,Z2066⟩,⟨Z2885,Z6999,Z2885,Z2885⟩⟩,⟨⟨(R u15 Z318 15),Z3860,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u22 Z1196 22),(R (R Z5762 u36 36) u100 100),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2204,Z6487,Z2204,Z2204⟩,⟨Z3082,Z7340,Z3082,Z3082⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4865 u36 36) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1496,Z5958,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6631,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3215 110),(R Z7525 u88 88),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z727 15),Z5265,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1817 u97 97),Z6090,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2682,(R Z6800 u88 88),Z2682,Z2682⟩,⟨Z3352,Z7726,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1011 82),(R (R Z5560 u26 26) u90 90),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2109 u33 33),(R Z6362 u88 88),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u49 Z2921 49),(R Z7085 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z368,Z3885,Z368,Z368⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5778 u36 36) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2248,Z6536,Z2248,Z2248⟩,⟨Z3108,(R Z7406 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u12 Z576 12),Z5071,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5998,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),Z6667,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3242 63),(R Z7547 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5418 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1953 102),Z6128,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u49 Z2719 49),Z6876,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,Z7852,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3762,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1084 22),Z5604,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2140,(R Z6391 u88 88),Z2140,Z2140⟩,⟨Z2966,Z7125,Z2966,Z2966⟩⟩,⟨⟨Z401,Z4802,Z401,Z401⟩,⟨Z1394,Z5826,Z1394,Z1394⟩,⟨(R (R Z2293 u76 76) u100 100),Z6566,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3125 63),Z7482,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5146,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1617,Z6030,Z1617,Z1617⟩,⟨(R u113 Z2572 113),Z6707,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3263 127),Z7634,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5454 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z6168,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2790,Z6935,Z2790,Z2790⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u17 17),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2039,Z6290,Z2039,Z2039⟩,⟨Z2855,Z6977,Z2855,Z2855⟩⟩,⟨⟨(R u22 Z255 22),Z3829,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1179 u88 88),Z5737,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 Z2174 110),Z6455,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u63 Z3037 63),(R Z7309 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4836,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,Z5874,Z1452,Z1452⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6608,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R Z3198 u46 46),(R Z7509 u88 88),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z697 u46 46),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1765,Z6068,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6777,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3299 127),Z7685,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R (R Z5539 u26 26) u90 90),Z980,Z980⟩,⟨Z2076,Z6332,Z2076,Z2076⟩,⟨Z2896,Z7030,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z334 79),Z3866,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1202,(R (R Z5766 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2219,Z6495,Z2219,Z2219⟩,⟨Z3091,Z7346,Z3091,Z3091⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4885,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u22 Z1502 22),Z5972,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2478 u46 46),Z6642,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u110 Z3220 110),(R Z7530 u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5270 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1891,Z6095,Z1891,Z1891⟩,⟨Z2691,(R Z6805 u88 88),Z2691,Z2691⟩,⟨Z3380,Z7751,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z5566 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2119,(R Z6368 u88 88),Z2119,Z2119⟩,⟨(R u49 Z2932 49),(R Z7090 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z376,Z4757,Z376,Z376⟩,⟨Z1350,(R (R Z5782 u36 36) u100 100),Z1350,Z1350⟩,⟨(R u12 Z2255 12),Z6542,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3112,Z7423,Z3112,Z3112⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5103 u26 26) u90 90),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6004,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6678,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3249 127),(R Z7554 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5423 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6139,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u113 Z2733 113),(R Z6887 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3467⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3767,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u22 Z1091 22),(R (R Z5613 u36 36) u100 100),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2150,(R Z6396 u88 88),Z2150,Z2150⟩,⟨(R Z2989 u26 26),Z7132,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z405 u88 88),Z4811,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u12 Z1402 12),Z5843,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2318 u46 46),Z6574,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3136 63),(R Z7490 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5151 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1630,Z6040,Z1630,Z1630⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6712,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3267 63),Z7642,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5465 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1980,(R Z6240 u88 88),Z1980,Z1980⟩,⟨(R Z2801 u86 86),Z6944,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3641,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z951,(R (R Z5517 u26 26) u90 90),Z951,Z951⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6296 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2871,Z6982,Z2871,Z2871⟩⟩,⟨⟨(R u102 Z277 102),Z3842,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u22 Z1185 22),Z5741,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2178,Z6467,Z2178,Z2178⟩,⟨(R u127 Z3051 127),(R Z7314 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u12 Z460 12),Z4856,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1471,Z5915,Z1471,Z1471⟩,⟨Z2401,Z6618,Z2401,Z2401⟩,⟨(R Z3203 u46 46),(R Z7515 u88 88),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z709,(R (R Z5231 u26 26) u90 90),Z709,Z709⟩,⟨(R (R Z1787 u33 33) u36 36),Z6074,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2668 u36 36),Z6791,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3318,Z7694,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),Z990,Z990⟩,⟨Z2089,Z6348,Z2089,Z2089⟩,⟨Z2906,Z7057,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z343 79),Z3875,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5770 u36 36) u100 100),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2236,Z6512,Z2236,Z2236⟩,⟨Z3096,Z7352,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z550 79),Z4898,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z5982,Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z6647,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3225,(R Z7536 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5274 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6100,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2697 u100 100),Z6826,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3420,Z7761,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5571 u26 26) u90 90),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2130 u97 97),(R Z6374 u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2947 113),Z7108,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z380,(R (R Z4770 u26 26) u90 90),Z380,Z380⟩,⟨Z1369,(R (R Z5786 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2269,Z6548,Z2269,Z2269⟩,⟨Z3116,Z7435,Z3116,Z3116⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z5108 u26 26) u90 90),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6018,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6683,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),(R Z7559 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5428 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1962 102),Z6148,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2750,Z6899,Z2750,Z2750⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3774,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1100 22),(R (R Z5668 u36 36) u100 100),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z2159 u46 46),Z6410,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3002,Z7158,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4815 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u12 Z1414 12),Z5849,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z6582,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3151 127),(R Z7495 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5155 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1653 u88 88),(R Z6047 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2597 49),Z6719,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3271 63),Z7651,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z5471 u36 36) u100 100),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z2009,Z6250,Z2009,Z2009⟩,⟨(R u63 Z2821 63),(R Z6950 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5500,Z917,Z917⟩,⟨Z2024,Z6264,Z2024,Z2024⟩,⟨(R u127 Z2840 127),(R Z6956 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,(R (R Z5712 u36 36) u100 100),Z1154,Z1154⟩,⟨(R u110 Z2167 110),Z6430,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R Z3014 u90 90),Z7171,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4821 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5858,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6595,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3164 127),(R Z7501 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z676,Z5192,Z676,Z676⟩,⟨Z1712,Z6058,Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R Z6734 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3292 127),Z7670,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u81 81),(R (R Z5528 u26 26) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z2060 102),Z6312,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2882,Z6989,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u22 Z1193 22),Z5750,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2186,Z6482,Z2186,Z2186⟩,⟨(R u127 Z3063 127),Z7332,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4862 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1482,Z5954,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6624,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3212,(R Z7522 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u110 Z717 110),Z5245,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6082,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2673 u36 36),(R Z6797 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3327,Z7716,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3701,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1005,(R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100),Z1005,Z1005⟩,⟨(R Z2105 u33 33),(R Z6358 u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z2911 u88 88),(R Z7082 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z364,Z3881,Z364,Z364⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5775 u36 36) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2242,Z6532,Z2242,Z2242⟩,⟨Z3105,(R Z7400 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z562 u76 76),Z5062,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1529,Z5992,Z1529,Z1529⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6656,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3237 63),(R Z7543 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),Z5308,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1923 u97 97),(R Z6116 u88 88),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2706 49),Z6837,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3452,Z7830,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3759,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u22 Z1078 22),(R (R Z5581 u26 26) u90 90),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2136,(R Z6382 u88 88),Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z7118,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z394,Z4783,Z394,Z394⟩,⟨Z1390,Z5820,Z1390,Z1390⟩,⟨(R (R Z2290 u76 76) u100 100),Z6562,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3121,Z7445,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z619 15),Z5141,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6024,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),Z6702,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3259 127),Z7573,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5439,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6163,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨Z2781,Z6930,Z2781,Z2781⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3619,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z937,Z5507,Z937,Z937⟩,⟨Z2029,Z6284,Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6972,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,(R (R Z5716 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2171,Z6444,Z2171,Z2171⟩,⟨(R u63 Z3019 63),Z7305,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4827,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1445 u76 76),Z5865,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6603,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3182,(R Z7505 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R Z694 u46 46),Z5219,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6064,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2632 113),Z6767,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3296 127),Z7679,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,(R (R Z5535 u26 26) u90 90),Z977,Z977⟩,⟨(R u102 Z2070 102),Z6324,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2886,Z7007,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1197 22),(R (R Z5763 u36 36) u100 100),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2212,Z6488,Z2212,Z2212⟩,⟨Z3085,Z7341,Z3085,Z3085⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4866 u36 36) u100 100),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1497,Z5960,Z1497,Z1497⟩,⟨Z2454,Z6632,Z2454,Z2454⟩,⟨(R u110 Z3217 110),(R Z7526 u88 88),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z728 15),Z5266,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z6091,Z1871,Z1871⟩,⟨Z2684,(R Z6801 u88 88),Z2684,Z2684⟩,⟨Z3353,Z7730,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1012 82),(R (R Z5561 u26 26) u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2110,(R Z6363 u88 88),Z2110,Z2110⟩,⟨(R u49 Z2926 49),(R Z7086 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z369,Z3886,Z369,Z369⟩,⟨(R Z1287 u81 81),(R (R Z5779 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u12 Z2249 12),Z6538,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3109,(R Z7408 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u12 Z577 12),(R (R Z5088 u26 26) u90 90),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6000,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2530 113),Z6668,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3244 63),(R Z7549 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5419 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6131,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u113 Z2727 113),Z6877,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3763,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1085 22),Z5606,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2144,(R Z6393 u88 88),Z2144,Z2144⟩,⟨Z2976,Z7126,Z2976,Z2976⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4803 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1399,Z5828,Z1399,Z1399⟩,⟨(R (R Z2294 u76 76) u100 100),Z6567,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u63 Z3126 63),Z7486,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z631 15),Z5147,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1627,Z6031,Z1627,Z1627⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6708,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3264,Z7638,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z786 79),Z5460,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1973 102),Z6234,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u102 Z2791 102),Z6936,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z948,(R (R Z5514 u26 26) u90 90),Z948,Z948⟩,⟨Z2040,Z6291,Z2040,Z2040⟩,⟨Z2859,Z6979,Z2859,Z2859⟩⟩,⟨⟨(R u22 Z261 22),Z3830,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1180 u88 88),Z5738,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 Z2175 110),Z6456,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u127 Z3045 127),(R Z7310 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4846,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,Z5882,Z1465,Z1465⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6610,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R Z3200 u46 46),(R Z7510 u88 88),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z703,(R (R Z5228 u26 26) u90 90),Z703,Z703⟩,⟨Z1782,Z6070,Z1782,Z1782⟩,⟨(R u113 Z2636 113),(R Z6779 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3300 127),Z7687,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3686,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z987,(R (R Z5540 u26 26) u90 90),Z987,Z987⟩,⟨(R Z2081 u100 100),Z6338,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2897,Z7034,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z335 79),Z3868,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1207,(R (R Z5767 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2223,Z6504,Z2223,Z2223⟩,⟨Z3093,Z7348,Z3093,Z3093⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4886,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1503,(R Z5974 u88 88),Z1503,Z1503⟩,⟨Z2479,Z6643,Z2479,Z2479⟩,⟨Z3221,(R Z7532 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5271 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6096,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2694 u100 100),Z6818,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3392,Z7752,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3727,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),(R (R Z5567 u26 26) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2121,(R Z6370 u88 88),Z2121,Z2121⟩,⟨(R u113 Z2940 113),(R Z7092 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z377,(R (R Z4758 u36 36) u100 100),Z377,Z377⟩,⟨Z1363,(R (R Z5783 u36 36) u100 100),Z1363,Z1363⟩,⟨(R u12 Z2258 12),Z6543,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3113,Z7429,Z3113,Z3113⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5104 u26 26) u90 90),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6008,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2541,Z6679,Z2541,Z2541⟩,⟨(R u127 Z3250 127),(R Z7555 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5424 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6140,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u113 Z2739 113),Z6889,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3498⟩⟩,⟨⟨⟨Z194,Z3769,Z194,Z194⟩,⟨(R u22 Z1092 22),(R (R Z5614 u36 36) u100 100),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2151,(R Z6398 u88 88),Z2151,Z2151⟩,⟨(R Z2990 u26 26),Z7136,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z406,Z4812,Z406,Z406⟩,⟨(R u12 Z1404 12),Z5845,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2319 u46 46),Z6575,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3137 63),(R Z7491 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5152 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1631,Z6042,Z1631,Z1631⟩,⟨Z2594,Z6713,Z2594,Z2594⟩,⟨(R u63 Z3268 63),Z7646,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5466 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1984,Z6242,Z1984,Z1984⟩,⟨Z2806,(R Z6947 u88 88),Z2806,Z2806⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨(R Z964 u81 81),(R (R Z5518 u26 26) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6304,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2872,Z6983,Z2872,Z2872⟩⟩,⟨⟨Z284,Z3843,Z284,Z284⟩,⟨(R u22 Z1186 22),Z5743,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u110 Z2179 110),Z6468,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 Z3056 127),(R Z7315 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z472 12),Z4857,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1478,Z5918,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6619,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,(R Z7517 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z711,(R (R Z5232 u26 26) u90 90),Z711,Z711⟩,⟨(R (R Z1788 u33 33) u36 36),Z6075,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2669,(R Z6793 u88 88),Z2669,Z2669⟩,⟨Z3320,Z7695,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3692,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z998 82),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2095,(R Z6350 u88 88),Z2095,Z2095⟩,⟨(R Z2907 u88 88),(R Z7068 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3876,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5771 u36 36) u100 100),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2237,Z6514,Z2237,Z2237⟩,⟨Z3097,Z7381,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z551 79),Z4901,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1514 22),Z5984,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2510 49),Z6648,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),(R Z7537 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5275 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),Z6106,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2698 u100 100),Z6827,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3432,Z7762,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5573 u26 26) u90 90),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2131 u97 97),(R Z6375 u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2952 113),Z7112,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z383,Z4773,Z383,Z383⟩,⟨Z1371,(R (R Z5788 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2271,Z6551,Z2271,Z2271⟩,⟨Z3117,Z7437,Z3117,Z3117⟩⟩,⟨⟨(R u12 Z589 12),(R (R Z5111 u26 26) u90 90),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6019,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6684,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3254 127),(R Z7560 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5430 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1963 102),Z6150,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2753,Z6917,Z2753,Z2753⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3793,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,Z5693,Z1129,Z1129⟩,⟨(R u110 Z2163 110),Z6411,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3003,Z7162,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1425,Z5853,Z1425,Z1425⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6584,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u127 Z3152 127),(R Z7496 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5156 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1654 u88 88),(R Z6048 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2598 49),Z6720,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3272 63),Z7655,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z5491,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z2010,Z6252,Z2010,Z2010⟩,⟨(R u63 Z2826 63),(R Z6951 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5503,Z922,Z922⟩,⟨Z2025,Z6268,Z2025,Z2025⟩,⟨(R u127 Z2841 127),(R Z6957 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,(R (R Z5713 u36 36) u100 100),Z1155,Z1155⟩,⟨(R u110 Z2168 110),Z6432,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R Z3015 u90 90),Z7172,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4822 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1442 u90 90),Z5859,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u110 (R u102 Z2385 102) 110),Z6596,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u127 Z3165 127),(R Z7502 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z682,(R (R Z5208 u26 26) u90 90),Z682,Z682⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6060,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2622 113),Z6737,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3293 127),Z7671,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R (R Z5529 u26 26) u90 90),Z970,Z970⟩,⟨Z2064,Z6314,Z2064,Z2064⟩,⟨Z2883,Z6990,Z2883,Z2883⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u22 Z1194 22),Z5752,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2189,Z6484,Z2189,Z2189⟩,⟨Z3068,Z7334,Z3068,Z3068⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4863 u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1494,Z5955,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6627,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3213 110),(R Z7523 u88 88),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z718,(R (R Z5258 u36 36) u100 100),Z718,Z718⟩,⟨(R (R Z1814 u97 97) u100 100),Z6083,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2678,(R Z6798 u88 88),Z2678,Z2678⟩,⟨Z3328,Z7717,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1006,(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),Z1006,Z1006⟩,⟨(R Z2107 u33 33),(R Z6360 u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2912,(R Z7083 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z365,Z3882,Z365,Z365⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5776 u36 36) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2243,Z6534,Z2243,Z2243⟩,⟨Z3106,(R Z7401 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5063 u36 36) u100 100),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1530,Z5994,Z1530,Z1530⟩,⟨(R u113 Z2525 113),Z6663,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),(R Z7545 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),Z5310,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1951 102),Z6120,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2707 49),Z6864,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3455,Z7836,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z173,Z3760,Z173,Z173⟩,⟨(R u22 Z1079 22),(R (R Z5585 u26 26) u90 90),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2138,(R Z6384 u88 88),Z2138,Z2138⟩,⟨Z2961,Z7121,Z2961,Z2961⟩⟩,⟨⟨Z397,(R (R Z4799 u26 26) u90 90),Z397,Z397⟩,⟨Z1392,Z5821,Z1392,Z1392⟩,⟨(R Z2291 u76 76),Z6563,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3122,Z7451,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z620 15),Z5144,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6027,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z6703,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3260 127),Z7630,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z766 15),Z5442,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6164,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u102 Z2782 102),(R Z6932 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z939 u17 17),(R (R Z5509 u26 26) u90 90),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2030,Z6286,Z2030,Z2030⟩,⟨(R u127 Z2850 127),Z6973,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z5734,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2172,Z6447,Z2172,Z2172⟩,⟨(R u63 Z3024 63),(R Z7307 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4828 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5869,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z6604,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3188,(R Z7506 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z5222 u26 26) u90 90),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6066,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2633 113),Z6768,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3297 127),Z7680,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3670,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z978,(R (R Z5537 u26 26) u90 90),Z978,Z978⟩,⟨(R u102 Z2071 102),Z6328,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2888,Z7017,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z328 79),Z3863,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1198 22),(R (R Z5764 u36 36) u100 100),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2214,Z6491,Z2214,Z2214⟩,⟨Z3086,Z7343,Z3086,Z3086⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4867 u36 36) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1499,Z5968,Z1499,Z1499⟩,⟨(R Z2476 u46 46),Z6635,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3218,(R Z7528 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z730 15),Z5267,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1885,Z6092,Z1885,Z1885⟩,⟨Z2686,(R Z6803 u88 88),Z2686,Z2686⟩,⟨Z3357,Z7731,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,(R (R Z5562 u26 26) u90 90),Z1016,Z1016⟩,⟨Z2112,(R Z6364 u88 88),Z2112,Z2112⟩,⟨(R u49 Z2929 49),(R Z7088 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z372,Z4753,Z372,Z372⟩,⟨Z1341,(R (R Z5780 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u12 Z2252 12),Z6539,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3110,(R Z7409 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u12 Z579 12),Z5099,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1549 u90 90),Z6002,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2531 113),Z6671,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3247 63),(R Z7550 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5420 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1956 102),Z6132,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2731 113),Z6881,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3764,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1086 22),(R (R Z5609 u36 36) u100 100),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2145,(R Z6394 u88 88),Z2145,Z2145⟩,⟨Z2977,Z7127,Z2977,Z2977⟩⟩,⟨⟨(R Z403 u88 88),Z4809,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u12 Z1400 12),Z5839,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2295,Z6568,Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z7488,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5149 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1628,Z6032,Z1628,Z1628⟩,⟨(R u113 Z2575 113),Z6710,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3265 63),Z7640,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z787 79),Z5461,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z6236,Z1977,Z1977⟩,⟨(R u102 Z2793 102),Z6941,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z949,(R (R Z5515 u26 26) u90 90),Z949,Z949⟩,⟨Z2050,Z6292,Z2050,Z2050⟩,⟨Z2860,Z6980,Z2860,Z2860⟩⟩,⟨⟨(R Z269 u38 38),Z3831,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u22 Z1183 22),Z5739,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2176,Z6458,Z2176,Z2176⟩,⟨(R u127 Z3049 127),(R Z7311 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,(R (R Z4849 u36 36) u100 100),Z455,Z455⟩,⟨Z1468,Z5890,Z1468,Z1468⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6611,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R Z3201 u46 46),(R Z7511 u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z5229 u26 26) u90 90),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1783,Z6071,Z1783,Z1783⟩,⟨Z2647,Z6781,Z2647,Z2647⟩,⟨Z3316,Z7690,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,(R (R Z5541 u26 26) u90 90),Z988,Z988⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨Z2899,Z7036,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z340 79),Z3873,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,(R (R Z5768 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2224,Z6507,Z2224,Z2224⟩,⟨Z3094,Z7350,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z524 15),Z4891,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1504,(R Z5976 u88 88),Z1504,Z1504⟩,⟨(R u110 Z2491 110),Z6644,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u110 Z3222 110),(R Z7533 u88 88),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5272 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6098,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2695,Z6822,Z2695,Z2695⟩,⟨Z3395,Z7754,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,(R (R Z5568 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2122,(R Z6372 u88 88),Z2122,Z2122⟩,⟨(R u113 Z2943 113),(R Z7093 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z378,Z4765,Z378,Z378⟩,⟨Z1364,(R (R Z5784 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u12 Z2261 12),Z6544,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3114,Z7432,Z3114,Z3114⟩⟩,⟨⟨(R u12 Z586 12),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1553,Z6010,Z1553,Z1553⟩,⟨(R u49 Z2542 49),Z6680,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),(R Z7556 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5425 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1960 102),Z6143,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2744 113),Z6890,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3771,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u22 Z1096 22),(R (R Z5615 u36 36) u100 100),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2152,(R Z6399 u88 88),Z2152,Z2152⟩,⟨Z2992,Z7155,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4813 u26 26) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1411 12),Z5847,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u110 Z2326 110),Z6576,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3139 63),(R Z7493 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5153 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1644,Z6044,Z1644,Z1644⟩,⟨(R u49 Z2595 49),Z6716,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3269 63),Z7647,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5469 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2002,Z6244,Z2002,Z2002⟩,⟨(R u63 Z2814 63),(R Z6948 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z965 u81 81),(R (R Z5519 u26 26) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6306,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2875,Z6984,Z2875,Z2875⟩⟩,⟨⟨(R u102 Z286 102),Z3847,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1190,Z5744,Z1190,Z1190⟩,⟨(R u110 Z2180 110),Z6472,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u127 Z3057 127),(R Z7317 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4858,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1479,Z5934,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6620,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3209 110),(R Z7519 u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z714,Z5236,Z714,Z714⟩,⟨(R (R Z1789 u33 33) u36 36),Z6078,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R Z2670 u36 36),(R Z6794 u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3322,Z7696,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3694,Z88,Z88⟩,⟨(R u82 Z999 82),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2096,(R Z6352 u88 88),Z2096,Z2096⟩,⟨(R Z2908 u88 88),Z7070,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1273,(R (R Z5772 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2238,Z6522,Z2238,Z2238⟩,⟨Z3099,Z7391,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z555 79),Z4902,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1515 22),Z5988,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2514 49),Z6652,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3233 63),(R Z7538 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5276 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),Z6108,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2699 u100 100),Z6829,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3434,Z7766,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3741,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5577 u26 26) u90 90),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2133 u97 97),(R Z6376 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2953 113),Z7113,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z386,(R (R Z4774 u36 36) u100 100),Z386,Z386⟩,⟨Z1375,Z5817,Z1375,Z1375⟩,⟨Z2274,Z6552,Z2274,Z2274⟩,⟨Z3118,Z7441,Z3118,Z3118⟩⟩,⟨⟨(R u12 Z590 12),(R (R Z5112 u26 26) u90 90),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6020,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6686,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),(R Z7564 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5431,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6152,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u22 Z2762 22),(R Z6918 u88 88),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3794,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1130,(R (R Z5709 u36 36) u100 100),Z1130,Z1130⟩,⟨Z2164,Z6412,Z2164,Z2164⟩,⟨Z3005,Z7165,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4818 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1427,Z5855,Z1427,Z1427⟩,⟨(R u110 Z2380 110),Z6590,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3154 127),(R Z7498 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5177,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1655,Z6052,Z1655,Z1655⟩,⟨(R u49 Z2607 49),Z6721,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3273 63),Z7658,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z5495,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2015,Z6255,Z2015,Z2015⟩,⟨Z2829,(R Z6952 u88 88),Z2829,Z2829⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,Z5504,Z935,Z935⟩,⟨Z2027,Z6272,Z2027,Z2027⟩,⟨(R u127 Z2846 127),(R Z6958 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5714 u36 36) u100 100),Z1167,Z1167⟩,⟨(R u110 Z2169 110),Z6438,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R Z3016 u90 90),(R Z7293 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4823 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5860,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u110 Z2386 110),Z6599,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3166 127),(R Z7503 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,Z5211,Z688,Z688⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6062,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2623 113),Z6746,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3294 127),Z7673,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z975,(R (R Z5531 u26 26) u90 90),Z975,Z975⟩,⟨Z2065,Z6318,Z2065,Z2065⟩,⟨Z2884,Z6991,Z2884,Z2884⟩⟩,⟨⟨(R u15 Z315 15),Z3859,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u22 Z1195 22),(R (R Z5761 u36 36) u100 100),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2191,Z6486,Z2191,Z2191⟩,⟨Z3071,Z7338,Z3071,Z3071⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4864 u36 36) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1495,Z5956,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6628,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3214,(R Z7524 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z726 15),Z5264,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6084,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2680,(R Z6799 u88 88),Z2680,Z2680⟩,⟨Z3351,Z7724,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1010 82),(R (R Z5559 u26 26) u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2108 u33 33),(R Z6361 u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u49 Z2920 49),(R Z7084 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5777 u36 36) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u12 Z2246 12),Z6535,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3107,(R Z7404 u88 88),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z573 12),Z5070,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1542,Z5996,Z1542,Z1542⟩,⟨(R u113 Z2526 113),Z6664,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3239 63),(R Z7546 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z749 79),Z5311,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6124,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u49 Z2717 49),Z6867,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3456,Z7847,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z179,Z3761,Z179,Z179⟩,⟨(R u22 Z1080 22),(R (R Z5598 u36 36) u100 100),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2139,(R Z6390 u88 88),Z2139,Z2139⟩,⟨Z2965,Z7123,Z2965,Z2965⟩⟩,⟨⟨(R Z400 u88 88),Z4800,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1393,Z5824,Z1393,Z1393⟩,⟨(R (R Z2292 u76 76) u100 100),Z6564,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3123,Z7472,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z621 15),Z5145,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,Z6028,Z1606,Z1606⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6706,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3261 127),Z7633,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z767 15),Z5451,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1969 102),Z6167,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2787 102),Z6934,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u17 17),(R (R Z5510 u26 26) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2038,Z6288,Z2038,Z2038⟩,⟨(R u127 Z2852 127),Z6975,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3828,Z247,Z247⟩,⟨(R Z1177 u88 88),Z5735,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 Z2173 110),Z6454,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u63 Z3025 63),(R Z7308 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4835,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,Z5871,Z1447,Z1447⟩,⟨(R u110 Z2390 110),Z6607,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3195,(R Z7507 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z5224 u26 26) u90 90),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6067,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2634 113),Z6774,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3298 127),Z7681,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,(R (R Z5538 u26 26) u90 90),Z979,Z979⟩,⟨(R u102 Z2072 102),Z6330,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2891,Z7020,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z331 79),Z3864,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1199,(R (R Z5765 u36 36) u100 100),Z1199,Z1199⟩,⟨Z2217,Z6492,Z2217,Z2217⟩,⟨Z3087,Z7344,Z3087,Z3087⟩⟩,⟨⟨Z512,Z4880,Z512,Z512⟩,⟨Z1500,Z5970,Z1500,Z1500⟩,⟨(R Z2477 u46 46),Z6636,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u110 Z3219 110),(R Z7529 u88 88),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5269 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1886,Z6094,Z1886,Z1886⟩,⟨Z2688,(R Z6804 u88 88),Z2688,Z2688⟩,⟨Z3359,Z7732,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1021 u88 88),(R (R Z5565 u26 26) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2113,(R Z6366 u88 88),Z2113,Z2113⟩,⟨(R u49 Z2930 49),(R Z7089 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z374,(R (R Z4754 u26 26) u90 90),Z374,Z374⟩,⟨Z1343,(R (R Z5781 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2254,Z6540,Z2254,Z2254⟩,⟨Z3111,(R Z7410 u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5102 u26 26) u90 90),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1550 u86 86),Z6003,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2534 113),Z6672,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),(R Z7551 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1957 102),Z6136,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2732 113),Z6886,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3765,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 Z1090 22),(R (R Z5612 u36 36) u100 100),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2146,(R Z6395 u88 88),Z2146,Z2146⟩,⟨Z2986,Z7131,Z2986,Z2986⟩⟩,⟨⟨(R Z404 u88 88),Z4810,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1401,Z5840,Z1401,Z1401⟩,⟨Z2312,Z6571,Z2312,Z2312⟩,⟨(R u63 Z3128 63),(R Z7489 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5150 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,Z6038,Z1629,Z1629⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6711,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3266 63),Z7641,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z788 79),Z5462,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,(R Z6238 u88 88),Z1978,Z1978⟩,⟨(R u102 Z2796 102),Z6943,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,(R (R Z5516 u26 26) u90 90),Z950,Z950⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6294 u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2870,Z6981,Z2870,Z2870⟩⟩,⟨⟨Z275,Z3832,Z275,Z275⟩,⟨(R u22 Z1184 22),Z5740,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2177,Z6460,Z2177,Z2177⟩,⟨(R u127 Z3050 127),(R Z7313 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4855,Z459,Z459⟩,⟨Z1470,(R Z5898 u88 88),Z1470,Z1470⟩,⟨(R u110 Z2397 110),Z6612,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R Z3202 u46 46),(R Z7512 u88 88),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z705,(R (R Z5230 u26 26) u90 90),Z705,Z705⟩,⟨(R (R Z1786 u33 33) u36 36),Z6072,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2656,Z6782,Z2656,Z2656⟩,⟨Z3317,Z7692,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3690,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z989,(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),Z989,Z989⟩,⟨Z2084,Z6344,Z2084,Z2084⟩,⟨Z2902,(R Z7054 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z341 79),Z3874,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z5769 u36 36) u100 100),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2229,Z6510,Z2229,Z2229⟩,⟨Z3095,Z7351,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z531 15),Z4895,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1508 22),Z5980,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2505,Z6646,Z2505,Z2505⟩,⟨(R u110 Z3223 110),(R Z7534 u88 88),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5273 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6099,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2696 u100 100),Z6824,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3397,Z7758,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1064,(R (R Z5569 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2125,(R Z6373 u88 88),Z2125,Z2125⟩,⟨(R u113 Z2946 113),(R Z7094 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z379,Z4769,Z379,Z379⟩,⟨Z1366,(R (R Z5785 u36 36) u100 100),Z1366,Z1366⟩,⟨(R Z2263 u36 36),Z6547,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3115,Z7434,Z3115,Z3115⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z5107 u26 26) u90 90),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6012,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6682,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),(R Z7558 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5427 u26 26) u90 90),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6144,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u113 Z2745 113),Z6896,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3773,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 (R Z1097 u18 18) 22),(R (R Z5653 u36 36) u100 100),(R u22 (R Z1097 u18 18) 22),(R u22 (R Z1097 u18 18) 22)⟩,⟨Z2156,(R Z6400 u88 88),Z2156,Z2156⟩,⟨Z2994,Z7156,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4814 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u12 Z1413 12),Z5848,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2347,Z6580,Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R Z7494 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5154 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1645,(R Z6046 u88 88),Z1645,Z1645⟩,⟨(R u49 Z2596 49),(R Z6717 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3270 63),Z7650,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z5470 u36 36) u100 100),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2004,Z6248,Z2004,Z2004⟩,⟨(R u63 Z2815 63),(R Z6949 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u81 81),(R (R Z5520 u26 26) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z2058 102),Z6308,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2878,Z6985,Z2878,Z2878⟩⟩,⟨⟨(R u102 Z288 102),Z3848,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1191,Z5748,Z1191,Z1191⟩,⟨(R u110 Z2181 110),Z6474,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3061 127),(R Z7318 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,(R (R Z4860 u36 36) u100 100),Z492,Z492⟩,⟨Z1480,Z5935,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6622,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3210,(R Z7520 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z5237 u36 36) u100 100),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1808,Z6079,Z1808,Z1808⟩,⟨(R Z2671 u36 36),(R Z6795 u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3324,Z7703,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1000 82),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2102,(R Z6354 u88 88),Z2102,Z2102⟩,⟨(R Z2909 u88 88),Z7071,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z353,Z3879,Z353,Z353⟩,⟨Z1274,(R (R Z5773 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2240,Z6528,Z2240,Z2240⟩,⟨Z3100,(R Z7398 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z556 79),Z5058,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z5990,Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6654,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),(R Z7539 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z745 79),Z5295,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),Z6112,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2700,Z6832,Z2700,Z2700⟩,⟨Z3437,Z7767,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3756,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5578 u26 26) u90 90),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2134 u97 97),(R Z6378 u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u113 Z2955 113),Z7116,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z390,Z4780,Z390,Z390⟩,⟨Z1388,Z5818,Z1388,Z1388⟩,⟨Z2280,Z6558,Z2280,Z2280⟩,⟨Z3119,Z7442,Z3119,Z3119⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z5114 u26 26) u90 90),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6022,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),Z6687,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),(R Z7565 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5432,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6159,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u22 Z2768 22),Z6920,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3795,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1148,(R (R Z5710 u36 36) u100 100),Z1148,Z1148⟩,⟨Z2165,Z6416,Z2165,Z2165⟩,⟨Z3012,Z7166,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4819 u26 26) u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1429,Z5856,Z1429,Z1429⟩,⟨(R u110 Z2381 110),Z6592,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3162 127),(R Z7499 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5178,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1656 u88 88),Z6054,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2609 49),Z6726,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3274 63),Z7662,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5496,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2016,Z6256,Z2016,Z2016⟩,⟨(R u127 Z2834 127),(R Z6953 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30248 ok30248)
