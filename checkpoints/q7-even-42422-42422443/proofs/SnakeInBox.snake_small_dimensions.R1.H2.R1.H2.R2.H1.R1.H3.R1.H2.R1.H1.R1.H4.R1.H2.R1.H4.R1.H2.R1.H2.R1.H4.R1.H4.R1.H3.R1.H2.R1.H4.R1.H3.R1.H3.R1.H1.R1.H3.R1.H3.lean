import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s22979 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 589891) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 8265069192104676802624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 136354475983000) (lf 114358336585736) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249050861) (lf 127551134302268) (lf 17249050861) (lf 17249050861))) (node (node (lf 83572548509828) (lf 1080977171206242382) (lf 83572548509828) (lf 83572548509828)) (node (lf 1499191) (lf 909832137485139980) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 909804098328018956) (lf 1925351) (lf 1925351)) (lf 3326229)) (node (node (lf 10805715081) (lf 7600923333064909127704) (lf 10805715081) (lf 10805715081)) (node (lf 516143) (lf 122606687240230) (lf 516143) (lf 516143)) (node (lf 15906726091) (lf 801730897652367396) (lf 15906726091) (lf 15906726091)) (lf 3539279)) (node (node (lf 33537050976269) (lf 138550948364346) (lf 33537050976269) (lf 33537050976269)) (node (lf 59928551661581) (lf 111058459811914) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 828760191998033970) (lf 16577880243) (lf 16577880243)) (lf 10939924496))) (node (node (node (lf 1089541) (lf 16644595832) (lf 1089541) (lf 1089541)) (node (lf 129753781928076) (lf 1135030259721961544) (lf 129753781928076) (lf 129753781928076)) (node (lf 1794253) (lf 8560199052099731406856) (lf 1794253) (lf 1794253)) (node (lf 2056383) (lf 1062963874557165638) (lf 2056383) (lf 2056383))) (node (node (lf 7453250302387237781643) (lf 7084234350616960499728) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 105015708942356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693605) (lf 91267250044948) (lf 7315693605) (lf 7315693605)) (lf 3227941)) (node (node (lf 1677910035) (lf 112160655638556) (lf 1677910035) (lf 1677910035)) (node (lf 581699) (lf 891817741525762098) (lf 581699) (lf 581699)) (node (lf 13429788193594314358860) (lf 114360215633956) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3440993)) (node (node (lf 1564833) (lf 16912449608) (lf 1564833) (lf 1564833)) (node (lf 114912858300615) (lf 129750157590623) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880279) (lf 891810590539431986) (lf 16577880279) (lf 16577880279)) (lf 1116999919636250640))) (node (node (node (lf 1006706695) (lf 981891933365026870) (lf 1006706695) (lf 1006706695)) (node (lf 1974417) (lf 860277697908342792) (lf 1974417) (lf 1974417)) (node (lf 1826911) (lf 6789140486433576091660) (lf 1826911) (lf 1826911)) (lf 17249050873)) (node (node (lf 10537246853) (lf 138548129792016) (lf 10537246853) (lf 10537246853)) (node (lf 105565532897432) (lf 14965948436) (lf 105565532897432) (lf 105565532897432)) (node (lf 16577798375) (lf 114361557778452) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 1253401) (lf 1008892084880998428) (lf 1253401) (lf 1253401)) (node (lf 98531217821735768159698950) (lf 13960208444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 1044949473765949476) (lf 7449960527) (lf 7449960527)) (lf 3342701)) (node (node (lf 2214797329) (lf 136354475212896) (lf 2214797329) (lf 2214797329)) (node (lf 132505178595473) (lf 74774575480840) (lf 132505178595473) (lf 132505178595473)) (node (lf 13872528070710125199416) (lf 1062950674377506872) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1080971123154092056))) (node (node (node (lf 1122313) (lf 1116999922857476160) (lf 1122313) (lf 1122313)) (node (lf 4094058533) (lf 74774576095240) (lf 4094058533) (lf 4094058533)) (node (lf 2105569) (lf 8560117989505461846028) (lf 2105569) (lf 2105569)) (lf 3293443)) (node (node (lf 13892968591) (lf 102264782405656) (lf 13892968591) (lf 13892968591)) (node (lf 1126004372998078618) (lf 909817291058266148) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282196222757368004680) (lf 7785185300) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293509)) (node (node (lf 1946378259) (lf 105565330604086) (lf 1946378259) (lf 1946378259)) (node (lf 99739700883462732043010058) (lf 7785406532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723048) (lf 801734196724121642) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3187075)) (node (node (lf 303139) (lf 864793387868880954) (lf 303139) (lf 303139)) (node (lf 1761367) (lf 801715504489578504) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 108856349327420) (lf 16980599003) (lf 16980599003)) (lf 1080953531236483100)))) (node (node (node (node (lf 1138821) (lf 13826023502) (lf 1138821) (lf 1138821)) (node (lf 10994736874783047434250) (lf 8855446067257749012544) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 67626072694811) (lf 74774575808520) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056863) (lf 108859436351556) (lf 1056863) (lf 1056863))) (node (node (lf 2885804043) (lf 1080981571400237142) (lf 2885804043) (lf 2885804043)) (node (lf 93696104730989123407855638) (lf 1044912086343999500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 8707908114877520871436) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 7674566190327676371080) (lf 8855301930079440338968) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1564847) (lf 122606687518758) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 8560090981101837107236) (lf 16846250187) (lf 16846250187)) (lf 3277139)) (node (node (lf 10537361549) (lf 117660629778496) (lf 10537361549) (lf 10537361549)) (node (lf 15906480331) (lf 129756331606111) (lf 15906480331) (lf 15906480331)) (node (lf 13724936103172250681444) (lf 97861098766386) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 837759150552727568))) (node (node (node (lf 4630585349) (lf 107214061240366) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 8855446073854818779212) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16980336797) (lf 8707908112678497615880) (lf 16980336797) (lf 16980336797)) (node (lf 1958079) (lf 1044949476316086346) (lf 1958079) (lf 1958079))) (node (node (lf 81000833945388945089052676) (lf 7084252365015470014480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639543) (lf 6375833620) (lf 8120639543) (lf 8120639543)) (node (lf 15906709733) (lf 1044928579017981972) (lf 15906709733) (lf 15906709733)) (lf 3211559)) (node (node (lf 3691175955) (lf 138548935098396) (lf 3691175955) (lf 3691175955)) (node (lf 1663171) (lf 122607492825138) (lf 1663171) (lf 1663171)) (node (lf 15906726093) (lf 891802890871013412) (lf 15906726093) (lf 15906726093)) (lf 3539297)) (node (node (lf 1564827) (lf 131955086458956) (lf 1564827) (lf 1564827)) (node (lf 114912858267791) (lf 630578719186059272) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577650871) (lf 1062947376379822130) (lf 16577650871) (lf 16577650871)) (lf 10201096216))) (node (node (node (lf 4764917767) (lf 1135014320695902262) (lf 4764917767) (lf 4764917767)) (node (lf 3959873587) (lf 860280996443275272) (lf 3959873587) (lf 3959873587)) (node (lf 778319) (lf 8707601870102859120652) (lf 778319) (lf 778319)) (lf 17249018097)) (node (node (lf 1171471) (lf 918813493921644560) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780440) (lf 129757338238996) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16040911015) (lf 4563894292) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 10330320810210796666888) (lf 100067235512366) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 963883583311200390) (lf 127558314950716) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194287) (lf 1044925281288912932) (lf 16175194287) (lf 16175194287)) (lf 3441009)) (node (node (lf 6509830161) (lf 138555109113976) (lf 6509830161) (lf 6509830161)) (node (lf 132506252353681) (lf 738665110243147784) (lf 132506252353681) (lf 132506252353681)) (node (lf 17249018041) (lf 8707755016679445807160) (lf 17249018041) (lf 17249018041)) (lf 878297595318222876))) (node (node (node (lf 9739988966106397196292) (lf 113262784528456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7852154917) (lf 122604941901836) (lf 7852154917) (lf 7852154917)) (node (lf 15101206689) (lf 114358605021196) (lf 15101206689) (lf 15101206689)) (lf 3211529)) (node (node (lf 1224988445433233416) (lf 113259898847256) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35738222026781) (lf 1062954526426628132) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117024664621465828) (lf 1044946171204288532) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293511)) (node (node (lf 6107389979) (lf 117659958689846) (lf 6107389979) (lf 6107389979)) (node (lf 120410416455883) (lf 108858027163718) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194321) (lf 93463052255274) (lf 16175194321) (lf 16175194321)) (lf 3359103)) (node (node (lf 1368227) (lf 1008908577555415098) (lf 1368227) (lf 1368227)) (node (lf 14430036119) (lf 801715508247674888) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 129749620391996) (lf 16846250203) (lf 16846250203)) (lf 11678277678)))) (node (node (node (node (lf 1138823) (lf 14631329882) (lf 1138823) (lf 1138823)) (node (lf 1400997) (lf 963882476215304264) (lf 1400997) (lf 1400997)) (node (lf 16846119115) (lf 1044909887320522760) (lf 16846119115) (lf 16846119115)) (node (lf 115457138689183988937637950) (lf 127557308317764) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9597722763) (lf 1080987066810892384) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669491) (lf 76973599350796) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929278100447367282850) (lf 828752495148040212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 5570224147) (lf 8265060162915189489688) (lf 5570224147) (lf 5570224147)) (node (lf 96718788228421268288241696) (lf 891817740988891178) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 7305739405685070168100) (lf 1941613) (lf 1941613)) (lf 3490135)) (node (node (lf 270351) (lf 136352327729216) (lf 270351) (lf 270351)) (node (lf 130306155323533) (lf 12818743378) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147447) (lf 97864319991858) (lf 8121147447) (lf 8121147447)) (lf 927831143100301328))) (node (node (node (lf 2483200005) (lf 1008913530592428078) (lf 2483200005) (lf 2483200005)) (node (lf 11745419407) (lf 9298276037806919712880) (lf 11745419407) (lf 11745419407)) (node (lf 16980385997) (lf 828739301008375820) (lf 16980385997) (lf 16980385997)) (node (lf 8658067553) (lf 1062960570519355466) (lf 8658067553) (lf 8658067553))) (node (node (lf 9887797112474236461060) (lf 95667175669776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4362543129) (lf 14965833748) (lf 4362543129) (lf 4362543129)) (node (lf 1892455) (lf 97861098684436) (lf 1892455) (lf 1892455)) (lf 3162411)) (node (node (lf 10268893319) (lf 8855274910680699322396) (lf 10268893319) (lf 10268893319)) (node (lf 11953940561512599404548) (lf 1062954527768805432) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175177933) (lf 1062939679261229092) (lf 16175177933) (lf 16175177933)) (lf 3309923)) (node (node (lf 1826967) (lf 131955220676686) (lf 1826967) (lf 1826967)) (node (lf 8781650092566125297806) (lf 738665108095533064) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926621122665) (lf 114361557811256) (lf 70926621122665) (lf 70926621122665)) (lf 878304192119652376))) (node (node (node (lf 11208302727) (lf 1008913531397734458) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376620322978) (lf 122604673859592) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1827023) (lf 6789167508031340363788) (lf 1827023) (lf 1827023)) (lf 17248952513)) (node (node (lf 5301985295) (lf 1116971880478736400) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665754) (lf 1004393987374891044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266164902) (lf 127550328635412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473729)) (node (node (lf 10330428900450345582600) (lf 113261375242286) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 57729259987013) (lf 12818743356) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040714415) (lf 801732000922091558) (lf 16040714415) (lf 16040714415)) (lf 3539313)) (node (node (lf 12953329821) (lf 9298023799943902789678) (lf 12953329821) (lf 12953329821)) (node (lf 8855446076609906966672) (lf 738665113464373256) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8389615731) (lf 8707773031077955321912) (lf 8389615731) (lf 8389615731)) (lf 107212853280796))) (node (node (node (lf 9740205143287027277828) (lf 131954482479176) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7852236857) (lf 860280996711710732) (lf 7852236857) (lf 7852236857)) (node (lf 843843) (lf 891789696731480076) (lf 843843) (lf 843843)) (lf 3244301)) (node (node (lf 9731956877) (lf 136349643374616) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860061) (lf 122606553301028) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355549880550) (lf 129756331606036) (lf 136355549880550) (lf 136355549880550)) (lf 3195211)) (node (node (lf 14698127515) (lf 138550679928886) (lf 14698127515) (lf 14698127515)) (node (lf 8043708269824413548682) (lf 1062972120894373958) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177937) (lf 1062942977796046890) (lf 16175177937) (lf 16175177937)) (lf 3539327)) (node (node (lf 1315106069256880132) (lf 918839882200711232) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1761433) (lf 7453313342881852227592) (lf 1761433) (lf 1761433)) (node (lf 2072701) (lf 114362765885500) (lf 2072701) (lf 2072701)) (lf 12483584058)))) (node (node (node (node (lf 1204363) (lf 16107724912) (lf 1204363) (lf 1204363)) (node (lf 1351821) (lf 1135019264605519944) (lf 1351821) (lf 1351821)) (node (lf 1843419) (lf 936857583271591944) (lf 1843419) (lf 1843419)) (node (lf 2105535) (lf 127551134302276) (lf 2105535) (lf 2105535))) (node (node (lf 13624270987) (lf 1117024662070427760) (lf 13624270987) (lf 13624270987)) (node (lf 7010591510958326464662) (lf 105014500835348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258181) (lf 114360215437332) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 1677893651) (lf 100066027552796) (lf 1677893651) (lf 1677893651)) (node (lf 17248559289) (lf 93466273767466) (lf 17248559289) (lf 17248559289)) (node (lf 13429788193594314408036) (lf 8707691955289546227748) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490139)) (node (node (lf 86441664369572614215221262) (lf 14630469704) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 43435743043599) (lf 127556167565416) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130803) (lf 97862038356018) (lf 16712130803) (lf 16712130803)) (lf 1008895936393117712))) (node (node (node (lf 11074084997) (lf 107214598111286) (lf 11074084997) (lf 11074084997)) (node (lf 1974447) (lf 630578720997998600) (lf 1974447) (lf 1974447)) (node (lf 1679517) (lf 114358604693516) (lf 1679517) (lf 1679517)) (node (lf 8658034753) (lf 129756331671660) (lf 8658034753) (lf 8658034753))) (node (node (lf 86321394720901) (lf 112159850332176) (lf 86321394720901) (lf 86321394720901)) (node (lf 106115288719513) (lf 122609103093780) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047274535) (lf 97864319909908) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 12282159239) (lf 8265006121918684200988) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768226848834) (lf 108864469516348) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9298240007368016167116) (lf 891802893958037540) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309929)) (node (node (lf 2214830105) (lf 136353804124246) (lf 2214830105) (lf 2214830105)) (node (lf 132505178595533) (lf 74771354255368) (lf 132505178595533) (lf 132505178595533)) (node (lf 113643749955258445950943288) (lf 891813885987291192) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 963859940656201752))) (node (node (node (lf 11208417415) (lf 107215269199936) (lf 11208417415) (lf 11208417415)) (node (lf 4094107699) (lf 1044909887320743944) (lf 4094107699) (lf 4094107699)) (node (lf 1585337444088922144) (lf 828739301813977100) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3187075)) (node (node (lf 11745222795) (lf 7084252369413516525592) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109979) (lf 122606552842276) (lf 138001260109979) (lf 138001260109979)) (node (lf 62129454227529) (lf 111055641018388) (lf 62129454227529) (lf 62129454227529)) (lf 3178821)) (node (node (lf 12416458905) (lf 131953073193006) (lf 12416458905) (lf 12416458905)) (node (lf 1477237857281687620) (lf 13959422020) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 70926084186217) (lf 114360349851686) (lf 70926084186217) (lf 70926084186217)) (lf 3424633)) (node (node (lf 12953329809) (lf 9298023804341949300790) (lf 12953329809) (lf 12953329809)) (node (lf 63227757748243) (lf 765686708007419912) (lf 63227757748243) (lf 63227757748243)) (node (lf 8255332443) (lf 1044936275599704120) (lf 8255332443) (lf 8255332443)) (lf 963877533110681628))) (node (node (node (lf 684626317392527492) (lf 1008918477656555596) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4093943829) (lf 122604942229516) (lf 4093943829) (lf 4093943829)) (node (lf 1925349) (lf 936857583540027404) (lf 1925349) (lf 1925349)) (lf 3440913)) (node (node (lf 114908697043081) (lf 7084369463003828371480) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107741) (lf 122606687060006) (lf 8389107741) (lf 8389107741)) (node (lf 8255266891) (lf 129750157590548) (lf 8255266891) (lf 8255266891)) (lf 3359055)) (node (node (lf 14698111115) (lf 119859250413626) (lf 14698111115) (lf 14698111115)) (node (lf 1679437) (lf 111057050419274) (lf 1679437) (lf 1679437)) (node (lf 9445818464107210014928) (lf 936857585553293354) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 136352529055779)) (node (node (lf 10847144912192639614982) (lf 1135012667535720512) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 2040033) (lf 828737106011947016) (lf 2040033) (lf 2040033)) (node (lf 14020102025499227619436) (lf 129756331606076) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 12885450816))))) (node (node (node (node (node (lf 90119) (lf 1597512) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 9298086860234290741312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1794139) (lf 74772294107144) (lf 1794139) (lf 1794139)) (node (lf 140754468946156) (lf 129750157590588) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1138699) (lf 1117005970372755534) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 909804096918732812) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 1044949472155336716) (lf 1990887) (lf 1990887)) (lf 3424537)) (node (node (lf 114909770817673) (lf 7896071238244798824472) (lf 114909770817673) (lf 114909770817673)) (node (lf 1581247) (lf 1062972118746890278) (lf 1581247) (lf 1581247)) (node (lf 15906726059) (lf 801730898189238308) (lf 15906726059) (lf 15906726059)) (lf 3162451)) (node (node (lf 10478020867438799962132) (lf 12885491776) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14027432139) (lf 122609103437898) (lf 14027432139) (lf 14027432139)) (node (lf 16846315699) (lf 828760192534904882) (lf 16846315699) (lf 16846315699)) (lf 13087408144))) (node (node (node (lf 872488965) (lf 16912769148) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1117024657037197384) (lf 1433647) (lf 1433647)) (node (lf 2072795) (lf 1044949471886901256) (lf 2072795) (lf 2072795)) (node (lf 2023663) (lf 114362497794118) (lf 2023663) (lf 2023663))) (node (node (lf 1155085) (lf 684626313029550096) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 122607894986772) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 828755793682972692) (lf 7852564549) (lf 7852564549)) (lf 3309861)) (node (node (lf 1677910023) (lf 123155772080156) (lf 1677910023) (lf 1677910023)) (node (lf 614467) (lf 1004411580500721714) (lf 614467) (lf 614467)) (node (lf 139104396091627) (lf 1044925280483246116) (lf 139104396091627) (lf 139104396091627)) (lf 3473761)) (node (node (lf 1826977) (lf 113263388508236) (lf 1826977) (lf 1826977)) (node (lf 131405666967755) (lf 129757338304620) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880247) (lf 114361155616818) (lf 16577880247) (lf 16577880247)) (lf 878287699444989976))) (node (node (node (lf 1543577607) (lf 1008913531129298998) (lf 1543577607) (lf 1543577607)) (node (lf 16174817425) (lf 738665112055087112) (lf 16174817425) (lf 16174817425)) (node (lf 794719) (lf 738667309266403340) (lf 794719) (lf 794719)) (lf 17249050865)) (node (node (lf 13758472325) (lf 783705504831881232) (lf 13758472325) (lf 13758472325)) (node (lf 136352328261814) (lf 127556167467028) (lf 136352328261814) (lf 136352328261814)) (node (lf 15638257863) (lf 1044936275599491092) (lf 15638257863) (lf 15638257863)) (lf 3506487)) (node (node (lf 13745439023113) (lf 1116978477548503068) (lf 13745439023113) (lf 13745439023113)) (node (lf 127008023109831) (lf 13959422012) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 1062963872275464228) (lf 7449731119) (lf 7449731119)) (lf 3285391)) (node (node (lf 4362346521) (lf 138553498501216) (lf 4362346521) (lf 4362346521)) (node (lf 132506252353741) (lf 6567779555349635563528) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712130793) (lf 101162854940728) (lf 16712130793) (lf 16712130793)) (lf 1116999920173121560))) (node (node (node (lf 13745036271623) (lf 1135012670153392192) (lf 13745036271623) (lf 13745036271623)) (node (lf 4094058517) (lf 122604674252808) (lf 4094058517) (lf 4094058517)) (node (lf 1843361) (lf 8707691942095406694412) (lf 1843361) (lf 1843361)) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 105563317338136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004372998013082) (lf 114362028425252) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13282196226605860028488) (lf 114362497417236) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3342661)) (node (node (lf 3959660571) (lf 12214403126) (lf 3959660571) (lf 3959660571)) (node (lf 99740291179273090748661770) (lf 14966227012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200706664) (lf 801734199945347114) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3219847)) (node (node (lf 319523) (lf 7527136375461634375738) (lf 319523) (lf 319523)) (node (lf 65426781003799) (lf 801715505026449416) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980598971) (lf 111055641018428) (lf 16980598971) (lf 16980598971)) (lf 1080971123422527516)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (node (lf 10994736881380117200906) (lf 9298167925027583557696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 67626072629275) (lf 891787497708224520) (lf 67626072629275) (lf 67626072629275)) (node (lf 1007735) (lf 114362765885508) (lf 1007735) (lf 1007735))) (node (node (lf 5033287691) (lf 1117010368419266646) (lf 5033287691) (lf 5033287691)) (node (lf 93696104730989123407757334) (lf 1062954524816015372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925315) (lf 1044912087149379596) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 1204243) (lf 9150449835259330035736) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 860288695306485802) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 801730901410463780) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 10805813389) (lf 119859653066816) (lf 10805813389) (lf 10805813389)) (node (lf 13758980237) (lf 13960208500) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 114361155158066) (lf 2023543) (lf 2023543)) (lf 864780748316999696))) (node (node (node (lf 1409392645) (lf 918841538044854318) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 9150593979034708475980) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843405) (lf 1044909888126124040) (lf 1843405) (lf 1843405)) (node (lf 9445859000902036996286) (lf 1062963874825601098) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9887797105876965343236) (lf 702640711539064848) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737953558553) (lf 14965768212) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638241445) (lf 93466273333268) (lf 15638241445) (lf 15638241445)) (lf 3227943)) (node (node (lf 5838659603) (lf 7084333436405832597532) (lf 5838659603) (lf 5838659603)) (node (lf 11953940561512800755778) (lf 1004411580903374904) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 139104396091621) (lf 909817289648930852) (lf 139104396091621) (lf 139104396091621)) (lf 3162467)) (node (node (lf 1826971) (lf 136353133035596) (lf 1826971) (lf 1826971)) (node (lf 131405532717255) (lf 7305541231908302716936) (lf 131405532717255) (lf 131405532717255)) (node (lf 2039929) (lf 101159633649720) (lf 2039929) (lf 2039929)) (lf 13087473688))) (node (node (node (lf 4765048839) (lf 864793393975787578) (lf 4765048839) (lf 4765048839)) (node (lf 7717969971) (lf 860288693024784392) (lf 7717969971) (lf 7717969971)) (node (lf 1843423) (lf 6789149493632830849036) (lf 1843423) (lf 1843423)) (lf 17249018081)) (node (node (lf 3154255887) (lf 927820693310603280) (lf 3154255887) (lf 3154255887)) (node (lf 136352328261784) (lf 12818743316) (lf 136352328261784) (lf 136352328261784)) (node (lf 16577781959) (lf 108856349261844) (lf 16577781959) (lf 16577781959)) (lf 3375425)) (node (node (lf 10330428900450345598996) (lf 105564793733166) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1035941177349128326) (lf 129755190755388) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943823) (lf 765703200144965670) (lf 16040943823) (lf 16040943823)) (lf 3457393)) (node (node (lf 6510092321) (lf 7084387489496965791790) (lf 6510092321) (lf 6510092321)) (node (lf 1080987069898670284) (lf 7305649318299359805448) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712016057) (lf 891813889074315320) (lf 16712016057) (lf 16712016057)) (lf 878301993364799516))) (node (node (node (lf 79791760533807327459983364) (lf 117660831105096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7852154901) (lf 738667311078342668) (lf 7852154901) (lf 7852154901)) (node (lf 843877) (lf 1044912086343712780) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 1224996691971784716) (lf 117657945423896) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 68723839311931) (lf 1062939679261450276) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117024664621465828) (lf 1062960569982205972) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342663)) (node (node (lf 10537361555) (lf 123157516910646) (lf 10537361555) (lf 10537361555)) (node (lf 113813212455051) (lf 122608834723910) (lf 113813212455051) (lf 113813212455051)) (node (lf 132507057856721) (lf 891806189405831210) (lf 132507057856721) (lf 132507057856721)) (lf 3383707)) (node (node (lf 1400995) (lf 1135009369000837178) (lf 1400995) (lf 1400995)) (node (lf 1108007568553853078) (lf 828737102253850632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 7785185340) (lf 16846250171) (lf 16846250171)) (lf 13087653934)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (node (lf 1400973) (lf 981896874993221704) (lf 1400973) (lf 1400973)) (node (lf 14698504347) (lf 1062924286098440200) (lf 14698504347) (lf 14698504347)) (node (lf 2105595) (lf 129756331606084) (lf 2105595) (lf 2105595))) (node (node (lf 10403029131) (lf 1080987068958376032) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669479) (lf 122604942688268) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 90163980304404) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 12013723795) (lf 8265069170114444247064) (lf 12013723795) (lf 12013723795)) (node (lf 11806492703664705601568) (lf 1044940128319766570) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68727060930667) (lf 7453313358275015016484) (lf 68727060930667) (lf 68727060930667)) (lf 3539287)) (node (node (lf 221207) (lf 138551351017536) (lf 221207) (lf 221207)) (node (lf 15906480269) (lf 14966227026) (lf 15906480269) (lf 15906480269)) (node (lf 7986896983) (lf 891810587452407858) (lf 7986896983) (lf 7986896983)) (lf 927848735286345744))) (node (node (node (lf 4630683653) (lf 1116999921649516590) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 14965792788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101173917) (lf 76969840640012) (lf 15101173917) (lf 15101173917)) (node (lf 8658067521) (lf 127557308317778) (lf 8658067521) (lf 8658067521))) (node (node (lf 9731940491) (lf 100065222246416) (lf 9731940491) (lf 9731940491)) (node (lf 8120705081) (lf 108858027065364) (lf 8120705081) (lf 8120705081)) (node (lf 7449944167) (lf 891810587452260372) (lf 7449944167) (lf 7449944167)) (lf 3244331)) (node (node (lf 12282175639) (lf 9297996768450533867548) (lf 12282175639) (lf 12282175639)) (node (lf 1630279) (lf 12818350140) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 90167738662948) (lf 16980484325) (lf 16980484325)) (lf 3342691)) (node (node (lf 1564815) (lf 136353267253326) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125265038) (lf 801715503818244104) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926621122617) (lf 1044936275599523896) (lf 70926621122617) (lf 70926621122617)) (lf 878307490654584856))) (node (node (node (lf 13355786375) (lf 1080966176089964602) (lf 13355786375) (lf 13355786375)) (node (lf 1089971177395601554) (lf 1004411577682149384) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843297) (lf 8560090967907697573900) (lf 1843297) (lf 1843297)) (lf 17248821441)) (node (node (lf 9731956875) (lf 1134986279256653840) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558541550600218) (lf 860285396368900132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1908841) (lf 129749620326420) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 10268893321) (lf 117659421818926) (lf 10268893321) (lf 10268893321)) (node (lf 40136939708425) (lf 7785406524) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855513644349823500462) (lf 828753594928267302) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173)) (node (node (lf 10805780625) (lf 1008901980485648430) (lf 10805780625) (lf 10805780625)) (node (lf 1080987069898670224) (lf 747672308961034248) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8389615723) (lf 1044949475108126776) (lf 8389615723) (lf 8389615723)) (lf 918841536836894748))) (node (node (node (lf 84122371432583) (lf 136352529055816) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825508373) (lf 860285394758287372) (lf 3825508373) (lf 3825508373)) (node (lf 843811) (lf 114358605086732) (lf 843811) (lf 843811)) (lf 3293453)) (node (node (lf 9731956873) (lf 138548666662936) (lf 9731956873) (lf 9731956873)) (node (lf 4362575901) (lf 860285396503117862) (lf 4362575901) (lf 4362575901)) (node (lf 136355549880548) (lf 13959594004) (lf 136355549880548) (lf 136355549880548)) (lf 3244363)) (node (node (lf 12550627475) (lf 105565599039546) (lf 12550627475) (lf 12550627475)) (node (lf 8634004080183119200394) (lf 108864469893190) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17248952553) (lf 891806189405896746) (lf 17248952553) (lf 17248952553)) (lf 1335363)) (node (node (lf 125355399856260) (lf 1008911876090298432) (lf 125355399856260) (lf 125355399856260)) (node (lf 16711950551) (lf 936849886690082824) (lf 16711950551) (lf 16711950551)) (node (lf 68727732084797) (lf 1044946171204288572) (lf 68727732084797) (lf 68727732084797)) (lf 13087752250)))) (node (node (node (node (lf 1335435) (lf 16643981347) (lf 1335435) (lf 1335435)) (node (lf 1941669) (lf 1008919572671742024) (lf 1941669) (lf 1941669)) (node (lf 15101288653) (lf 8707754990291166740488) (lf 15101288653) (lf 15101288653)) (node (lf 2056439) (lf 129750157590596) (lf 2056439) (lf 2056439))) (node (node (lf 11476885643) (lf 1135039058432458864) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925158) (lf 122606686879764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 1044925280483049492) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 1946361877) (lf 102265050841116) (lf 1946361877) (lf 1946361877)) (node (lf 1153027620231119008) (lf 122606955954218) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429734148749317144652) (lf 828752499174735908) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3318163)) (node (node (lf 1319067) (lf 15033172040) (lf 1319067) (lf 1319067)) (node (lf 12322848423038629232654) (lf 127551134302303) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712130791) (lf 1044932977064706098) (lf 16712130791) (lf 16712130791)) (lf 1008913528579162128))) (node (node (node (lf 11074117765) (lf 918841538581725238) (lf 11074117765) (lf 11074117765)) (node (lf 16174669969) (lf 105012487421960) (lf 16174669969) (lf 16174669969)) (node (lf 2072733) (lf 1044912086343385100) (lf 2072733) (lf 2072733)) (node (lf 8657969249) (lf 1062977063193772136) (lf 8657969249) (lf 8657969249))) (node (node (lf 9731940485) (lf 123154966773776) (lf 9731940485) (lf 9731940485)) (node (lf 136902151184567) (lf 13960208404) (lf 136902151184567) (lf 136902151184567)) (node (lf 7986798631) (lf 101159096746004) (lf 7986798631) (lf 7986798631)) (lf 3506479)) (node (node (lf 14429642887) (lf 8855301932278463594524) (lf 14429642887) (lf 14429642887)) (node (lf 98530627489893313900199942) (lf 108858027065404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 936859784173928484) (lf 1957999) (lf 1957999)) (lf 3178861)) (node (node (lf 2214830097) (lf 131956025983066) (lf 2214830097) (lf 2214830097)) (node (lf 114912858316945) (lf 891787497707831304) (lf 114912858316945) (lf 114912858316945)) (node (lf 13872528070710259515448) (lf 909828284765208632) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 963877532842246168))) (node (node (node (lf 13355901063) (lf 1008911880586788928) (lf 13355901063) (lf 13355901063)) (node (lf 3825623077) (lf 1062954524547579912) (lf 3825623077) (lf 3825623077)) (node (lf 1585337444088922144) (lf 7305739392490930634764) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3219847)) (node (node (lf 13892706443) (lf 8264843990133075312664) (lf 13892706443) (lf 13892706443)) (node (lf 138001260044443) (lf 105014366863396) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642313) (lf 13959200788) (lf 66528037642313) (lf 66528037642313)) (lf 3195205)) (node (node (lf 12416393353) (lf 136351119769646) (lf 12416393353) (lf 12416393353)) (node (lf 1663051) (lf 127556167467076) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 1044926379994873894) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3449251)) (node (node (lf 15100813457) (lf 963870381587365942) (lf 15100813457) (lf 15100813457)) (node (lf 12470512453668972421186) (lf 7305676339897124077576) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255135803) (lf 8707908139066776682552) (lf 8255135803) (lf 8255135803)) (lf 981891931620196380))) (node (node (node (lf 79174032212100) (lf 1008918479804039244) (lf 79174032212100) (lf 79174032212100)) (node (lf 7852236837) (lf 76972189843468) (lf 7852236837) (lf 7852236837)) (node (lf 1990885) (lf 8560181039900245147660) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 10805715085) (lf 8264961083723387158552) (lf 10805715085) (lf 10805715085)) (node (lf 532543) (lf 122606687125542) (lf 532543) (lf 532543)) (node (lf 7181262891) (lf 936839992964333604) (lf 7181262891) (lf 7181262891)) (lf 3440975)) (node (node (lf 14698373275) (lf 123157785346106) (lf 14698373275) (lf 14698373275)) (node (lf 59928551710789) (lf 1062960575552520266) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 8560181056392919564330) (lf 1990771) (lf 1990771)) (lf 878285499884830736)) (node (node (lf 819750800901554310) (lf 8855355995265201438784) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1843353) (lf 74771354583048) (lf 1843353) (lf 1843353)) (node (lf 14020102025499227619388) (lf 13959594044) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 13087801408))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13691543628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8265105220901695832128) (lf 1400875) (lf 1400875)) (node (lf 67626072694859) (lf 1044909887320457224) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056887) (lf 114362497417284) (lf 1056887) (lf 1056887))) (node (node (lf 2885787659) (lf 981902379597906006) (lf 2885787659) (lf 2885787659)) (node (lf 31339772698647) (lf 114358605307916) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892547) (lf 1062963870664851468) (lf 1892547) (lf 1892547)) (lf 3473689)) (node (node (lf 14026940553) (lf 8043645190834743672856) (lf 14026940553) (lf 14026940553)) (node (lf 1564859) (lf 105014501474342) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 7305712384087305895972) (lf 16040943819) (lf 16040943819)) (lf 3195219)) (node (node (lf 10478020867438799962124) (lf 112163071557696) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 130306155323595) (lf 13959422034) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727597867123) (lf 8560118010396182773810) (lf 68727597867123) (lf 68727597867123)) (lf 878297594512916496))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 1135043453861691464) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794205) (lf 1062963870396416008) (lf 1794205) (lf 1794205)) (node (lf 2023647) (lf 8707908146763358076998) (lf 2023647) (lf 2023647))) (node (node (lf 15944059559947) (lf 8264825971336519286800) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362543159) (lf 4228349972) (lf 4362543159) (lf 4362543159)) (node (lf 7852564517) (lf 93462515236884) (lf 7852564517) (lf 7852564517)) (lf 3326245)) (node (node (lf 3691192343) (lf 131951865233436) (lf 3691192343) (lf 3691192343)) (node (lf 680003) (lf 1044940128856637490) (lf 680003) (lf 680003)) (node (lf 16175177963) (lf 1062939679261163556) (lf 16175177963) (lf 16175177963)) (lf 3490145)) (node (node (lf 1269911) (lf 117661435084876) (lf 1269911) (lf 1269911)) (node (lf 114912858300559) (lf 6789032397843495747592) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577781975) (lf 8707908135768241799218) (lf 16577781975) (lf 16577781975)) (lf 10200834072))) (node (node (node (lf 2617319431) (lf 1080971125167358006) (lf 2617319431) (lf 2617319431)) (node (lf 131954281660560) (lf 747672311309844488) (lf 131954281660560) (lf 131954281660560)) (node (lf 778331) (lf 7453223273088327909388) (lf 778331) (lf 778331)) (lf 17249050849)) (node (node (lf 13758603405) (lf 837748700360425488) (lf 13758603405) (lf 13758603405)) (node (lf 1116998273120780440) (lf 127558314950676) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15638257831) (lf 1062950674377408532) (lf 15638257831) (lf 15638257831)) (lf 3522871)) (node (node (lf 18143619751945) (lf 1134992876326420508) (lf 18143619751945) (lf 18143619751945)) (node (lf 118211393151111) (lf 14965948476) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 114360216092708) (lf 16175194347) (lf 16175194347)) (lf 3375473)) (node (node (lf 6509830169) (lf 136355548954736) (lf 6509830169) (lf 6509830169)) (node (lf 123709085556881) (lf 6789140484234552836104) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130745) (lf 936857586492817464) (lf 16712130745) (lf 16712130745)) (lf 10940022812))) (node (node (node (lf 13745036271621) (lf 112155286896675) (lf 13745036271621) (lf 13745036271621)) (node (lf 7852236851) (lf 105012755857420) (lf 7852236851) (lf 7852236851)) (node (lf 17248821457) (lf 76970377838604) (lf 17248821457) (lf 17248821457)) (lf 3350935)) (node (node (lf 1187857) (lf 10201137176) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 114360215920676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136905372803303) (lf 1044943972181000212) (lf 136905372803303) (lf 136905372803303)) (lf 3162439)) (node (node (lf 6107144219) (lf 112162400469046) (lf 6107144219) (lf 6107144219)) (node (lf 99740291233316286277107722) (lf 1004413780866187334) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507192107241) (lf 828755794488393770) (lf 132507192107241) (lf 132507192107241)) (lf 3391869)) (node (node (lf 352291) (lf 8265006138411358617658) (lf 352291) (lf 352291)) (node (lf 12618104422856248672278) (lf 7305712368694143107080) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 13959200828) (lf 16846315739) (lf 16846315739)) (lf 1116999920441557020)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (node (lf 12550791339) (lf 9298239982621621616704) (lf 12550791339) (lf 12550791339)) (node (lf 12765696389844703002650) (lf 909801896486141960) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007727) (lf 1044946171204288580) (lf 1007727) (lf 1007727))) (node (node (lf 2885902347) (lf 1008926176385433690) (lf 2885902347) (lf 2885902347)) (node (lf 101717107957927) (lf 1062926485121916940) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925283) (lf 1062926485658894348) (lf 1925283) (lf 1925283)) (lf 3473693)) (node (node (lf 3422724115) (lf 9298023787849274884120) (lf 3422724115) (lf 3422724115)) (node (lf 11806208975238779568160) (lf 105014769451050) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15772246187) (lf 828752495416639524) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 87971467575436) (lf 123158187999296) (lf 87971467575436) (lf 87971467575436)) (node (lf 15906513101) (lf 13959594079) (lf 15906513101) (lf 15906513101)) (node (lf 8121147507) (lf 1044932977064640562) (lf 8121147507) (lf 8121147507)) (lf 107212047974416))) (node (node (node (lf 2483134469) (lf 927848737299611694) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 9150666047623862812768) (lf 11745452199) (lf 11745452199)) (node (lf 2072801) (lf 1062924286635638792) (lf 2072801) (lf 2072801)) (node (lf 8658067577) (lf 114362766229578) (lf 8658067577) (lf 8658067577))) (node (node (lf 9887797112474236461066) (lf 7600761199080276983824) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 66524816023607) (lf 12818350100) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906676901) (lf 828760191729549332) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 5838921751) (lf 837755297430192156) (lf 5838921751) (lf 5838921751)) (node (lf 97926681079912863791333380) (lf 114362028589112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177957) (lf 114360215699492) (lf 16175177957) (lf 16175177957)) (lf 3195235)) (node (node (lf 1237135) (lf 138552156323916) (lf 1237135) (lf 1237135)) (node (lf 8781650092566125297862) (lf 936825697433911304) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528440393833) (lf 891813885987225656) (lf 66528440393833) (lf 66528440393833)) (lf 878297595049787416))) (node (node (node (lf 9597689991) (lf 963877535123947578) (lf 9597689991) (lf 9597689991)) (node (lf 102816619585683) (lf 105012487749640) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827035) (lf 747674507984289804) (lf 1827035) (lf 1827035)) (lf 17249018049)) (node (node (lf 5301739535) (lf 981863889644355600) (lf 5301739535) (lf 5301739535)) (node (lf 1531963) (lf 14966226964) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 111055640952852) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 10330428896601853558792) (lf 11677532206) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1035945575395639430) (lf 129749620613180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943791) (lf 801731997163995174) (lf 16040943791) (lf 16040943791)) (lf 3482023)) (node (node (lf 10805813401) (lf 864786790799114286) (lf 10805813401) (lf 10805813401)) (node (lf 1008921229322190992) (lf 936838891573641224) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315186360) (lf 936859785516105784) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 837759151358033948))) (node (node (node (lf 9740205138888510980100) (lf 119859854393416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4094107685) (lf 747674510333100044) (lf 4094107685) (lf 4094107685)) (node (lf 876645) (lf 1062926485121630220) (lf 876645) (lf 876645)) (lf 3326217)) (node (node (lf 1224996691971784712) (lf 123155503644696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 4094124061) (lf 105014367256612) (lf 4094124061) (lf 4094124061)) (node (lf 131957033582820) (lf 111058459639828) (lf 131957033582820) (lf 131957033582820)) (lf 3424585)) (node (node (lf 10537361547) (lf 131953610063926) (lf 10537361547) (lf 10537361547)) (node (lf 129207314800843) (lf 1062958376529264710) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177961) (lf 114360618287146) (lf 16175177961) (lf 16175177961)) (lf 3441023)) (node (node (lf 1466531) (lf 9298077849736501100602) (lf 1466531) (lf 1466531)) (node (lf 1843415) (lf 828737102790721544) (lf 1843415) (lf 1843415)) (node (lf 16846119099) (lf 114362497417276) (lf 16846119099) (lf 16846119099)) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (node (lf 1941675) (lf 1008918473160097864) (lf 1941675) (lf 1941675)) (node (lf 138003407790235) (lf 74774575874056) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 13959594052) (lf 2105591) (lf 2105591))) (node (node (lf 13624254603) (lf 1117015863829921888) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418983) (lf 105014366601236) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315726437) (lf 90164517175316) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 12013756563) (lf 8265105198911463276568) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705568800) (lf 1062942977796333610) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727060930661) (lf 936849888569131044) (lf 68727060930661) (lf 68727060930661)) (lf 3359067)) (node (node (lf 221199) (lf 13690830920) (lf 221199) (lf 221199)) (node (lf 1062963875027697804) (lf 1062977068226936936) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986896951) (lf 909824986230325298) (lf 7986896951) (lf 7986896951)) (lf 963877532305375248))) (node (node (node (lf 4630814725) (lf 878304194132918326) (lf 4630814725) (lf 4630814725)) (node (lf 1581231) (lf 122606687084582) (lf 1581231) (lf 1581231)) (node (lf 16980385949) (lf 76970377510924) (lf 16980385949) (lf 16980385949)) (node (lf 8658034801) (lf 1062977069367787624) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537246859) (lf 105562780467216) (lf 10537246859) (lf 10537246859)) (node (lf 8120639513) (lf 122608834625556) (lf 8120639513) (lf 8120639513)) (node (lf 7986815079) (lf 114361155076116) (lf 7986815079) (lf 7986815079)) (lf 3309867)) (node (node (lf 12282159251) (lf 864776895194464284) (lf 12282159251) (lf 12282159251)) (node (lf 47834058006599) (lf 6375899196) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676941) (lf 936857585150640164) (lf 15906676941) (lf 15906676941)) (lf 3178857)) (node (node (lf 8191210140627507527822) (lf 123159664394326) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 828737101985120264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306077753) (lf 1062950674377441336) (lf 66528306077753) (lf 66528306077753)) (lf 107212584845336))) (node (node (node (lf 11208351879) (lf 1116999922454822970) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376418857106) (lf 114362028195848) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 193522637217886) (lf 801717707270930444) (lf 193522637217886) (lf 193522637217886)) (lf 9482761497348356702400)) (node (node (lf 9731956871) (lf 8265123208911926280208) (lf 9731956871) (lf 9731956871)) (node (lf 102816351084699) (lf 860288694903832612) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642343) (lf 7785119764) (lf 66528037642343) (lf 66528037642343)) (lf 3522881)) (node (node (lf 12416393367) (lf 119858445107246) (lf 12416393367) (lf 12416393367)) (node (lf 57729259986953) (lf 14966227004) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 936849888703348774) (lf 1974385) (lf 1974385)) (lf 3252619)) (node (node (lf 12953329817) (lf 7896071254737473241142) (lf 12953329817) (lf 12953329817)) (node (lf 1080987069898653840) (lf 6789167505832317108232) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8389615707) (lf 1062963873617641528) (lf 8389615707) (lf 8389615707)) (lf 927831143905607708))) (node (node (node (lf 84122371432581) (lf 138551552344136) (lf 84122371432581) (lf 84122371432581)) (node (lf 7852204069) (lf 860288693293219852) (lf 7852204069) (lf 7852204069)) (node (lf 106994141370981130044981282) (lf 1044912086343778316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 14026940559) (lf 7084333434206809341976) (lf 14026940559) (lf 14026940559)) (node (lf 8389140541) (lf 1004400584578973734) (lf 8389140541) (lf 8389140541)) (node (lf 7315742795) (lf 1062977062656868372) (lf 7315742795) (lf 7315742795)) (lf 3293515)) (node (node (lf 14698111123) (lf 12482838586) (lf 14698111123) (lf 14698111123)) (node (lf 8634058123378647646346) (lf 108859436556358) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175145169) (lf 114360618352682) (lf 16175145169) (lf 16175145169)) (lf 107214597963811)) (node (node (lf 1368103) (lf 1080969471201968192) (lf 1368103) (lf 1368103)) (node (lf 15101255833) (lf 8560117987306438590472) (lf 15101255833) (lf 15101255833)) (node (lf 70926889492541) (lf 1062960569982206012) (lf 70926889492541) (lf 70926889492541)) (lf 12885426211)))) (node (node (node (node (lf 1597579) (lf 16644333688) (lf 1597579) (lf 1597579)) (node (lf 1941645) (lf 1008923970718318664) (lf 1941645) (lf 1941645)) (node (lf 16980386011) (lf 891787500795248648) (lf 16980386011) (lf 16980386011)) (node (lf 2056431) (lf 936859786455629894) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 5756068777307456864272) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 122606955347988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852630117) (lf 90167738400788) (lf 7852630117) (lf 7852630117)) (lf 3178789)) (node (node (lf 10182728842672787832836) (lf 105563585773596) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1597507) (lf 105015306387506) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314408012) (lf 90164517371940) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3375457)) (node (node (lf 1319063) (lf 16107044936) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339945998) (lf 127558315049064) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130775) (lf 97864320057394) (lf 16712130775) (lf 16712130775)) (lf 1080953530431176720))) (node (node (node (lf 90169349832837) (lf 927848737836482614) (lf 90169349832837) (lf 90169349832837)) (node (lf 1581201) (lf 74773166194696) (lf 1581201) (lf 1581201)) (node (lf 16980222109) (lf 1062926485121302540) (lf 16980222109) (lf 16980222109)) (lf 8657969217)) (node (node (lf 10537279629) (lf 131951059927056) (lf 10537279629) (lf 10537279629)) (node (lf 136901614297241) (lf 14966980628) (lf 136901614297241) (lf 136901614297241)) (node (lf 6912794663) (lf 101159633616916) (lf 6912794663) (lf 6912794663)) (lf 3522863)) (node (node (lf 14429905047) (lf 918820090991411228) (lf 14429905047) (lf 14429905047)) (node (lf 98531217785703672605851654) (lf 122608834625596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 8560199067492894195748) (lf 7584211023) (lf 7584211023)) (lf 3244397)) (node (node (lf 4362346525) (lf 136354072559706) (lf 4362346525) (lf 4362346525)) (node (lf 132506252353743) (lf 114358336258056) (lf 132506252353743) (lf 132506252353743)) (node (lf 13872496543863466164280) (lf 114361557876792) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 981891931351760920))) (node (node (node (lf 13356032135) (lf 1008913531800387648) (lf 13356032135) (lf 13356032135)) (node (lf 3825623061) (lf 1062924286098661384) (lf 3825623061) (lf 3825623061)) (node (lf 1585337444088922144) (lf 7453313345080875483148) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3227907)) (node (node (lf 11745222791) (lf 95667712540696) (lf 11745222791) (lf 11745222791)) (node (lf 855786745484361882) (lf 1004411579561197604) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108807751488355205487820872) (lf 127550328700948) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227973)) (node (node (lf 828750302635278472) (lf 138550143057966) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 50033081294923) (lf 129749620613188) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792662171752) (lf 1062940778772791334) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3506553)) (node (node (lf 15101075617) (lf 8265060179407863906358) (lf 15101075617) (lf 15101075617)) (node (lf 12470512451469747699730) (lf 936842190108573704) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980599027) (lf 1044936276405190712) (lf 16980599027) (lf 16980599027)) (lf 1008895937198424092))) (node (node (node (lf 83572078723204) (lf 1117004870861127756) (lf 83572078723204) (lf 83572078723204)) (node (lf 7852236821) (lf 891789698409218060) (lf 7852236821) (lf 7852236821)) (node (lf 1876163) (lf 936859782563315724) (lf 1876163) (lf 1876163)) (lf 3490065)) (node (node (lf 114909770817677) (lf 7084387477402337886232) (lf 114909770817677) (lf 114909770817677)) (node (lf 516155) (lf 1004411579695415334) (lf 516155) (lf 516155)) (node (lf 16040960235) (lf 7453250307880231714852) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 8043618171440365453450) (lf 131953878499386) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 42336231399437) (lf 1062960569982378058) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 1044949474168602666) (lf 7852679251) (lf 7852679251)) (lf 734172510832263184)) (node (node (lf 1035927981531652258) (lf 9150503900445091135552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 2039961) (lf 891787497708158984) (lf 2039961) (lf 2039961)) (node (lf 14020102025499227553852) (lf 127550328815676) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 589859))))) (node (node (node (node (node (lf 1106053) (lf 13825761358) (lf 1106053) (lf 1106053)) (node (lf 58827831894059) (lf 9298122889031309770816) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033349713947) (lf 1062924286098374664) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056879) (lf 1062958370958917700) (lf 1056879) (lf 1056879))) (node (node (lf 5033271307) (lf 1008923977362178134) (lf 5033271307) (lf 5033271307)) (node (lf 65424633258023) (lf 76972189958156) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892515) (lf 114358605479948) (lf 1892515) (lf 1892515)) (lf 3490073)) (node (node (lf 14027071633) (lf 8265006119719660945432) (lf 14027071633) (lf 14027071633)) (node (lf 1564855) (lf 91267250511910) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 936846590034198564) (lf 16040943787) (lf 16040943787)) (lf 3227987)) (node (node (lf 10478020867438799912972) (lf 113262583201856) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 114912724082829) (lf 127557309030504) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389599349) (lf 828760195756130354) (lf 8389599349) (lf 8389599349)) (lf 878301992559493136))) (node (node (node (lf 2483101701) (lf 878301994572759086) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 8265105227498765598796) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698520733) (lf 114358337044488) (lf 14698520733) (lf 14698520733)) (node (lf 2023615) (lf 1044943972986585158) (lf 2023615) (lf 2023615))) (node (node (lf 42333143965709) (lf 85771570872336) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655833) (lf 12818284564) (lf 3825655833) (lf 3825655833)) (node (lf 6778560549) (lf 114360618139668) (lf 6778560549) (lf 6778560549)) (lf 3162407)) (node (node (lf 5838675991) (lf 136349911810076) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 105015306780722) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 90167738597412) (lf 16980484331) (lf 16980484331)) (lf 3514795)) (node (node (lf 1269903) (lf 123158993305676) (lf 1269903) (lf 1269903)) (node (lf 131405666967751) (lf 630578718649188360) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577781943) (lf 1044932977870307378) (lf 16577781943) (lf 16577781943)) (lf 10939990040))) (node (node (node (lf 4764803079) (lf 1116999922186387510) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 1004393985495842824) (lf 1466419) (lf 1466419)) (node (lf 778327) (lf 936838891842076684) (lf 778327) (lf 778327)) (lf 17249050817)) (node (node (lf 7526974222789667537028) (lf 8265006115321614434320) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136351858475160) (lf 129749620613140) (lf 136351858475160) (lf 136351858475160)) (node (lf 16040911047) (lf 101162854842388) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 31337759285257) (lf 9298167905236374257692) (lf 31337759285257) (lf 31337759285257)) (node (lf 1035945575865442498) (lf 127556167467068) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194319) (lf 8707908128071660404772) (lf 16175194319) (lf 16175194319)) (lf 3408241)) (node (node (lf 4362346513) (lf 138554572243056) (lf 4362346513) (lf 4362346513)) (node (lf 132505178579089) (lf 738665109706276872) (lf 132505178579089) (lf 132505178579089)) (node (lf 17249018089) (lf 8560181064089500958776) (lf 17249018089) (lf 17249018089)) (lf 13087506460))) (node (node (node (lf 40133852274697) (lf 112163272884296) (lf 40133852274697) (lf 40133852274697)) (node (lf 3422855189) (lf 76972189450252) (lf 3422855189) (lf 3422855189)) (node (lf 15101206689) (lf 909804095509331980) (lf 15101206689) (lf 15101206689)) (lf 3178761)) (node (node (lf 18143082815497) (lf 112160387203096) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362575931) (lf 1044940127917113380) (lf 4362575931) (lf 4362575931)) (node (lf 136905372803301) (lf 108859436351508) (lf 136905372803301) (lf 136905372803301)) (lf 3211591)) (node (node (lf 3959644179) (lf 113261912113206) (lf 3959644179) (lf 3959644179)) (node (lf 99740291233317385788735498) (lf 122609506762822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194345) (lf 936849888971784234) (lf 16175194345) (lf 16175194345)) (lf 3416479)) (node (node (lf 1351843) (lf 8855301948771138011194) (lf 1351843) (lf 1351843)) (node (lf 12618104422856248573974) (lf 8560090965708674318344) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 127550328700988) (lf 16846315707) (lf 16846315707)) (lf 1134996726765027356)))) (node (node (node (node (lf 1597573) (lf 14631067738) (lf 1597573) (lf 1597573)) (node (lf 8633913991695749628042) (lf 927853678659469384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12765696389844702937114) (lf 114358336651272) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 974959) (lf 111058459639876) (lf 974959) (lf 974959))) (node (node (lf 5033517067) (lf 1117012567442522202) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957911) (lf 105012756643852) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990851) (lf 801730896981164052) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 5570207763) (lf 1008889885857742872) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705601592) (lf 122606955495466) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9224444023324234301610) (lf 828752495953510436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473751)) (node (node (lf 270359) (lf 131954281152576) (lf 270359) (lf 270359)) (node (lf 14027432077) (lf 129749620613202) (lf 14027432077) (lf 14027432077)) (node (lf 8121147479) (lf 1062947375842558002) (lf 8121147479) (lf 8121147479)) (lf 918841536031588368))) (node (node (node (lf 4630618117) (lf 963877534318641198) (lf 4630618117) (lf 4630618117)) (node (lf 11745452175) (lf 9298240000213807661152) (lf 11745452175) (lf 11745452175)) (node (lf 1843357) (lf 738667307118788620) (lf 1843357) (lf 1843357)) (node (lf 8658067569) (lf 8707908148962381332554) (lf 8658067569) (lf 8658067569))) (node (node (lf 9887797112474035109892) (lf 8264843985735028801552) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524279136281) (lf 6375899156) (lf 66524279136281) (lf 66524279136281)) (node (lf 129757943210148) (lf 97860561813524) (lf 129757943210148) (lf 129757943210148)) (lf 3326247)) (node (node (lf 10268893331) (lf 8264979100320919928860) (lf 10268893331) (lf 10268893331)) (node (lf 11953940559313576148996) (lf 1044940129259290680) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980517101) (lf 1044925280483311652) (lf 16980517101) (lf 16980517101)) (lf 3228003)) (node (node (lf 1564823) (lf 123159127523406) (lf 1564823) (lf 1564823)) (node (lf 8191291231262545068174) (lf 8559919828922833928200) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440393785) (lf 909828284765143096) (lf 66528440393785) (lf 66528440393785)) (lf 878301993096364056))) (node (node (node (lf 10134560903) (lf 1008908582051905594) (lf 10134560903) (lf 10134560903)) (node (lf 837769598262853778) (lf 122604673794056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827031) (lf 936839991353720844) (lf 1827031) (lf 1827031)) (lf 17248952545)) (node (node (lf 5301723143) (lf 1008885487811231760) (lf 5301723143) (lf 5301723143)) (node (lf 33539064487979) (lf 860278799299035172) (lf 33539064487979) (lf 33539064487979)) (node (lf 15503777959) (lf 13959135252) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 10330428900450345598984) (lf 112161863598126) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8486466157489704943750) (lf 129757338239036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 801731997700866086) (lf 16040911055) (lf 16040911055)) (lf 3506545)) (node (node (lf 10805813393) (lf 8265006131814288850990) (lf 10805813393) (lf 10805813393)) (node (lf 1080978823360118928) (lf 8560027915313891016712) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056315) (lf 8560199078488010473528) (lf 2056315) (lf 2056315)) (lf 864780749122306076))) (node (node (node (lf 9740205143286557491204) (lf 123158389325896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094107669) (lf 1004393985764278284) (lf 4094107669) (lf 4094107669)) (node (lf 942183) (lf 76973599064076) (lf 942183) (lf 942183)) (lf 3178765)) (node (node (lf 1224996691971768328) (lf 131951596797976) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8389107771) (lf 90167738884132) (lf 8389107771) (lf 8389107771)) (node (lf 136355080093924) (lf 127557308317716) (lf 136355080093924) (lf 136355080093924)) (lf 3162443)) (node (node (lf 12550643867) (lf 136351656640566) (lf 12550643867) (lf 12550643867)) (node (lf 8634058124478226456770) (lf 1062958370959122502) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 141303419347153) (lf 1044928579018129450) (lf 141303419347153) (lf 141303419347153)) (lf 3506559)) (node (node (lf 1351717) (lf 9298167921729048674362) (lf 1351717) (lf 1351717)) (node (lf 2040023) (lf 7305739390291907379208) (lf 2040023) (lf 2040023)) (node (lf 9298289549712696230074) (lf 1044943972181000252) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 13087719478)))) (node (node (node (node (lf 1597575) (lf 16107462768) (lf 1597575) (lf 1597575)) (node (lf 11476967565) (lf 1117004865827602504) (lf 11476967565) (lf 11476967565)) (node (lf 1126021967331803290) (lf 7453376393276635529224) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105583) (lf 1062977062656868420) (lf 2105583) (lf 2105583))) (node (node (lf 11476787339) (lf 1117015865977405536) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418967) (lf 122606552645652) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852597349) (lf 891802890870751252) (lf 7852597349) (lf 7852597349)) (lf 3473695)) (node (node (lf 97866870866067) (lf 95667980976156) (lf 97866870866067) (lf 97866870866067)) (node (lf 12953526433) (lf 105014769909802) (lf 12953526433) (lf 12953526433)) (node (lf 68727060930637) (lf 8560118002699601379364) (lf 68727060930637) (lf 68727060930637)) (lf 3391835)) (node (node (lf 188431) (lf 13825065032) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 1062977062656868447) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 114361155223602) (lf 7986667575) (lf 7986667575)) (lf 981891930814890000))) (node (node (node (lf 9463472261) (lf 878307492667850806) (lf 9463472261) (lf 9463472261)) (node (lf 1433745) (lf 122608834625599) (lf 1433745) (lf 1433745)) (node (lf 2072781) (lf 909804095509004300) (lf 2072781) (lf 2072781)) (node (lf 8658034785) (lf 127557308416104) (lf 8658034785) (lf 8658034785))) (node (node (lf 13758472331) (lf 9664266256) (lf 13758472331) (lf 13758472331)) (node (lf 66524816023577) (lf 111057050353684) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274567) (lf 1044932977064558612) (lf 7047274567) (lf 7047274567)) (lf 3326251)) (node (node (lf 14429642899) (lf 7527136358968959959068) (lf 14429642899) (lf 14429642899)) (node (lf 47834057990151) (lf 14965833788) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484301) (lf 8560181053094384680996) (lf 16980484301) (lf 16980484301)) (lf 3211625)) (node (node (lf 1318945) (lf 131955757547606) (lf 1318945) (lf 1318945)) (node (lf 123709085573325) (lf 74770817384456) (lf 123709085573325) (lf 123709085573325)) (node (lf 13872528070710259515496) (lf 101162854875192) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 927848735823216664))) (node (node (node (lf 13355835527) (lf 1135009371618508858) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 74773166702600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 193520556818464) (lf 828739301277106188) (lf 193520556818464) (lf 193520556818464)) (lf 3162371)) (node (node (lf 13892722831) (lf 85772107743256) (lf 13892722831) (lf 13892722831)) (node (lf 138001260109995) (lf 105014366797860) (lf 138001260109995) (lf 138001260109995)) (node (lf 62129454243913) (lf 108856349327380) (lf 62129454243913) (lf 62129454243913)) (lf 3547567)) (node (node (lf 10805780617) (lf 123156980039726) (lf 10805780617) (lf 10805780617)) (node (lf 57729259970569) (lf 122608834625604) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946281) (lf 91264028999718) (lf 62129856946281) (lf 62129856946281)) (lf 3375481)) (node (node (lf 15100813465) (lf 8265006136212335362102) (lf 15100813465) (lf 15100813465)) (node (lf 50033618214931) (lf 765686707470549000) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615675) (lf 114361558270008) (lf 8389615675) (lf 8389615675)) (lf 927848736091652124))) (node (node (node (lf 684626317392527492) (lf 927853686511222860) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7852204053) (lf 105012756185100) (lf 7852204053) (lf 7852204053)) (node (lf 1892581) (lf 76973599129612) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 9731940489) (lf 8264925054926368129048) (lf 9731940489) (lf 9731940489)) (node (lf 68723839311901) (lf 1004403883113906214) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742763) (lf 127551134302228) (lf 7315742763) (lf 7315742763)) (lf 3342667)) (node (node (lf 12550627467) (lf 112162668904506) (lf 12550627467) (lf 12550627467)) (node (lf 8634058124478159274122) (lf 122608835002438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952529) (lf 1044928579018194986) (lf 17248952529) (lf 17248952529)) (lf 117660831105059)) (node (node (lf 10847144907794593103878) (lf 1116998268757803072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16711868569) (lf 8707691939896383438856) (lf 16711868569) (lf 16711868569)) (node (lf 68727329366077) (lf 127557308317756) (lf 68727329366077) (lf 68727329366077)) (lf 12886237248)))) (node (node (node (node (lf 7158066364012550996100) (lf 16643981379) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906152589) (lf 1080987063388209224) (lf 15906152589) (lf 15906152589)) (node (lf 15101288605) (lf 936859782294880264) (lf 15101288605) (lf 15101288605)) (node (lf 2056415) (lf 1044949476047650886) (lf 2056415) (lf 2056415))) (node (node (lf 13624500363) (lf 83572547584016) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 105015306240020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693637) (lf 91263491948564) (lf 7315693637) (lf 7315693637)) (lf 3195173)) (node (node (lf 1237015) (lf 10469572636) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 122607492431922) (lf 565315) (lf 565315)) (node (lf 13429788191944845590604) (lf 909817289648865316) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3408225)) (node (node (lf 1319055) (lf 16643981384) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339913230) (lf 129755190820972) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130743) (lf 8560181060790966075442) (lf 16712130743) (lf 16712130743)) (lf 1080971122617221136))) (node (node (node (lf 1105927) (lf 963877534855512118) (lf 1105927) (lf 1105927)) (node (lf 1974465) (lf 122604673466376) (lf 1974465) (lf 1974465)) (node (lf 1135030266031079580) (lf 76973598736396) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 8657838145)) (node (node (lf 13758505101) (lf 136349106503696) (lf 13758505101) (lf 13758505101)) (node (lf 136902151184537) (lf 6376013844) (lf 136902151184537) (lf 136902151184537)) (node (lf 16040927463) (lf 891813885987192852) (lf 16040927463) (lf 16040927463)) (lf 3359031)) (node (node (lf 7896026202252887867526) (lf 963856087936204828) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98531217821732469624815622) (lf 122609103093820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 8707773020082839044132) (lf 7584210991) (lf 7584210991)) (lf 3309933)) (node (node (lf 6509830173) (lf 131956428636256) (lf 6509830173) (lf 6509830173)) (node (lf 123709085573265) (lf 1044909887320129544) (lf 123709085573265) (lf 123709085573265)) (node (lf 13872528070710259417144) (lf 1044936275599589432) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1008913529116033048))) (node (node (node (lf 7305658333200028598407) (lf 1080969474624847936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852204083) (lf 105012488208392) (lf 7852204083) (lf 7852204083)) (node (lf 1843409) (lf 936849886958518284) (lf 1843409) (lf 1843409)) (lf 3285391)) (node (node (lf 13892706439) (lf 100065759117336) (lf 13892706439) (lf 13892706439)) (node (lf 1126004372998078634) (lf 909832139095752740) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13282160193960349040712) (lf 129749620391956) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260741)) (node (node (lf 1269787) (lf 102266795671606) (lf 1269787) (lf 1269787)) (node (lf 99740291233317385855918146) (lf 12818743364) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657395039200723052) (lf 1062963872409681958) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539321)) (node (node (lf 8265006124671490523280) (lf 8265105215404137693238) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12470512453668770955282) (lf 8560054936911655288840) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599019) (lf 1062950674914705464) (lf 16980599019) (lf 16980599019)) (lf 1008913529384468508))) (node (node (node (lf 83572548509830) (lf 1008919579315667022) (lf 83572548509830) (lf 83572548509830)) (node (lf 7852040213) (lf 1004411577950584844) (lf 7852040213) (lf 7852040213)) (node (lf 1876131) (lf 8560199054298754662412) (lf 1876131) (lf 1876131)) (lf 3522833)) (node (node (lf 14026940557) (lf 864774696171208728) (lf 14026940557) (lf 14026940557)) (node (lf 516151) (lf 1004413778718703654) (lf 516151) (lf 516151)) (node (lf 16846266603) (lf 6789203550022498926628) (lf 16846266603) (lf 16846266603)) (lf 3490127)) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (node (lf 59928551710733) (lf 111063493148746) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896947) (lf 114360618745898) (lf 7986896947) (lf 7986896947)) (lf 878287698908119056)) (node (node (lf 1035923583015338118) (lf 9298077853035035983936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16711950489) (lf 909801896486076424) (lf 16711950489) (lf 16711950489)) (node (lf 16980599021) (lf 1062977062656868412) (lf 16980599021) (lf 16980599021)) (lf 1335368))))))
set_option maxRecDepth 524288 in
private def p22979 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da430844758e5e11d2395c72d08e91a6e39584748d331ccc23a46978e6211d20ccc69903311a5634b81988d271a6c0cc468b8d2a0662330c6930331001633080048cbb197400246578cae001222dc1bf0886116c38f87670d16058c0c187650bae17ec38e8eff8ed61b1c13582d185fa0b42169c2fd05a51036222840c87cb111c1f243e7888e0f9a1cdc44907350e7e224839e86c30c8c1b0436586460d921afc32306bd0f7e19283de88ab110c22a44578886115a22cc1cb08b13bae1828eea86370c0c18d4edd83d63b7277ec1c91d6d3a2e31f8e8a9d4f0ca47534ea986523aa2749c3291d2539be18f8e6e9cdb07b47364e0b8652382a743c3211d0d08ce184823283e7079c0f943b588a20ed21bbc32906ed0dc6194837086df0ca41b743af88a20eba1d6c45107590ece22883b285370c1c14d429f860e0a7a150c30705410b9618282e485bf0c1416f42dd860a0b72100c1e9040107f60f481fc840707a4101424f83da093a129c1ed04a507ee0f481fa869b0c9c1a643eb889e0faa14cc30705310a76183829c84af07b412b425183da094212ac1ed04a9083e0f5820e869f0c9c1a7434b864e0d2a1a3c327068d0d26193834886e70ca41b9437586520dd220bc44d082d39061948e4081bb0c9c06e4e75860e39d277dc7210d071d6c3414ef980660cba388c7270e211b063ad86c09def05bc0c64ef583f607f4003847703e514ae26684c50b99148e291852b0921037602e84cf069d036606e80d9003d0cbe18f832e9de7121400b81fe88b3110c31f84589de3260c47282ab12c51a460df872903061b5c3484eef83963b7a776c1d302b93bae2f182de88bb110c22e4ee9898a13ba773c30702660a62772c7210eb31d6c3ac4ee39dc6238c15688de9dc70adc157896099030dec1c08c809daf3b5c4784ee18c8614bc3014edf888618fc22c8e8d06253b76194850d09210b8618282e09db7066c0d2815c9db313dc042847504121ccc35bc6c90d6d3b5e4c882ab12dd3b56007801700ed3b4e26684c90c553b460e6815c8637191c18d4ecf8e7219ae38d866a8ccb07a426281fc8aff0c0c0ea831a8977032c1154287897615fc143847503f2199439942e3860a0b8a766c3050bc60b8a765c62d0b0e17ea760cec11d8d3b2624c84e08cf719ec4764ec783ca02141054ec58cb236f2761c35709320cba760c7090cdd3afe31785fa9d7b00bc198c49f066119661c0849f09ee0c7c0f28085005e1962370c71b0dc1321637186818d921a0235cc481090617ba359c4cf19091aae181865303ba0c6a33dc23511ba08f444f823f11de0c0c3d487a5088618ec0e4845b0253072431d84430a7e0c0406582cd0e3a1c8c3b5874d0d261ae43b4867b0e963aec11580eb01da157c2b0820509720114042802309ee125410586b50d661c6c3aa86610e5e1aac002847503f204a42ca81990c22057c2e782e29d7714fc18080cb04513ae631983109d6f110c31d845a9d6b0c9c228844f069d3ace04782089d63074c757c0d702113ab67568e13094638e2756c49d093e3852144c2ff051119a633486da9d170bec7454eab80520cb2754c09506e13a9e0b8816d06e13a963b586b89d4706840d981089d431c7c74fc7670d1539162ef85dd092138ae282855283ff07a40ff4e0b812a0dca642c1e91c8931f663e8e131d2e382a63ecc7d06fa0dec6424c7d9c560e0463e4c1f981e30941bd8c1e9d3b0c0c18d4e9b832a03aa74cc165081d3a5e1bf837b18e53a5629f85608763114407083b09d2702541ba4e91981e30941c08bac9d1f110c0e58e8b08b63a3636987258e4e1c92745c1cb06293a2622683050bda18aa743c4bd00960cfa742c25b0ec701b434f86698ec619a2741c6d9065d3a062f1862a8d431cf4350432b863e0caa73fc4750e761d843954e7d89ea146a73dc31f066139e627b851a9cef0cb428f8e718dba1cf63aa873c8d6339c4358465984161ac432c86d9066139d62d4813d053939ce082807a8ddf1bbc738c7610db107c601781e5094e07c2737c4a300660cc2736c5830bda0952735c1bf1cd3066422c86930ed61c72733c3250afa043c1ef4e658dde1d843374e638d0e1c9c3ae408185fe04942c8828b0b7e1afc3b5875680ff0204003807e8a43170c2e3862a8a3b0ca4731446d8a4211b428e4e638a1a027c1b94e5989c21a9e72c86a6876315441d84e6188a215441da46af88a20ec2332c6650d5d397e35686e98e361ba272ace550d61397630885610ed21dac3a24e5b8ec21bba372c6590dc939663b0873499fb13dc27a8cfc8e131d84358465f8cbe1c2239bc4b70679196e32d87368dcf196c37346638cc61ad272bc6ef1cab1d8439d46a98ec61aa2729c4ab095a385a37ac57509d9198e33186f49ca31d843534e4f8eaa1aca726c0ef1c971c8c09dc74d0cf504de09b813b003d392609c8135003d04be098812f003d391e06580ec9c8b0174100431385f60c4a721ce4305660a944b74e4393220aa44b04e4182da05c41ba4dd19c8237441c08dba9c830dfc1be8dc099ff33fc6fa8de38702378a67fc37f06fa37a212dc1e103e1096612c8e411c86349c12d8d9084b333fc138825904da342a721c25f04ea3402720ce4119ff390c132827b19fd390e68d82611b0d39066868d8104d236da71fc2b105661f0a71ec1cb0621) (q (ReplayFast.packedGroup 6 0x19aa7bbc0271ec119ae25b8355008e1a74351869f0dca19ac32d871b00de01b426f81c1019a155c7bb50158a1a027c1074fb19f621382809c4f70d353ace27d83628d8712041b9428b85163acc3615011821e15f41ee500f860e0c24267805d0405403618383090cc9402e2808e92a01301e4803c011018d40162ba83caa0070e8428e5001820a01e219cc4b706713ffe029834c8d7b1af430849818bee0b3c4c04ffd810a02ba7fdc2cf1ff313dc7634ff786aa12dc023833e9feb0d4425b8ec89fbf00d47ef4b05860a0c1c128824f08f6002c0f94af386120c0c082857504892b3e1fe82c095332b3c5798b0504d62a62567c305060e0944127847b00162a640f98b0504fe2b3a7f9c307061201440fd4ff18a7e157a73bc3c11ced3fbe17a875285fb0bf42eb872c9f070bbc17a89e09e9318f40e38f48865700d41958f619ec2096a2c0c5830b0117f62eb85fc9baf33046eb827f1a291c3e22f83cc8dfb03447c14607819a1c3c38586fd0e3a0e7c3038fe09fdb07147f5c14b1fd31a0c390845c9db318c476c4fe780ea01cc00f4f2d9e5a0c527f2c5a705413f8e0e48f989fc3072422e43e5824e163c1f24fdf894e0cba7eec7210e461d643a585bf0c1e156a7e8c2af1fa10a2e15781250b220a2a7edc4db137d3f6609e83ea9faf17547804fd5838a053a7e9c58f0b753f460928fce82d705ac0c64fcf8c6e3d960e28f649f9b070c17a863305620c427b8c6330baa3dc27e5c30502de06d27e4c16f05c53e9e2a880e10765028606d80a09f1f3e9c1964f2b83963caa279c72d1f1d13c6278847709e53a6e0dd867d0d1e3a6a7e3c0a703761dc47e2ce4b01d53c760e48f1c9cd3110c0938e689f8701140fc4fc180ce053a7dfc11b0372060a7dec1bf0ee13eee37e87229f730a642d182549f6f04b47db4ed988ba3b642fd4fb7888e0bf42cb82490d8b0a2436286109e0318c47804f6b9ed61bea7dac17503693ece78780ec9f63196c3954faf81563eb633a86e29f57082c02280050d693ea61538f669f4f13847d2c65b0db53dde7bb839c9f471c5c38f4fa1839a06327cfc3131f3b06147cdc68f0da53e6606680ea9f2f3d841974f9586b60ec27c9c16b02da007a7c8c33307691a5609d86949f1f1d142af4f8d8a3e3e2e33a87409f130fec03f4f878c660bac7a445a18b4218aa7c2c35d1f07150c1ce45818b0218aa7c0c54304513dfe32d869e9c8339041da4f7d805e02ba7bdc50b041d3de6065853f1d053cde17b8f369eef3c3c0754f75819603aa7abc2f71ead3dce3198f71862617f47b7c7430d993db637f87309ed71c341f34f6980ce03b2789cf130abd3d9e0e480671ecb117477d814e9e8b18f47a24f63832a3d227b0c6a50dc53c7e0338f1e9ebf06b40ae4f5d9c920a7a7adc2a302b93d66068839e9eaf06f476f4f558bda105a7a9c0bb0166007a7a8c3350b2e04b41f34f4f82660a727a6c0cd073e0d542b04f4b81963d261898f2d01d53d1e29f8f459e621d442af4f07830a3c1c0754f4382d2103a7a0c133053d3cfe02881fe9d373a6c0c24f3d898a07fa79dc15b00fd3ce6093814e9e6f18cc1894f358a7a0e72799c4cf0699158e0d3810886d7175420740a186d602822aec5630c0e1572798c1bd1e5f18f41894f2d8cfa1b4a795c63f06253ca601c81f29e3b3c740764f27827603b2792c74b0ac13a860c28ea108b91d4636a87509e47195c36c4f2180723aaa78fc0ef1e3b04ec391845c9e371a1c3694f1982a606d278bc35d066a387278ace9900f53c4e22e8f118e4a1d3a33fce950cfe03b2787c6f90ced3c3611e807e9e17041403f4f098a8608aa783c13b0d193c1632f86de9e0717542064f0188ba17f476cc7430e3d3b5e77e8ec39c9603b275ec3111d731b4c759c72508b91ade37086968d331adc34c4eab895607ca74cc04d009e06d2747c0050d2d3a1625484ea9c9b393477e419983321cc2741c0eb0abe19fe33f87509cef151c1d94e6b802201da723c5470af11c9e2ea87269c7b033407647718c621172094c30502511dbe2518e828edb079476c476b888639aa3b4c31f1ced0a1e0f182868ecf009c742476585f63a3a040c2af01011d861c08ebc8eb700a476144bb860212ea3aacee31dad1d4e17d8eb886630c7c198474d863e3aaa39bc4fb1d651c9e2228e988e370c8439b431585f60c52114c3010451082e0f2820a84130794104436786460d9a38cc1c71c8d0ce61908338867f0c8419f428b85fe0a2a0fcc1e303f107de0f181f684570c04115436386460d8a36bc2fb1c790c4617d8310861f0bec187430d85f60c32196c31f06590f7619283dc86770c8419d433d86420cf21a0c32106810f6e19283da881f1114207439d88920e72349c6d70d251b5636b86d48d8b1b5c36246bd8dae1af233fc6d70cfd066639381988d1f1c9c34746ff8e4e1bfa364c7270e3119f6393867c8d0f1c9c34346a58d921a9233ac6c90ce919b6364866c800b1c6c00246738e3619ca3a5c74d0e951bf63a686fc8e1b1d6c38646ed8eb61bb23a1c7670ec91c5e3b387168e5b1dac39646618ed6198238ac76b0e291c2e3b5870a8df31dac37c46c78ed61b1a35fc76b0d7d1cce3a187528de71d5437946718eaa19c234dc7610d35195e3b086568e071d8438146118ee21842398c76f0c211cbe3b686108e5b) (ReplayFast.packedGroup 6 0x29be22784511656037457b458d889e114453743379ca2199a191c44f08a20cda0f0c66d0dd501260248a6903c2087456441e1809229a45518ac503c2163455841e194662a5c0f08ab9159a2a6c5628aff09360c8c34b86e1156200d41bd832c957313d427b8a9d9572321454e4aa395723aa455e4a9b8afa2b02519c219009229a2509c1c91c9921960f2849520251cce0a585f59e360c42024c049209e01246428ac51592125457f8a9d03ca13dc5608acd15620c942fa46959f4a3b222fac57d0d6e1d821ccc44f08a212e425b83988bb301143b3458d8b1a0d4455a45898dc619d480e44f98ce61a8c12d44dd86ae1d320fbc4b9008a07da1e8c49b04b50e665b880dd16050cde25c84b703472b4406e8adc819f3a3422c40a99f5a0cb2024cab9019e2af455880a9071a2b040178ac509320df41a8832d0db2396c0438ac909ea0d942038aff0dc619d41b18323146602ac024833703c2079454b8211153901260178ac509320df41a8832d0db2396c1b183990dc619d4372808708820cfc0238049015e06ec34a80ec81532ac40178ac509320df41a8832d0db6196c36f87330dc619d40438aff089611342288acd158215f40d184dd0b1215542f883d1087e03940bf80a883472ac4017849906fa0d4419686d90dca021c1918aff089a16ac2da8aa3034628fc023833d067e284c43283368347112c227815b0801033e5588ac5156a163455c837d005e1264228844f01ba2a6c57f8e7b0db6196c067843720de28fc02290691579033e55c837d005e2b1424c8e7b0db2396c3708ab50b1a13e4228844f01ba2a6c0f1832315fe28cc2208aab03462b2427a83630d2e1da482385d90bea155c06741a3889a112c0d181ab014606347b6843e8b1b113c22883570692014c51f40cf8db6196c36c8e5109c2163439886ff073e033c06881f69edb0e3455e44f9958a11442278ab501ba2a6c57f8a33088241bc51f8ab106fa2b3424b80450046021c1ab832d0db21b6c7288e5b0cb607e40fb836506c2138426f859101a214fc27c85b11eda0e7a57fc44f08a212e425b8a9b01ba2ad21ebc44f08a212e425b8aff01ba2d9219bc3d7066e195a837c44f08a23e7a836c44f08a212e425b8afb95f603745ab506b80a201f2584c44f08a22c2406e8b76a0d3112c2288b5b09be03942aa83d0a0cf3c442af504f8712413a832cffd1f5a0cc2754c44d08a20e1c75450638c6e3b9622e8ee50b7d1a2e386868a9d6b014c75a506186fa39ea82fc0a3044132162268451173b027c2868376969300ac0878325190a1d82562cac5173a09f45a44f61806a3d8473d4f8181a23e0282ec1bf20b7415422e4c85990a0472747c57d1d1d41667928314a0af18ec77e90559e221582829c18f08b9414631f87649e4b3c9436844ad895a3ca253fc23d059529be53f80dd14dd413e2268451209b14041b74f9f80a60d227b1c0a7037618bc17b8f631f3d412e2c781270c720adc18a86cf0d061c343ac814f07ce0d542df50498bda05ec171504789ea2a8624f8aa0a08b3b9422e4f3380ba3cca740c6431d01158e0cd8562a087172c2774bc3845a07fa5d8cbc304d209ac5d84bc3976609fc5e1504189860d2a81fc6230af140f62808372a07714341ba503988be0f2a81bc08706fe02aa81ac15902aa06d21b1c08709ea0d8a19ec4b706aa011c19e5033851a0802818c5e30c053f0e25c8fc2a05f041c0da436386fe0d8a816c28d04a540ae1c0832ca053186c30a86029fb316a47ec502788f211dc1d0834b204b00441b9501f805a009c5d44a9f95a60b1454f4b27a01216ea54fd01f153e09fc593502386f62a2a810c1bd1f3d407e13482671595402e1bd84f50a3d2e461c78b90a0131b543af4ad3858a2b4a7c3c6390b761d7c36a831496a318e418a4a95819629960e38f86858b0b145828aed152a09f456b44a59ca207da162c2c5094e12945af42c5858a299413f827916a12dfe01b9008954f002c00c80c6954339ec738851a94cb0c141838ac304a2299455085cb153311ec24184ee94cb09b45534069808a051c03442c5a03e2dfc5328035063e080c25c830706062a6451d804506ae1d6c36c86e30db63944336865b03f201bc76482a9028216ac1628aa095332b2c18283071532093c0098037157603e40ad8078972303e480d4b7fa03e00d410184b9060a0c1c184827f049e094408580190af612241078a8f162e2e4412d831f0406078c34e86a30e061a6c37083df09ee13ec73d8403173e2dfc1bc900aa03f2d7c13f8aaca0330d4419646a18d42146a807c0bf0489403625b84de9fe71ad43398ffc9f2f0cb480c86da953309d413f8aa084072a64806820296b700a4197866900d9080e54c820303d20c1c1848ef4835f06bc0d0815c8d631ac4196420384062b6e5ad849b09322b6a5adcb5b094e2b9a101c20315313dde24085389cc70d5c7644b73824e3f4c592ce6302952c7630c86270b99080e1018b2515b62c741308b32964b080c5928ad395a6407c5764b25a0422c941308035201e2d1c59c8351065e3ddc7f98a4c964b080c8078b73164a00d47cb5021840609a413f8a9ea03f09ac54a4203860a0c1c1848251049e120c0098202a03b0214055501b88be0f5280cc65b09bd3e5e1a88f96a02f00d47cbcf9704b519ae01483550d461b843a6838106f6))) (q (ReplayFast.packedGroup 6 0x36f27b5c2f516ad3ae631f81c31d723f32592cb250b753d3631b845c9aeb35f41ab8d749a1304f4150447188de11c41aa8bb0866f0cdc7f546918d221172683c2bb0b99325e0e281c111752f4631b89c488df11bc64b8d091a9111ce2398d45193209ac68341e1808e3fdc0f0806c97632ec45e8455b89b6156a7a5cbad19060d5c6394d0984d609fc6844f479ed60e7a271c4e31a813cde17b8b569e3f16d47e74d799af20d446ba44b389663852271c4e31a593bd60928f649d9f049c764c3351d53163c1f34e8d838a0a2a64dc63b08a9325e2378c9a88e311c464b4d2986ae0d546944e87979a34b41ab8d409c9b39346124e818b220abc2df4dd18c7e3d922fac1c302360bcc2fa814c98c704540da4c5d9ba2318c62c837b18b939de25e83409cd70dec1984af5870e2bd2734c02701ba0d5402387628d3b04f414f44a5894a1a72712cc291c2e0d4c7124e4d9c260d4c7104e319b7a2fcc1a98dc49c4735d46bc835317b9381e7178c8906fa385a3a9c1bd05ee1d4a38bc7170d9913e601684f9203938162e584f0976307bc5d88bc104ce2fa26e0c03104b5054630e86170c0505360a8818f029934fe0c9818288b718c422d4d3987d61002698c98f055a25b2695c8ef131e0aac4b64d059bb62fdc1ab8dc0992f34e464b826b1a0931266988c4906fa34fa659c8e50236247a60ec05d03fd1a9e25c81f70d4e137a5e8cbb117a12dc65e68b711a59305660e8c2b06a23052646c05b07d20d32636c1c518d932160928fa898db1644092863708ba1c84360c6830d821d646364337804a0cda636c289029609ac2dd4c678c5a161c2dd4c458012004403e4c4380a2013c1504c198c6e303e0e2845c96d7343c5b58bc498171ab43748e86978700247354b7186a634d25b5c3531a21156e31a855a96cf0cd41f34b6586aa0d5c7034b5788b23a3436b4b2b9d9e01b2591c3f907a502c62c38dde815b16442df4001816200040564b0380522c0a584c383204d2c0e03686698cd21d322adc5910ab616fc3a4c7590e912c06633837b18c92bfe57f8d2b06fe310a57fc38106f6311257ecd2d0702311a57dc37d18d92be670d8e3106fa323219bc04503ee0cdc0364af7839e063257ac3a31c152b76029834a95a300bc55c476f863e1dba560c1c51cd12af60e08f1e8ed3127c3b44ab986f6411a335c49f0cd52a8e31e8f469537071c7a5445b85de116a204c11508110e660e4839894df00b412d4a53805e4182038c49900e1291e1828e80946f127c8054a3581a23e12431c1c71ee9215e0e48ede9097079c77a47e7806a407a3e6c1bd1e6d1d8618f87608eb70c7c3ad473783ca1cda36bc63f0dad1eee06b8e768f731ee43dd885705d21f9a3ddc2eb05ee1f323dcc84b10c60bc43e744dd89321372104c08509ee0822397c4bf098218aa389c4c517850a262c882888d170834824462588ba3eec1cf40fd871e006400580fd0316031a274c48508fa13a22d8c05b06911636263834a88d7015c0da439b819a0e6a220c58d088211ac1aa8e1088831104607458d8b1a1104605458d88d63812271c3511a6912ce71183511c6d11ce239826704fe368a239ccf304d232d2238c47104d2099c6734471996609fc6d0446f88de369c13f8cb688df09a41338cf688d70d5c1a98e1e8883308c1a88c18881306ac0d484078b0209521efc45101ae06d21eec7b90f7612421ebc1bd038e070c44e43d18a7a033436986d10cfa1bfc3a58f4d01d90e660658fc51df90c8e066853d073d06c61c181a3813a104c1ba4145889a3ed20a1c1d11d3902260df818480ef18dc7e9407186a23be2024c03700a203dc03b4021889e051418f8021148e1d6c36d865b0dc61a042698049028628cc0448025089601c408e814103461002038c0490286134c5198071030216320d1c021148e0d5c02085ab1d91050e227845103450126269814300910516227845115f5050e13c807081bb009c1e8408b851a0b0a038c44f08a22a8a010d06f16ce04148378b6715fa014403884810896113422883d3079a15541bc857100f62dc4004802106ee2d5c8238b648113043c529407189a63ad4044807101ba29bc0458add146609dc584408b9d6a2bf4269808b0091022675a8afd00a206c4312824701120a7410040899d6a022451a8adc823300dc07b807a8113099c560404189a612c425c84b70082291c75a80890091037675a8abc811312e425b8041148e12c457e808b06463ca423d8b0904ee09ac537808900e1022e133827300e22ae4537408995fa010e1468253002640ca020c4d3009212dc25c906d06ae00a406e84b508d611bc220832f0db21b8c38186810cda294c020810f07ba04741ef81650085010625c84b714a641b41ab802908d60cbc36c870308de04641ef8145096e12e48368b0904fa046402080dd0286110425a846f06ae00a4235832f0db21c0c52983dd07ce1c4c349870d0db6196c259840708120f5c397904f0b620e642ac84e280e3113c2288a9a80830d5c014846b065e1b6423884730082195c044808b07ae3214587404380e201bc0dd804300821a2c1f34a3595fa056c01c906a8b1b08642c640dd889e114451b80dd14692b062698048957b2bf455cc05120652a8e59e80dd15f12a6e59180dd15e9294e2278451160203745b54a47889e114452980dd148d) (q (ReplayFast.packedGroup 6 0xd8287dc21d1521059e10c8a90811b1c24046820b02ce195a036c02300d943e635280dc8a3317dc24e85188dfb034437e503b9e5211dc79f4d778072014403d4d73860e167c3154d29813e40ea5e5c05d1795325627384e509212f662ce85cc979f325413f826919612f266b98d7706aa2f62302cbc91a521812238c15b08e12f2e267834a97932f3c5e483511795325664a826b1a0543de240847909dd43d62c082509e13034478447658c7a1d922ccc59b0b321242879c315032e1b3c3418fc0a0fb149c83e45238c92148c2cc85cc9e5b071c79650f1857a3d02732d0371cca0d8a796cf2d01d93aa60938ea89f8307047e050ef8c6a3f8439087230eb21d2c2db90ed8c1e1582832c38120c917d615885f4a1d70d1c82790d5899618aa83cc47703e53e0e7c190d49b9741e46e550e9876e3e9a84ec1e9046520de26d88372139439e02b8348a1cb14fc84e4313838e0c4a86ac9f905ce27aa1e8c1c70c7a0f44189509d8c6a427237ec5430dfa435411546bd88920c042a186bd0455438e79680eaa1c304cc0ae4ce399c633ba86fc53f0e594376029807aa1b714241b750558c6a415218dc1d50635436631c8764a1af139c2728e44a1ab1bfc35d50d3898613b282ec63b20b943460ca839c821b043c0868d9899c7336c1a88ce2a14325d448f82e91305279648e899305e225ca497c92f13c9283631d8631141901a60128068915307044544a098c6a28227acc5431eb11a762d4869c983b133c60e4af58a0a2bd22b2c5652141433e6ea8c5f070236f22c4c589065905260e28148a19b002c009807ca197141c1104977924225dc17489848b1b014c2c64f1b829e3c6c18650c980a2428a863c92320a22472833c1db077e3aba4bcc16502c625e264dc63b20ce326a430c9f310c242a2264c4c903f9275609389d4a18b260c4cf82ad12c5430e4c1899f056e2392854d0a920e54306828898ea17f12fc85ec4ab09d942ee777899aa173260c828899a92cb239c4c282ab12c942de4d58985055a259285ac381015542ce4c290b1a0a2269a857c56315ed154e26383a70aa53cbe8548f2ea15b2e941ab8c58a15726344b582ad13812ebe0e581bf12392eae5d58351175d389e1ab83531c4d412e0e1904aa1531d4484d4eb3811e3aca68fcd1d06fa347a853c12f1dd9429647389ab056e2612851c4c903fd34ee6a1837b1a75428625f909f895213b2830cfa50591416e17490609a6334c44e24f8d931a248c174897a9d6318ec82d4a1f93ea414450f4e2b9b7a2fcc1ab8dd29aeb35d45ee4907980237dc1ab8de487570eac715485d87763ac2055c4f7010a3e3405548518fbe2174174885091b7236c4834f258c7a3c947984f819d4a3e02830c16320412c961578b249e2718ec0e28f12920f418448345bd8c7216f418a50559d6e136c82a509d89b61582430c1cb0386243a3d9c7b310c141ce31e83148657129c19547b3a0e60adc3d9509b8c7a157a84ccc9b1e233c442ae4c7b86a631ea84bc63b1e2542563a88f2e93df06740d6810891b741840e181bd11b524be4f782eb05ee24ba4f7c9ef05d2251a849c0bf0729424623d825490c321843e150458c6e411403b42898a0a0e8c1b741938512064c168508b8392422a847c2ef13c542362c385bd1f99422e0538ea08b7b40242de5089a012319a0fcc04b03f1421e033814ca10b36ac6da837b1b5d420e01b80c6830f046c0c3508184f233ca454c1c3037222a283fc1cb08b941f629984909d7b18fc75e507b8a5e0542772c6370b1e3b9283ccbf906a6370a73bc04b1ced41de01b80788c4b18c4312401b801a006c0635007800e401a83ac351201941ce3d982ad0f5d218643082ab108d41c66ed8c61070236fa188c639062141be20c8e9293cb24e44f282f1141524b6175892c99bf0df466f49e781ae0eba498c93113ce0bb449d4a098c6e18e450440d581aa017a836c0470ecd41a615a8d36a0c3072c0df81c511b1141e283820ea0a719ac06e504f898e0d1a823c477208d3e6e1318d869b0336dc65d826b1b01243646c82f91219276e093812513b524ce17382f305ea24ca483c907037224e219bc127066d288e31c863d1445061e1798efb1f36061a823c4790aa524c617982e71261409e282837290b3216417987d08df70cd41cf86fb0df21c3438e905316cd407e04980910369404e7888c9aa01718b422e4afb8b0e18dc57d476b82ca1daa41bc7490b790a2e38886d2815b07147a687210eb218dc092828b015a3f42360c1250b221b023d9c7b3055e20da7f5d0090dad3d1e19a8f4708b93eee25f84ec9e8f3eec7ac4efb837a0bcc188414b82360bcc0dc83110d9e1b4c341868f02952c960928591164904e614e829b027207fa69fc631023634fa593c2b71f9a161c5934d378c5a06fc69b4df583d207b414d4d3785f234da69fc1b908ba1c8438f86831d3e052e69f814a9a6f161c57dcf4708b91d8e013876301b9102e205839c82933bec0a447339bea2bec6f443378386046c1798732815b0cdc056440d8bb605a420646059a6e0d4c69745c18942096a2dec5c10c0a16f27e7c58f0b7d3ed631884549d7b072c1798ebc9f53164405682491dca1d5c0c786bf05113d1e390871f0eb21d0c2dd860b1d9504b6068812d066a165c7a34fa59fb210027c2c6311ec93db66e98dc506a2) (ReplayFast.packedGroup 6 0xcd403c83f10f2940be81788970c762262817c6350c6e224a80bc1c9212d401611a87fa8f971f2c7ec87d89daf072476b500382761c8c77e5001814e284a7f9c5511fe5181e19a86071ea13fce193832901c20ed27eac3270652151c1da4e8f8a8e0eb2730c0e11cc114ae2cf829b0a5604e2685c517212d312674789a695ff2bfc6244c8f991e09ec1304c8f9a1632741328c8e9a17098c13e8d0a9f5f18042ff862a9f530e8481e4f4d9cbe0a7a78ccf37123d3a3e4908f371359397e26585a91ffd373615c8ee69b33247c22d89748d2306fc34845fd85d617f25bdc38106fa2dea6cbc6410b993656265859d1ffd2f3e4a58f59130d16362a3858c88cb2f3c2324d8385620a9c4b044fd89fa13fc3154d61824a0abc7ea4d4f9e6e229a699c4a7202d34261bd8dcc9a070ad44e24b1f8c8e40c2459d13119051db63b0802f1f5d1ba601786b5893212e47cb4695916a0ab445946639d66198c39b43c181ae151c1e086ae8a3307247a6450d8b52342223ac3570d2a1372232d12b1a650b867f98ff883ef0754870410d89b63ea2081c2110465027e008800900f501b61d085b080d30e041bf8d951b2e01a4086806d013202740088009155a2c7c0fb809f020507de1c081f71b260dfc6ca806d0132027400880091b2e2ab458f804702072f8c08181b502a64002081c10302ae2f0a0fbc3811b2e0dfc6ca806d00220e840fb8348821b12e425b8d4f08ce364a04fc02307020dfc6ca806d013e358427b81e5010601a424a810c83ef0e046cb845f06fe36540368099013a2ab458f837907420fa481783cc80db01a424a83811b2e0dfc6ca806d1a9e078c25c81f71ac2021427b82e117c6008c022810d996236646ce810d064a3a3a1ecc3cd04820f2a170c3811b2e0dfc6ca8379020a0b841b8841907990b861c08d97020a0dfc6ca806900da353c0fb8d6109ee12e40f18379092a0e846c983211b32117c1ea85551b3a15f423a873d0a3236220fbc3790cce2ab458f850d0a3a400c0d88397074a364c170822303ee2f8c08283d900fd07de19e8e5f03ed0f660ab8f1880db0e041bf8d951b2e119c6c983790cce01a45568b1f07b21204769837308ca15dc1cb83d501ca04145f18355008e0cf4375866d00d90f66034838106fe36546cb84671b2607d46c186b507b22f8c0828d771a0632c413c8d8887b31ba425b8321092a0e041bf8d9506f2008c023833d1fee0e5c37e851d1ac20794042876d1b320f640024d8383ea0de41bf83811b2a199c6cb90051e7e2f8c6c191431ac214340d882e0a2870e041bf8d951b2e119c6c98069067a1b9c25b8321092a079427b872b1b3215f46ce4d8386fe0e046ca8379072e1bf428e8d82a00b0e04111822d1b0708246b040698702365c6cd8cb100d2353c262857509da12ac6ce827f1a05199e284841106e9119e1d08bca80d30e046cb837f1b2a0de403483a5228603d41e740698702366c6cb837f1b2a0de480283a300d235846948411228e2ab458f852109e10b86170901480d30e046cb8d9b0aea0de41c08d971b3632c401584671b264014042837f1b2a0e8c0fa820504660434025832103c6195c333914917c6117c70283d51b0603940345149820a01fc27891458b420912802c3811b2e117c8025143870245146cd500587020de46cd90051b2d119e1c08d9b1b2e2ab458f837f1b2a0de41d090410022016c1b88413036a119c8a15147870245162ba8d96a2870e046cb83792009450620890daa27f15d4278513d8aea0f52134c26904f609fc657426184c2099c13c8d9084c333541308cb8a1e3167c8784f798376029c7bc4f3185d23cc22adc2af0ab5168632691128463113c2d0419188f614e2077c23103fd03a6074819101dd43b631a86cf0da21d643a590ed0b7d3ea631d8fa88d270bfc0928692a27718cc0b290209f67071c0668fb306453e8e22e8fa3081d18962a18624a27301145adc49906ae2d6a788cf111df944de1c6853883270bbc0c951178c9a445a82bc53f20ad44d6240848904aa04e2899d133190d42761bc909d166544ce70a83811c7144c670883811c6944be2808374a25b07ac0f38220a25707bc5e78d9d04ce3382894c49f0932128c71d51278702350a892c48d08fe14e284ec48b08fa14e2631c1eb21390a76183813518c6167c14e51239f260632599c45f18f92ab65568b3296bf00ac0c080ae955b2d7c13e8aac914b070c0e388a4a24304cc183862b05420b64204511f8a8604b283ed07d0c05447627b851ea23707940428656a2033ebc3a644a5894a096a35fc8ef023624920c9c2a9049216442eb81930eae319a0c9c6bf0d8e064a76cc1bf1db105e6261834682eb05e40ba4f6f806e44022fdc5fb1ede0c4288cc9410236243a88bc2bb028544560bd85ed05c1444e15f857e830f0ac40c3417582ea007a888c1cf1d5d3d561d683af0c4606b41f545e982f63d522f2c5e50bd21242887c5470d5d443606b83b29e0b128c782510b80a6440a884c22d1839441e11b8c1c86cf00bc1b086ef0659023e2248445011e13ec1b351058c9215e23b7c3390dca1dba1b0c449088a0d82782c32f1e0a0f6a881c03900f90f6e2be8445088e0f6a880c095003d0cc622284470afa0cc478283daa1ff0864577435f8892111427a835e867311242238338a1fb086c5d04361810e)))) (q (q (ReplayFast.packedGroup 6 0x1e34220871d03921ed4438886d0fae20e443486f9024a164429e80cd0cc2102c39643dd983214643bd43ad864e09a47ec80eb102a01dc21b83d5047a1fec3d99050831f306438e86f906ba3cd471481971e3e38b2038c49900e212dc35b401d87ba063c00e83ad00ee0fec211888d0f36213421d84370fbe21ec053816503763c1c770823f0bc621421eec3dd00ee063c1fd83ad086e0f521eec077031e0fec00e889322ce40bc8b58423111a163c223832910de13a426d8e291c66101472e401d80ee10dc31b83ad00ee108c1ee87970f1e115439486d5031e0fec4018e1d0f260074007843b018e1dfc24581bf0c8614bc7478575091d0f764018637075a01dc0c783fb08fa0074242800f03923f8439486d507ba10ec063848b0c8614bc277848f802e003c2478fd5033e06b411f87fb00f63d6c745448f86520f3463e85491e8e21da245c32709d20f5422084b319c6056c13b8f6c87bb10dc03b43ad875a063c1fd8814875b45d431b907f0e521b540e582b306290c7629f905c84d303ac200418f81d60f8420040eb885a01de412818f044601dc1f883fb102a03ac2c582691116165c423831d0ff60dae17a8eee84d3162c1f8858f0b2220fc7da87290daa09a43fd831d85723bcc7a0426985ea0acc36b40eb80ee0fec40a863101d609a43ae87251f6903ae0c7807707e20fec40a8631111621cc075854301a21bea075c18f00ee0fec40a8873091e223c7da87230e9604ec3bc836b0c62110c18e8883075a1e8444281c907ba22644448fd510fa069c0cf848b09ae21540e480eb1f8e028c77b87e489af072438a82ef1e863c041bf80ea891f0ca42f4842510aa116c3f2448b8652173c2ea8417111d0f7675283010a7e3aec74a8ff10e5a0bf40758ff909ee136426b85d10d310eb6193832913ce40f43dd887d22de226428b853b0abd0dae03b83fb102a1c747da42698b0e319c2db82b30ff608fc40c84db100501de0c78301091e11f424584850f0a01dc3e190df0c5a319c3ab836b0f7e0fb41ee8447075a1cb417e8268875b14fc2a187c1075a1eda1b5d0df18ce1d74392862d08a901de3c2818f0bf61fec410836b047e07142c3862d04460c741938afb08ba0bbc39087590d8201dc11e87950eee3f643ba8845025220d21b5c18f0f5a2084316878504460dac3e587df18ce0fb422f842b083245843ae87570fb61f643e987110d0e1f24093909d1d9e1f447e088ac86d717ec3fd88210b0e0dac11f8017001e0c9c11e84e910e201e43cf806718290dae212862d085e10e43a2836b111917ee3d6878505ea17ec3af47ad8f0a0be469f87ad02360be42c38cd48f5b005c23e8485001e0c9c44b845f10e613bc3d1c07d08811e1641082b50f5509a62ea87b0831f063c1348e3f200a1eb415a883284d3063c13487c3106640143198fcc8ebf458c5ab889684d3063c316858704d20bd43c2858f1fa62c9c3af86d51df61b5c3d1842f0f7d1e16247847d091612142fd83dd07da3dac3df45fb85ea161c3168b270386182c2fd4269a00a1eb42c3862d064e0ca4414887f10620fb441781271fa61d7438886871d9e3f0441682690f0921fe80287ad08a610041f08c6d0fc5063e1f883fb2292454c3168587031e401441788311fa61d743928454831f161c31682f5031e3fcc41788311fd63f4a0c7cf6b0e8a221c437887f18ce1d743af87110daa3b240c78feea2a720cc44b8f6b2009452641082b3200a1faa84ec32706520eb44f3917321393f367e686d30e4a052c8b18459112d437e247847d09161214193858f0b220f747ec87aea017071480550d18a7e41527a3c5431e8d387e12187fa9c3b0c9c194839706ba0cd41e68e1c86d70dac43d4745864e163c2c88e1e86d71754222851722ce45ac39687310e8a0dac43f8ff31fe220c21b5c6ff0d920d74868836a9e2f117c22048858f42220c06591488fb7111c22288848faf0bec18091528fa30eb41938329085e0f2421587d70fa21f4c20c83ed0fb63c5c3ec509d8652427281ec327065240f2444c3b91d1d213606680cb22c91ec619487b08f2b0c9c3ca4777863a1ddc426888902521f8a413c5e9087d1f8e19388271fb220ba3e4c7e50f921f6c3f187cb0602175486f4875864e20347ec87ee8f970c9c2c785910f9521663fd863f0396117439486d516ae3fbc42c843b10e945d611e87faa2e70074007842b085e031a8b8c2f7227545be193832907960f5406b83b4a2db18cc796516b85f60c048028830a2d318f42b051678a7a14fc8b2c87f1fe620c28b1c42f0fc9458621787d0a2bf029c1cc51598db245628aec1ab0c550a6e2cf829a94a7396c36c8a52a2b705bc16e5159894e294a7b0c4a71ec1455e11f87fa8ed718c43b551558aaa0e5c1e946a1804e1284350825a9d4318c47505153a00a20a28a8c80d066a20228a7c4f506f6146a8a6c24110e1452e253825aa2933fcc4194669893e146c738874c80df19a403741f9897a07e2415c61b0c051526194857918fa152441551478f5a3f44413514385fe0c044135131819644ae0e480ea9d1f0c9c1948e8e9f8b07247e2845ca07b0eec4f343ad864e0ca42a383bd075909a61df89e684c309a41305031852608023d8c7bd0bd21ec270fc8431fb2221a3cac7871fb21e523c6c79f0f1a136c3c98017001e0c9c1e98e1f0882) (q (ReplayFast.packedGroup 6 0x11f637f8f58850f205c317835d0a7e1dcc18081ed03ce07a40f5847d0fe2175c26c821d018a0ca45a68d8f1aba37fc6038d711a4a13cc022849b040f081c14344d983ce07ac11084332249123e0f681eb05de0be43f8915b0f890e760f3847f091a07ac29c801b04410d763f4835d046e1e021aec35d0fd208d43fb435d89b2072476f87e9091e03342a187e909b2157c17482eb0a7a208c3e2835d073a1be4214c71d1df90d76214880f06ba10f4402455f8472205a2a1c5430fd1123e24788068a87150c3f844d989b2204a2a4c0cd1e59136621584d88a8707b40f582dd05be069c30e8c6289d7106c1bb44d98fd2201411c8235046e123c0f6847f091a07ac27585110a723bac21a84d90a861f14053879d0f161e2429e82e91e89150e3c880a70fa9136628881ed03d611fc24685391dd6205c3c087f70f8a1fc417484d889d708d411b848f225a028c00d847d086a13ac3ce888110be214c44d80cd14c913ae051848f104613ac29e880689d7145c31788070f021fdc06681c71d0513a623f848707f213aa26cc1c71e920324797853b18c5135e1758312891f03842a88c6289170314298912c890b1b4c3928fe088fb07b40f5915a83c305ec0f044558c723cb21cfc3350df21c2c1cf860f16cd0f762a8902687833ccc72f8f408653201440b851710450c9e00785e70bd63252121c1bf037a06ec46341e183da07ac2f682e4831f04f42d48d38825b18f482c401d895214e200bc01717f60d546f3401786a60d44602400f848604b40c781e1003a005c00783fd00f9063e0c7801d064e018422085cb09160d4c6de412d803a0fe44378329025a063c00e863b07fa21ac3da812710b23d9411e84d686530fbc00e4243803a0fe440a812d0aaa0f041e98ff304861e0c0968efd03921c8c09d832901d9090e00e83fd04850f261aa8db8878311548ba423b98c20d4462d41e1831e007419384410b962fca096c3c1002e078400788190fde04b43c1807b1006007411d87ab07ba205422a87fb057e123a11dc18f024a3f040e08685027603b471e80c91faa2022096c23b0fd60c9c00e8017001e200c096807d08fa0f2422085cb090911f6401812d0f5604940c788151ba2387a096c3270f7620242a1801d07ee04b440643c1803a0ff41e04455831e41421e0c243229a00740f0832710321eec11d88090fde1fac88f83ef1019090e26b87aa83c3007422a82bb04860c9c7ec85cb07822064007801700fa09043fd81c308fa003c0f9818f064e0784367868309ae053c0a6812710d6181413f8c1489af136440141e18ff6070c23e800f03e6063c745830d03c2135c26cc0670f0507860f0801c89af0c9c302827b1829115640c82430482007426b82691de63fcc1938fd908a9123e0c7832717da123c5f744d7864e3f640d68fd508a9123e1a88bf30aea2fd222aced5031e0c9c3d587831006454422a448b831e0c9c6e24485831e2fca22ac06717dd102e5f7835117e910161a983571b8d0f761ff801c878f0ed41e9418f831e0f063d5824387fa00720c7c3c1031e0f1c1ee9174831f090c2aa83c7031e0a8c00e847d090a167c20587fb0386205427687f31b2e10144124243878e0a8c20582431029102e185840a84870714193824305020f1c3fd863f103221d440187bb10123d1c11d87ea8487090c1ee87fa84870f1c1218818881700743fd864d03b3076474e440585d63b7a1eec2ab0fdd0f1e1e382a307ba1fec11f878310061fac40c81c100ce032c076813b0e463bf4355881487bb0f1c77982a3003a0c2c155824510ea1e0c40187eb0fde0f840338269035a3f5440491511eb23c3c38c43c79fe64014155880910ea1e0c401833500ce3ecc11c881887830fe400e43ad86ae35ea0f0c3f910dd050e3268142831f0ac4151801d200a1fec3268e9d03b207840c787830653032c3f541e1803a193474e819d1de609a20c7c2a3200a1fec0c7801d0c9a050c19485e90d561f1c8a181e1024a205419485e9104a1dac40841e183c2210a134c59f053d078600e884910821dac1f78127107d063e00e87fb0c9a178c74e819b05c60854301406f805201ba075c5d30ba21caa056c63708a901e62f18ee080ef2be46408e0f06fe31da00ec821003a01dc1f8880c80ef03ac40a801d00ee108c193832904d23f640c780790f56306438e86f9015a0eb41e083c7055e07821d6c3271fb20eb4157c2af18d90eb641c80670f0d02b603b801d01d6205419382691fb2063c03c87ab18321c8c09d8fd1015a1e1c1d68ff3228e1c648ab43ad886e0f32056c4231fa2210460c871d0df20ca41e083c70159078642080ad907a20ec51a82370fc501e623e848509de03ac193826906523d5403b818f086e15547ec88150c6e00742118017001e02b403c83dd08821c8438e87b510da20e443488670eb21be415785911d1a3a047e88a350b76125c35340ad802e003c19380e50f461ed40568c18831f0c9c1348fd901d6205400e807708460ca427483ad1eaa102c072863708aa18dc2218423064e0ca4390871d0d0602b42208061031e1ef43d790df0f821edc17f84db0a7a38cc71484050e59063e21183291ac22104422883d031e10dc41d40ad8e3a1be439087590c6e1ed441c8869024a0abc7408fd11fda009405681e11eb1102e31b8443002e003c193807907ba) (ReplayFast.packedGroup 6 0x1da60109120853b008414e44078042101a3afc021203d1cbe01090ea8e57008478a462b804235ca30fc0210e5d16060108a4689f700842c044d980423f2a228c0211d31113e0108ed2889b008431541b5804206d21cec02108d60d2a1a7c2b720a10c86241847b09d9087e34f865b201906ae1c0832a804306ac0108af116aa09e456641ab804206ac56c827f155506ae010827b04fa2a5a038ccfd008317dc3b4402180821dd459480410c3e06ac226845100e2084417180211e4212ac0f9844f000e0024005803b069e09545bb8489159a2e4c5498b1b14c62d8c190804706ee043c0c0911b170619bc26c4021842201c4020821f146600ac0c0839d158a2e4c58d8a6316c60c9408781e5010a0084791875a873b12b458d8b6320ca2e8a10fc0410ebd01c65aa80418e5628cc13e84fb14f2085c58781e50e5628cc13e84fb14f2087c5a78b450afa0c945628041073a219436c8071149e1d6c59b40718e5628cc13e8b450afa0c945628f29166e11dc0388eb5167913ee3958a3304fa2d14087857d064a2b1424b80410056084458781e5010a0e7434d86970db200140108a4f095a2cdc3b08b4e873b113422884f709f62d3c1ce8b3e8e5712ac0f98007069e00ec790844f0eee09f45a28a4f166e29e459e872b064a043c2518047065e1b6488d8211161d1dde25581f3000e0d3c01d8f21089e2aac51f8ab114d22ad42518353065e1b7439e877704362b223bbc4a30bee0e0451b911d15391dce3b981f28eeb1dd4132826315991dd6555826b16a91dce00381fe8ebf0864549444f889e00cc0148a3e889f2ac40128a50869f113c22884c3069d1d76120807e8eaf239415889828e8b0de47b0472b949e0d4c59e47198d4a0922388c4db124d1b3636689448c8b2b3c16145e58396163c2f24021808a011c010444b860a112c32285e30bd11c2e12a82a08df70ad484646d78c623d9a366c92d12691b0629f8d0a8d7718bc28b8ff08d6f19bc7fe46af8c761582235c05b08d51a9e0e68edb03191a6612a82588d0f349c1358d008d0b037c00f40b981722bda2fec165037e3e8a2fdca01139e275c88f8a048bdb188c30b85cc8bd7302c0fc44c5898a13b22f4c4c721a9179615990891fdd003e0078f6e8ba7003c83e45bb801e17920bac00f02e9166600791228b2f003c7c94543801e435a291c00f0a4514e6007859889e7003c7ae44e9801e429a26bc00f1fcd12460078f52891b003c722448b801e3922097c00f025d04de0078136803f003c00f4429801e12421cec38920990d9e093835d83863c6a19bc1a922b90ca60df8ea08627071c18a42dd8a7e45a2143c37d06cd061e31c8186849300d48a541f7857207da113c1cb1149081e31f8a0c81b3003c111835d01b107ae15486c0830f0adc19b414b8386061a086c2b10295005617c8d3e801b005421d800c8037035c3574015802a10b400640159026006c086801503da07ac0068eeb10a60bb43f0401b850e08f40f5835d03ce006c11080a307321e0200dc35d0a7e006c2889096821b00540f681eb001a3bac10387c505d21fc200ac0150fda07b40f5800d1dd61fc40f681e9021a09246a6410d85ba0d74409822504920e740f681e71a020d7400d800d0602191c11e823f0f8a205c3c081630c76422c1948125050a1e9c889881d1b1204341954207847e1fda00dc1cb039206fc3e7823d0ef900560f5835d03ce0054214885b0fba006c3cc8241112214fc31e8207014608842888f44840f07b40f5800d1dd6416c427401b8852005442d87dd062621e40f681eb001a3bac42782dd06ba079c0f480e5014e006c6268221044e14bc44882071e610c4e0f681e9037a07ac0068eeb109e058c0f385370442028c05f879909161b4c189830d0c720a8c14d889489171a3c0c24429802a0e7677787f6802b07b40f4850d03d60034775835d0602005411e823f0fe21f14409881710161e9c3c081630c76032c56043298886198421442dd850e08fc143835d1026205c11e87811d761aec3928efc850f1fdc14382dd05d21f1216eceef10250b4e29f9096850f07b40f5800d1dd61fc2103c6d10e961b4c33e835d03ce07ac84d828710c50786168820705a500360f0800d06ba0ca416e87f710461fc42798241073a175c40b85111546208c00687f70a86204c0e58f7285bb0ca40f0800d06ba088c122848b001a1ee43fb88230fe20b743e24329801a1fdc27481e1001a0d7411181e708fe12340f584d7048a14e411080bd0f720ca46fc44d783c209040f381eb10461fc427987810c66135c36687430b2e088428885fc8b2f1e041ae80a3153513a60f0835d03ce07ac27485970ae2208c3f8824104421e040518a948b2f00341ae822303ce11fc24681eb048a14e42afc0ff0441150e0f3847f091a07ac12087c5017a0884219853889e7208c17587f089d300343fb439d86ba088c0f381eb201e088216ec7cd0d9a1d0c319816303ce07ac2fe82872041078641181ed03d60b740b7800d073a078226cc37d091f00bc7fe439d8fee0bdc3e241e1801a07b40f582dd02de0b7c2e781e103ce1fdc40787c5037a44ec1438f72801b08f411f800d10260d740f381eb0f02205c0e4853f0732425c143c51120bd00560f681e91b9900364118015001a0e7403d8286873b08fc2744287847e123c143842b0739))) (q (q (ReplayFast.packedGroup 6 0x83a501c62b0581280623b8f768fa714cc3e9402d806a00b200ec9e50039246648c898e93e718347b946c387421b0c56e49eb8c6a3de2403c8071325279e2d38f3e925b23bc496898e93cb120423c84ec90ab311483584f2806300bc42a402d805a00c461a49df82de22224ecc5f70155275e80a91151739275622f8fa493a3252415588dc92cf23a44b382ab130d273e175897a92e32d5c1b342e5839e06340d4877705c9251e0d0818c928b14fc78947118e222492499cdad1b660d446d5492d856e271248cc4db132106462448190922b18cc2a44913833a0632193c649064d1c2e099870a83cb0e040f24599801a1662487c02f20c9205e31a8816889f07d4227490380524402334c6351fb9079627b8668811b0794046490184f209ec66347cf86f21f3a47dcd091ba913ae27583948f431e846eb4845908a0e521bbc39508420dda0c3c8e7130a26ac4d28187124121a66218868915b058c7df48a5914a0bd445648f9931a23de15888ec91eb261415989aa918f23fc08d8934915b0be449c48a5928e0bcc505489b85320a7c0f685a289e737d42794899822a06d23d9c7b303e5225e48f89a105ee260a44ac6490b99224e17a89ac91232fb41c08bf6855b25cc4af82ad12fd201e40388f2832725ac4e189c1032625ea2faca21121e27cc2fa8940911f2074487488d93860be449146cd8d9a0bdc17489ea9117150c41046bd81a21af2444c09b041d221e4c4898712c2447c4a5488592662792408c417087d0d9e1b388110c623e1477a89d483d707ac367423184621132441c6050fee09e43df4881813a0dc243fc5f7184d0b960b882e48d7b175c35e487d860e21f443f81890ac521fe0e980f700e601d42cc487d82661e9c7d0487b8b3e1732291c5230f950b960d4833702de0b9243cc2d9080d21de6fc8c690702379243ac639061d17d631985f490db0c144364873983a3d32291c5230b36365a438c1f503fa113e101844e8c3b16c460e8fe5068d184e309861d0af121be1aa8bcc90db01f40bb87b0827f006404e813e90d728544f88a191e6e24f2434c3070916007c0da81150541219e0ba878a90c7247c47289a1002a266a1b3c9f914062764503911f13a10d761ae83669023204447f436791f60d9c4ef435d824a0d7242fc8ed131a0aac4b5413f88a204fa42dc98d138225ec491863920b5216601a8c4090ab00cc61745a58b4a1342429cc491309214618281b4909f249c48c82ad1239213630c86290af1212630a903e908f00d435a484588260dda421ce211c260d4471a484181361ec46224429860e10a42d184fb027120fe85d8982907b20f447f89f31f0a27e241ec35d20a2243a41dc831160120e64e18eef132520d64d38eef13090fa601083e9036920ce3e18bd90e5d1f9616587e490630dfc6f1482f9bd2301c1ab8dfe905b36d462b83811b5520a65e583470b623f92412c8e3056623c2411c97113260ab44e448218c86180a40ec8fb122623dc88f89148bcb284450c89f1142e179450a47c193e2414450a47a18f821e8413a8cf29033058c34845bf8c6a16fa40bc6370c5a28ba40ac0950769143e30d850e90271ec45e1481191f2240c47a911f1201143e28785a285cb13f42f7417382e606d408982e48efb19343be480f80420d3202cc05903f5179e2f38bab06ae31ea406c0210691202e4c189a11e32266a404c98316ae266a098c6410c55017e098805e900f0aac4b845e798e231d41aa8ba889ff13fc2f38428846308c42d28428900b337c6754803986a30f41bd8c368ff717a41a547f78fee33745df835319c91fde3fb835706a22eea3fbcbb906aa335a2d1c5a70b4610a23f9c509089905260a48c0e8fe305ec0da47ef9a1e345c1a88d1088df31e46398351190511962328bb106ae11ba3f6c5c50b9211323ddcc6b0f7631923f5cbeb1b560d4c6d647e9974a31641a98c5a8fcb1a7420047e38b6a37aa3f0c3a11d4d1f7e5568a4d06ae2d1a3eecde51bee0d446f647db9ade35a41a88d6a8fb335e46be47d79c4a2d94609835118350eb65e487d7075a2f6a3ebc35106a62f7a3eac3511b911f4e29c85cc8f7f005c3df8de08fa342b463047cf8a3a31f23e5c7c70c36365a3e4c5e30f8d133626690308f5b1eb4635429583ea080c27d829509fa10a23e3c6410c0508061008597091606d23e2c3ef1e651f0e30d86130b99062e0c5818903691f063d08c98827f04fc0da47bf9bde0d5c5fe47bd9b6e09fc65d47bb86ae2e9a3ccc7991bf51ee66f68c0106a637921f4c3e906911ede24c8f968f6b348c1ab8bc68f67002c3cb47b182a6055c0da47af84ee349a3d6c5b518dd1eae2cb81b48f4f03ec07881b48f473b0480e47a184e609dc6a2479fa03a446c337479d83020b823cdc2d504411e6613f8cce8f2f13ec12944c19e8243c426084ee8f2b159c7dd47938a4213c23c8c23f05851e3e1fe807e85b70b6c1074327860a0c9c226478d87fa13c20bbc17702e6007a3c5c09d06e91e260cf8f5e8f0f0c1c09981b48d0f09843438c928a073b7428183948f0b15ac3c1c4a921a5036606c823280b3016402a81b48e27014438982208f0304040da477f89463be23bec59f1a0d1dee2eb82f11db111ae0e88ef68043008423545e9804217a23bcc02121e913f601084fc8eef00847d74521804214823bac0212069) (ReplayFast.packedGroup 6 0x43dc27784c10986020c10586e9216e31f40d7836f0822187a374d0cf0fcd082e3c483b28107130c2b68a9921ee15cc2b3855506f210dc21084390f1206bc1d9861f06ee17bc04182cd0dd243147568e231c9a13dc73c8e5504151ba63f4880a830f030405a812f1da104d609a83f9030e13ae11f882488c7117c218c6131c8e213439784408817120481244058c9e0f0c1ca8e47109221343fd8505002213aa0c3c405030e10c40c38405081615c410d825a886315c4715440b843a10160c38135080a117c7154405826a117c2188187026a193c4ca88fb219e025448943c9879210142054431830e04d41e186e9030e04d41e1823f1c5610cc1bc85550432211c2188896830f15b40c383f90269061e2ba8135085e20b411f83ed21ee118c0c3882520de23ea231d0f707da159c54e8b33219e068c23184190eaa0dd41b783070132203a54ec9ab130a239c4ca904b134920b621581348fd337543f48ec51acd07ae1d083cc826b04d40f5864910f620b411f82a4905b04d40f5882d0b3e225254ac3a5036920b609a81eb001a148c54a821b152a2a84120823f04322a744164a95954614bc0f58135152a2a8e09a81eb0b56090411f8a9d1b56354c5f58db31a1a12e406e8f7f1cc52a8611f90b3086e04d42aa89db047e090454ed0b9152e41444b088e3116a264c09286d6952f263417a89c2952b1f0c4104a9380ce07247618c0e93b736cc6d58beb06ae276a53cc649001a0c9c2034a47870e14147494a2f80ce238a4f8cde51be20dec6fc413583d6139c2728649001a159c2e18327047227c41348429026a44d24f8c23f0aea0a9459681eb047e0a942b3800d0ada170c19385750c9215543bc8a79152608448678dd51ace36c452384f713e228ba549c1eb0ace00342e183270c921de412c4a7984320962534cb8b0bee2d02526ca4d14be17dc52d4a6583921dc240ac0911029298e1c089f094670dec519492f916a22ec6a788c08e33293c38c8d0f125e36ea38cc49f005239ec55c86e30e32344a528c8b5114e0bdc4604a4f97da2e945688bf0948f2e9462c8c510052224a448c891174928fe0178ab91467373c1ab8bf08d3f1a7c63043c99b7e0f245f64a2f997a09f46e149f1805e2a82449c4f715411526033854883d7100434e823f048207aa3fdc6130882391c3fd46e98aaa38ac86786e88fcf38c43e043139ce20cb2157d051132222d44f8851883d7209415788bb138223b44c6896b0c720c4c64b81ea855f2094828899111c60abc4b044df9126261212dc5551ba6345424d84df0fce096a47fc5550dd11ede32188fe8d3f2e9462c80290f6e312a26fc69f0cb6137c25c8d54945b02640da47b7897231843db8c58942f270c508d05113251ba66e98dbd1aaa1ba462f4a0b9042108c86d4a0984ca09f46564a078c3613424edcdb317d636ac6a980290d69211e6868db31b56211c6a9497993b610fa44ec1c9037e2272194c97906512816008866693ff08e460e49d192ce2f3c7ac89d093e3392c8958fe3019625424f6c3571a65276e82488848ebf1d7c0634971801a1234770429b85360a9202ec05d09e524f64c182b3133d24be27a86a091f723ec6de44cb9796132a486c1d50ca23a72407c80f076522964cf82a912c51a5634a88be901f130c407488f8766222606f8f3c89971a741a385b109960a7a43cc55101c208ca434c56d0aea31f241eccc31bba09ac6c242b585aa05f2153c2a711e20aa446f42a7856a0a9a152cd830549207609a82688fe33cf400991348f7b1ef4686435d91320952164d0491d25005600a830705920fe41ae46cd8d9a260a1aec0b9221600540d98629060e0b2403f81050766086c31087c7034208640d4818d05460fbc1828307061201841ae8a0b125d17ee8398315141228b2103d08f13fd053617382f513d9005616585c50b9602e4885807f046e041408080f3048200e410d81e705460184160903b188a4334881848b10d2114444485fb09b205441fc80150fba12cc452820720a2243413e814c817302e418382c081733c2c05c44cd943227c417b893c817302e41654389923241447ed89c0817301fc1c4823701ee31142e488790b9201fc160859f071208dc08080f301ee433462280b908e60a3c41e87f1103902e6160807f046e03dc8668c45039e109440e8c4300fa133415081a5017121e611086030a16281241ec28f036a1e6c0be481da196101a1b3c9a105ee247a1aec83d06ce25c41ae881c907b20f44b889db111d0e2650880531b2a01fc62285c909fa0fbc503834d0bd210441c483748bf7172443c87ec86cf0d9c2fd4a1187f2172c15190b9141b1f74259827b09c5282e828836692df09ec84047998f323482489c5791c8e409a47fc52f20f615e2343cc8f0d0d0ec669483b08a97069448943af875e44342a581a28d83071436048898b3e0a848488f288a1f188c28746b989122222266c4cd1e7e432435c844c9133044c44c42a591be0a94471480582361a42133ccc31a2e099c6c24803900620141bf838119b12146282836e822b0454089885104a11fce4ca89a909b626aa153c2a712dd17d66969127188d141628287f2802b17d482889f911fe005449a45098a0a14243f647a389ee1e8a0e7c1cf1ded05360a681c51fd1281e7cf8fff0a9e006a412c82505620ad44c84a058bc6)) (q (ReplayFast.packedGroup 6 0xb9c48d419f833e32d413e8da2833f098c1328cf28323069c0cf818c82d7136c2ae87490b7d05160a2842b02d5015e18383470c3a1cbc2d883490906015c16c416b88fa05141fd83f9058e0fb405c85331c0a05ac10d8a01032213f41838625068e0e6c0eb44fd88be241a23ec14507f21c3a1cdc319062e18941d483a708ca0a3e147829105b20cdc0da42e588fa1d3a130ca2505f2250a0b5c145085605141fd83f90a220b2c53f8235085e14c20a2c1450b9602e4130821b073605ac483426184c208f41b64261828a172c1c6864507360f2c29981911402087410d82150172051413082370d2a03d4083851105460af42cf84fd0b921ba444183a705c91ba646d843f20921ba227ec59f060e1efc2e48c8d09fa0b6415046958d2a12a42624695983a1efc60e862484c309841ea439b828a1a5411e82350b4214444a688e5133a0e6c4cd42ad983a07ec2648055076909861c2821507a6091443c87c51cc105ae743827b0e31051634f838d0a6602e410a821b043a28040c883d51d0a08f408380f514fe0b0c3c382ad028a073c0b582550d0d051615190b3058604cc183880b087e41240a28255110a1eec1308d1e8e6314fc3984685902e18c431d8a3081b7036c34244fd89fa154c22645338a660fe429985cb04361d440eb478ba12e14fc4a547518a661e2c11e85370172086c15190b90bfe1d423c5c53707aa1a7a3b5c44121711d461e5864111060e9c31586448e3338dc70a8357184d1a7e10d81d68a67086c0eb845f0d3e381429385370a6602e4006821b07aa08dc11e82c3060e168c44185530eed1c3e1fd82ca8dd324c47c69051212e14fc4e582ed12551a7e29b869f047a10b41ea469f885a1a5615190b88a4b0c2429245a586861692313c53f0a7a2542312c08304f6181230fc1a31529149618185248a6314c44ca461384f209ec6704531916e267448f899f13d62532296c0851205129611184a48a4b3a8c12244638b063f2216cc1b505b20d72218c48b0541105e06c824485170a2c754420b841609121c9c39320e510164e189cf13190f1e1c283c6879b178c3bc439b992e0b4a1c9c7510ab90e2e619837d199902e605c8f3a86db0e341ea40b9843602e21b3c15b055d0c4e0c08710855f3c3400a40b9847a056c05c42ad8a0206c2142c61b0c46189c118425b8a021e2a08ac11504a5082e43c86b31cc1075e3cc896f1a8a09f464c413586fa0e0471740b78626146a041cc151c4e38241aa8e18802f005c1fe8134802f003409a8187002e04d42978643010620ac7a04083848208fc041801703ae1edc297845f016e096c3878285109e090c85b823900f2082c053869484171eec42d884f055a115c174820b0e450a161e483a118ba42ca12dc437002d075e00b813503ae08fc29790c520523d02105c13b0725075e11f8017016e020c29786e903ad07ae48e80a71169075e86788fe802f02dc04181350482003400b857103ae07ac715823f0a4a14b410590b7109e1a540538f4a83d7005c2b880b7010604d4006823f0a4a14b410d820b218a096a0ebc531002f020c09a8285002e0fd43278462802f0a1415781d7047208fc1208367016e020c00b888514a2209c1b680a70bce07ac1c5436d92520da617a891c802f005c48387bf0f760e8467f4367930a269c4d68f5712410abe0eb8083026a08fc05b8241050a38ac1e483fb079a214c1d08c5c850b04d411f83fb035d075e0418135047e0db40eb8367077208e405b84050482005c4428a51055e084482482851e82186c76d82e2850b42ac42788231f7a0bdc38e894b130e25844c58ea50602032c78482850ed50abe11f8083016e088410282af099609b430242afa156213c4118fbd05ee1c744a58f81130d005e41c87bf002e132c8558695175e3bbc4a582af130d0d9e04180b7080a04d41208849072a11047a0835b066642ac34a884f104629941b3871d0e520da438a86d50e4e1f344c5438b81063d2a0ebc083016e0db41bc823f0aaa075c715838b0422276c44282cd070634141bc8a4f147e008c65e879d1ac90e2e6828e2b07060de438c436d885608fc0d74367a1561a54427882314ca1c7439486f90daa0e6c3e68986865331fc1bd8c74855f033431241d78fa21a7a05bc135001a243415780b70a4a14b41058e42816f020c05b82af026a24341b381d704820254063803b0cce24341948821001a10fc2578e430e1e3d041b685a2865321241944367810602dc1578135121a3b6c1b381d787ea075c327845f086243848624367921a0e2c1b388208727252c7ba88b4871720441b3c61b06533d0472140b7855e04d44868edb0146020c006838f07160e4c30988491e8202dc0618213025e0b8c3db815d109e208c44281d7082e0ca485542af826a020c157821d121a090430f809506ce1c3c1d083c90dd3117c85c43679c56244c4c1864306ce36c230fc90d0c3e117c10c90b3217242146828a33197a09e4687461f9c5623ec4ca42af810604d448687891db6028c120800d0aaa0de41c780b70a62030c1c589db0c2604bc88782130472057417181d7055e3e32041c5750105097e31b85b684bb097413b825f195d097666a825d1b21061e0c386a689df075c870448d891a180a105c5a31e8106be4c188972175020e09a83fb0f42084425582190ada08fc2b98567026a) (ReplayFast.packedGroup 6 0x2a02074ce4b01d10f3622f83d88797056c00a43ab8016004c03d40e3809a038a149c29303f90e9e2b881448713263c82889be86ef30742864375981237ac1ab8e00866f14fc41b42e78c1e418a171c64102a20f343e342db8d2a347216ac4c70755022e59584e0803b13c44f2808b0952159400e85390eed0a661c490b885130a644f38f4e850b17a41a641d383a606d2141cd3b1a59079e141895e813b0e8c036c09d00da0cda0e9c09b066e142c16d416d86920d1c003907882131c4448f40d389ee0422045c48708fe13b203ac00d05c501ce8238fba80db10541ba4057850a0faa000c00100e6074c02b8075017a1662000c057017a09041fe84f100ae1a9c03682a307fa0fec02b842507e20904072821b0876073c11e8211058619547d084390f5a40e4069808b051210240a684051f0641442f38919000105363df880881170904072814d080a3e0c82887d70bce246409a808a829b1efc15a85e481a719540f38f330fc20e9c3b484090a1e034c2028f8320a22464173814c81a70ad43f98cd11b1a025e1358e0080db074c02b83f104820fec1fe806d026643840fb82a3012e4444069843906ed025e1fd83fd0482015c03681f7087619540e990e1028a08dc0e780f50f0e05b4110850708121a1a036c05700da1a9a02bc05701ee09043c68057012e0ff40e990e103ee0fec15190b9043203fc1208e87120e09e43e98cee84cf0ae47a086151d39025e02b80f7012d094689482511c32127470b4251892a125c70d416b85aa1c3a084c49d0a3e39c4737409780ae02ec059800d09d201b611e864480af015c03681ad01e63bb2036c06d012e12b402b84fe812f01b403a800d00e621b41fe83f100ae074c1208105046e08f404b903b1e5211dc23d8fff02120c1c1ae8ee6821313c47218251219e3db441e87f3086e225c12e4097847a08dc082824107fa13c403a800d00e621b40e9822107be025c80a84d7212631f444c826680db01b428881d300ae08dc11e90e104820ff41fd83f11c8605ac85c406d847a015c0e982370c3a1e1c08483fd07f60fc4721873304820f2c1cb84f101ca3bb435c87f30b922fd46df8c611bb601b40148e651b9d1ae62788c5d20e20e8435c473383a61e1c42e82948c3b015c76d426791ea1fcc13345c991ea0f243e0405782b6015a1efcb4115c609e455d432988262202173c3df065204d609a837f1c190b7e15a807704f62bfa119cf33046621e482742b590761cca000c61d056a0b7c01787611f5a000216fc61d056a0e0416f4001a03a00040c08ca885bf322c1328c52856b33d471d826b1b490a563c590b881a7158c75185c880af08f402b408b81161d8401786e30cea40dc000818119d1022e66e827d1c31015e120814501160a8c14a8057042209041fe84f107f60fc406982e70d720ad416f889718d60e046f342df92f21efa069c24107fa13c41fd80e506f2202c3df80d3059a221215ac7d7112e37fa02bc3fd04820fec32a8645060e074c11b815507e20a8c79985c900ae158c10883a70ed2186c14882df110a1ef214ac24107fa074c0a2815507f60fc404582a3086e084415a82e70d7209041fe84f10ed60a54635476b8ed60e0470c8de704fa33723b5cdff19ea09f471d46b989e21ef485c85e706261fda1bbc4f107961daa173c24109e203943e085e70f7e1fdc069818105ce24da15ac645060e090415185c90ac60f2c1d082b510060ddc03b43df9ca604d4644437784fa1ef215ac2a321650a5661d827d1915034e2f387f700560eb42f387a30fad022e11e8645060e090470281d3028a05541fd83f105460884069808b04820f7c2e483cb08821f3c3e0408b848205140e982370c8a088418383fd034e1a1c44c808b05221e6c35c870a81a7217418381d3095e0ad40da80d301ea0a541bb42b583a6069c21082b50d0d1f8e2fb87d6856b0c1c3c3889901360ad23e9c91905e61c423dec8090f7a27044c689bf10ea1f4626d90ec8f171e2c82888868f17255c4da896b223e26ba0b5c16b175e41443c5898e82d727044da89bf0b1e05aa3decbaf16ae26244c889191dc91ede4ce851713411ece4df89a70a2e270a08bc8b9117a145c46040db835a045c06d46e98dd2325c47642079bd636241358cc8829b05341034797847e0b2a312c4f714c512363018a07091918766f38e1904ca366a2fcc6250f2d0f5e1eb88d88b7718b42fc44d1889a13442dd4601828e308a1c5c38b1991149e29386010fa50a5624482948b4b401c30e454f8a9e1692342c4530d091ebe2ba8e04839f02f40e74201870a3ea20f0c60b03c107a60f482008f5b003443e479d960a1eca281cb1d10650a56240850283db07b414a45d3801a174a04bc09710811e663d68c568ea3030c01e472f8fc6379a1d8c3b110f1096e12d8a2d225d13fe27f87190e5e1ebc649472f84e209bc64e44ff8f7a240468d827d19210a1630a828485c713fc171471984e609b413a8cd484bb09746c0470f9132093a374cc9711390ab63598e610559120e005902d090640ca1b6c45f06d91a56664827f1bd51896182824e8c3b0034553800e8b930f7c40645bf86a22f922d8cc1718420d44606450d8a1a1872299ccdb19de0d5c5de4531934236644cd419f833e333c6fd826b1b1513f600481f288fb249c05388be803f02d4060801e8737))))) (q (q (q (ReplayFast.packedGroup 6 0x2e520d0c02f0702000c5898b9913b22d1a085caad040607d431086290366186418383030352079c0d0821b04220b3c2ba8af3020642f419080e50002180c26185250f3e042c5868b0b162e20162fb88068f3f0c1c1818b3116da0d4c778410b8702127c1018045005e0c7c1828307010a40743cf89030cde042c1a9870904af095c59c8ffb164114960178a4914b6293424f90b4859f2014404820303ea079c18181a1061209147908016834306840f38ad5060e0c2418182a5000209142ba8ae283cf0c1c18181e683530684402830706062b4c53b82c514e606a40f3c5cb058506a61088a71059e080c182830703ce29d20d0c1ef09fe06840d487af14a906a618183ca83432014030880b0c420c140d081a906061ebc2928b41031a3b84442480b83de13fa404c29b1d4520160518219153d1fee120800111dd1b5e25586d68d6b0d5c35a402b805600940198ba88207040c12241d183a206323f8cc73030237923f4c2111949114622891028fcf18ec0b188048fc31efc3dec08304fa1fda115c53f045504d609a837b1c3204d41bd87bd04f6379a3e9c01704891ef609a837f06f634bc10c8c74826b1ef463f851102691f3e2b483d48f7b37cc674821904f234f2227c00d089d1e4e24f914e8bcb03842f24173860a05ca133c1d504cd0b6631082d88f1b0e0c19e40ef80aa03ba3c5c29b00fd17ee74585fa8ccb1fc4332461f8706187a05bc49f016d0b662c182d8875f069c1d7476980c2061a31ac6350c5e28920dcc1b9037606f445047399a8221bc69a467f8f7e20fa1b4c36913260bcc494456f8ade350424c8d2c8adf126c2538e1088eb08fc85b42319c223d846a0406f99e633843c58cf904622b2c037837907020dec61f8ced15ea02545c8866717820cf467384750f2633da23ac78b19f2338410c905319390cf61d083cc80df01bc3de873880df1ef464e856f178233843c58cf9093e08c4655833d194201bc67b84ab043213b461f84c319ce0d4c33f8cd480df0114014849f09ba0d5c25c86d90d6a2c0c03784751ca215640e08b251f850cf62b78bc119c208c43de8c9d0d7a33dc26e86d91cb607d419e8ce704322f2c3b48c3e8d7b12ac262433d99c21e2c67c849f06a61d3436e873d0db21b9438484f7063e12dc19e8ff710ca08642c98c3f0f1a082476385590d7a44720ccc865011a17440cc47c1871e406a3decf6119c11e8e1d08adc80070d5c24c80028f17086c118876b828a13fa3b4cce1072e0e84676837d1d6516361fc84f084631e2c6558769193a1dac2c68cf904622f04670855503ca0d5c3e0476984622f0467985750ed233da3c5cce10b1a33e41188bc10f7a33dc1ab8211193a06ac1098c3e8e73084464e458d8ae233ca118c2310adf33843d18f61193908c667082410e72339c029858d046230fc01b90dc846300341c08cf919e615bc11847398f463274670878b19ee126c2aa83510e7241d2280c095001a00dc2d2804f025e062a118c37915960df46768b090a020e848a082308f8333dc3dec57519e51eb60008a7e8e731ce43708fde8f471e2c67b821b19f21254108821919aa32ac61f87a319c219fe33f807d870201f23d1c03900f6014c673878b19ee0d44670478d89ee19fc05b478b99e61e1e2ba878189e20a6c3c7476b843230fa3b4c9ed19c1013e83b8b7f009a013c0c54767883210020f6ce7503da1a72119cf3310f2439c11947338d560f52397ce591f851ae61018ad514962b6c2ec46a980020b2a27dc72f1b55045627d81148ce313dc73f8e78889f05dc76642938c3618542278292895b43e4371449181ca124401f87668927014408c406980d21a1a10fc49b043e37020fcc59f1b2d01a6034821918a901f619680af0db901a635c8be91e42369c01c84ad1e5236a46ce849300d200bc03d807d00a61b6c80c8da080fb196c3548d9d1e42369c01c86711b0e01ec02880531aa236840fc82a91fe901ee03d800100f91c4601c8e728d731ae403487108d73084435c4711843636a235ccd63004636446d1821b1b52367424f80af0dba13741968da7095615d435c46f58956434a36bc4c30de91ae61a984ed09863682001cb030006240a338c21b0ce22fa436b87111b4e36741a986b88e231b5c3388be906ae367236bcd91043232e46d48c5500d206046ce849f006202141088d628d73368434ac4ab0986410a338cda905e2369c24a8d911b3a084410c8d6318aa01a401780af0dba1d82178c29b1e7503ce0798780815f021472786710e7a3fe405782f122390da617c8368846308c4142467f806600bc61f467787aa374a322ca091f36331a30ec97320a225ea2bcc6430af1184e0d48946882f084420b45b98c7216e216dc61305b517a603388b88bcb08cc730428f9ffa3e2c88e4115851e0452021c47b08ee010a2e4c03921b916661ff83d48a1f18c428786d68a3f1c8c0cb8f268a1f065c78e450d877a391a283c1271f8113a60e1858f056e3e1a270c1c100ce18e415b90f31e590e7e0668e3d073e19da26bc1c100ce19fa263c4c70c762f42263c9bf0c6a27020ffd07903fd121e11e896488ff08f43aa441586060c1c3aa429b9e420a6a204c275226510164c282b111cd0a6e1208e0509fd02a614d8824806300bc0548f7c805b00b40184015800208f400a43eba12a0b721efcb7b2046) (q (ReplayFast.packedGroup 6 0x104171428580820a1208ac04102290076020801c82d701040b5436d80821c3a1b2c04109a1096e020825a86bb01043af433f8082291a0c5c04103150cb6020835c86470104284431180821412184c04110a10c1e02083e8860b01043d8430380821fb202cc04100b10bc602087a685cf01041ce402180820082167c0410ef10b160208776851f0104290425780821dd2116c041080d0896020872a8413010422641b5808206d2101c99b133a080c10488b7039208b44ba82251d6d08b64cd8209116e072410189a10d0a1dc44cf899b0e3e1d0c39285d7133a110c11682ef1d7d08b62eb899d0b5a06a411a894c844b20043fe823502522532104c23d0407266c4c182030002430c8284203930626844cd88b71eae042410180a3041225d417588568413260c4cf834f11ca073477b4203933a26844c1899b116e3d5c084899f069e23943ff90b914260a8c3b441e9887226520f3cf611979074e0e08f688333055c16c412b983a428c88640fd8bee020a077c0830fc61efa073c0d900d209f46588bb306ae32da06cc26304ca01ba069c9191305012e020856714f1012682a84db05cd010e15b8310806b01040e687aa8063010c0f9402d8a8e3e9c447400f9992333c0188bb701a6012c6bb80d919a2324c0738ccb06a200d4240832b008200c45db804b00a200b4669800d06f20dec1c08ccd186600dc0248095001e382c09780fd0c3d00d602080d919a2039c665835100622edc025803500a2034c0168cd3001a3cfc0778223045a32940958ccd06560de41c08c33006e025400785a501fa07a2095c49f06f61ac439b40e780622edc025802d19a6133c60e87a3179644241118ccd072e32941bd866281b300c45db804b01a600b46bb84930e25012e0188bb701ce012c10884ab0072034c3c583ab0f2a333c06c913f0aea4512025c031176e039c01c80d319a2012c1a890dd1995012e66880e7051e034c0188bb701ce00e486e8ccb005a334c24f81d3005e0cb436e873d0dc619d436c86e5193e12e40738aa51552012c19f87e90e1200bc25c849f063e13dc73c8209091e4074432911b223a155c2ac82250376164c095819883a7039c0168cd307020a3a073cc9301ce34ca0dcc6d90ec1039e0188bb701ce334417884fe81cf324c1a88ccb199e079c7b0403180c2074c649803106a60d5c6658cd1199e1a5407380170371060e1f983d281cf15d435e4031805a334c24f820318660e043a686dd0e7a1b8c33a86d91cb61b940148aa51552095c66684f5010e0d8c81b8793146e0d9401880cd0a7a039c31781650baa060c344868d0df21c54330872d0e960c8c78183e31fee158212bcccf005a334c1018c3307020e0c4ca420383a6086464941d383a633441ab802d19a60374195866b058a332a0e9cf6101a60de466781a188be44f2069c02d19a60394664849f04ae324c1018bb701a60b2466540d38082080c5db8237047a095c649802d19a6332424f824101ca307464f85d9199e0d5c08380f501a6334427884c313ca171c2e18c8d0342074a164c35320d90b160f38cce84af0b1412b8cd0858b3324120829b176e06e40168cd31992127c0728219042230cc65283810a59095e1018bb704ae0a3e10c8c3284af00b46698cc90702127c0728357120608440428ca48407041466741e7999200b4669837b0f1a33320dcc35706a6334437a8cca805b00b4668821b192606e45db80dd0d461b843ad8cc88373079c667402d895215b46648ccf043a086c0168c93094e06e414d8f0b0f0a1314278909f0b42332c64f84b1048a012c25241b9843608742b68ccf008206e41c2801c837333241c58bb703720d4c2b68ccb09863a142e584fe83730cac64941a986021cc20d0c5690aa5042e25c872e81a7088407f824481730b2411040b7837222a41eb408b89323e3a020c10b016e02e403080410342039400080d300c2080c556830706060d5c0458ee30d71034e0698b2e8083042c02081a9074e2e1a0d4c041016e02e455689ed074e2b8a05cc0410352095c0a2857114aa01040d480b904af292c59681e7820a06ca0d4c1a9060e0c0c72141a987fa06a20d9c57106d906a6151810b163a10520d0c20303ea0c2418187d281a72c740008414816f086c020408b808a00a424c84b906ae022a020c041058a2a7c30c86210c060c1410c821114ee29cc5458a8f130229c2020c10b060a0c2405b90150422034c0208ae9173e09ec5a54041955a028c1ef802f008206843ef832a834309ec5cc89ed14bd01065738adf15ae2bb4520835709ea0102069c0b704220c0c1e584fe816f028c0858aad225218643108603060a0c0c11081a1035200e41c080b716262e645a385f701a62b0a05bc381005e0c2418180b7161a2c5c2fb81b3048a1554236873f0dc20cb41a890dd162106ce1838303000200544038b0a816f0e0401780b701ca041453480aa816f13dc10184b9070200bc18f81e3060a0c1c1848303048a155428d8671016e1cec2bd83510e120eac86e82568343028c1108aad021644a430c86210c0606840f383810366292452f8a4d01a628ea0d9c381005e0c1418181b316262e645a385f7051e05fc44241b3870200bc10181f50c5206cc18186b50aaa040a0f3c0a30c3218843018305060606a65a5861311090686894820301ca149402281a116b6) (ReplayFast.packedGroup 6 0x86c0f38c9085bf34cc648429586ae00a4256832e80fb086c10c8211198a32ec6188ca3093e01f209cc3d51981012e27585670ae6003415184e509ce0b7c193823902720a542b3800d064e15cc167881d009504e6151823f047204e415242df848201fc2b982a30c36167c11c8871002d09360068523001a15b4445424b824e0704033839e829b14bc2bc41138a860a3a074c1050791037e0e4804881b7404c357407380e60eec07f829b20ce12fc120909f047a054419c837907b20e8c12080ff097e42f484f82de80e7090411b807280bb004402e405b81d2146200fc38f003e0fe41ec401f843a08642ba84af00b615a440a83bd0496171411f8303067e0e3c324800d0cce0ed41fe82c1003e0d841b2401f81be069c1e582a3087e030400f80db049a044c0a6433f849608642b4821d0aea08e41c7805b0c9200343e385e120520cfc1e684af076a123406f81fb06c30a34343435f93420bd44c1424b8496005c1fe8f0a8673137c41a4331876a3984444429583fa1994214428587de0a52125c5750aee045611c80b48227220c7c140b58b9a1f0c2cf8870812b18dc7e2405b871e0fe41ec83a90482025402d818b200d02561c783f907b20ea41f78f33048202543248285002e09041fc87cf07fa19240068219047e02d412581150d0d02d600f80b501820cc4089818a866310c416042fd8ad20822142c61b0b3a0a12170c04d07690a1e143891d05da25ca143c2f30735083e00c824d041d092e23481de806700cc12541a9806606a210bc0331cb906e60198692834300cc33041678066184204ac08f006b03e40068095006e04bc84183fb006a0f6204ac05320ed023e0488093073902062bb820880670ce404082fd03420a1c1af8033012a1e34333808f147a0d4c559408f83422bd40b38445011e0d441a98a5914ae0a3c733827f0e0a290c37384ab05c23ba4522408f83421e340b3827d167500ce17e808106be059c0478033156e09fc10c8ae0806700cc198408f83722b1c5be81b902ce11145c78e670e0e1bcc13f808f15d6085c58a435f834200dc07c804f02a6055c0c4835c850f068422f844708860a1c07c804f07e22872143c1a108be06e40b3844300663c141af8b690f1a2854143837b171d0d7e0b380331e0a2afc3bf86d90dca113452b4033805200cc51e41f181f2013c1c583fb074a0f62040c08114f6299c04081b9151a00cc0b3833115060684222878d14fa07c45448a871cce3c14382827f06a61b9c5358a3905c20a6c6bb8a6c86630d7c3778e6a85fb068404081b902ce0de41c78383151a29ec541835f1cb61b647378a668343059c0d08ae504f62d0a100c0f70b490686040821915090206040816703722e245c28b59005e0bf2040c1670c12111c22181a1093a0ce40178381066239ec10086d90dca2de41c1845f0f1a289c5b48fd907de0fc40f882e113ba28ac04089108673059c557827d16690bf61c0833085c311242238e76834306e45ae81b903422dbc0b384a304021e345be41a1805e059c25181b905c22e5c17e835314ba0a6c5c783db0cbe1b7c73d837903410bf60dc802f02ce3c145c742e1805e07c40b342879e0a2de2100c37d14a60d820dcc21b037107c61a8876e837306e40f881b3168507c60dc816704f606cc57241b9843609043b5416782ce2e8487d81f103722bba0f8c1f11632059c10a8ba083e30b845c0828714c22d841008b75089a1bac35281f084030a1c530816717422e3410083a1002241044f68b9a85c32d841438a6102ce2e845c6837d06c21bc472d85710dce1b6422684dd16ea1e0c5cd428782ce2e845c68b6103722bbc1438b8105c20de41c88a9106c2396c8ac42e1971a0a1c5c08b61088e110c2588a9106fa041403f89a507ea269a143c45102ce2e84143821b15dd0a1e5ba816717422e345b08449088e0b841bc8391070a2a445c08361050e1bc41a886e7173612a42b584c51cee2c1a170c16717422e341708b9b053615ac17e42e196ea2d841a883390dca1b647ef4287894e0a1a0dcd0fd02cf2e340dc816717022d841708aef04322a441c083a1091e11241c18a0e82cf123c1708aef16c2127c1438166891f06e41708aef171a1b5c5cd848f14c20d5c5b0448f83720b845778b8d0683014c388433b86c6395c3c941b996ea0cec0dc8b9b06a22d820dcc2e115de059c5ba833b037229841a98b6083732dd41708aef0892111c01c829b00f62d846bb803f160e12f41a086e503710cee1708aef094a298419d86e50db22d842588a91005e123a19dc0390892111c19d803f00f512c617090fe865f127c19744a585c22bbc0b38449088e011c19d86e50db2008c5b0848f893e40aa228c78d171911362248447008e0d4c19d435f86f60d7a013c0270b810bf63c58599227d0b865a9827900dd092e12585d10d89078629f80cb0a26145422183991dae3bf4011871d1d4a1b1c75d822b05c23ff402282fd0cde02340f0441590922252203c4d906590fa668783811a31063610989df0319065e0e390e2831300dc0c48224806b00341d48053006900860108348829f019c0e087210e461a0c09d814f032e074a1f1c2ed11590b460b182d087bf046c00743d7989e0e046af43a7847e1cca020c04108a10e760208812827f010409f438b80821402027c041009d03ce02080f285c7))) (q (ReplayFast.packedGroup 6 0x15bc3ec84f908dd0266220910d01ee17b40684095888205a422080f7012a01bc0808f6d00020fb4215811f18fa11843b3888106120dc423980f3052e026208fc0012149034611e800100de09047b6892d088205a47b6802309b610ac45990a4812b00047b684410072025442a861503b2209204ac0951ed901be7b6806f012b000423f406f80023e9202ec0cb0129010e021815b1bbe01bc1378e0280873c2c71c4021847a090411b83330002047c477898f12b2070c02e83bf03b60f1426589b112da03447ac87010daa06e40af802105ce0fcc50080230876112c498804280bb090411b811f12b2263c00088ef183a0ccc4df863f181e1c8438e870d0df23d644d883bb00ba34ac12e405d80020904477878306661a744db812707ce3aa42c5802300ba365c500834c823f08dc19985110396047c4a58311128a2632188c5110666072c1df83110996258208fc511046e047a188c2410f0614441df86270ab6008c3258502823f0ccc11e8c1d023e0aae1df83c50799047e0e5811f038600044ab853f11ee42a208fc1c308b20d3c1699051212e1c8401182ab0c1e1c344a482690d3a047c1f389528397000446e88e30a7e426c3a787250dfe0e6c1df88ed03963ada12ec241218103a600082411212046c49d403181d23db2003c031000e120a0f0c1e104b90a7e27088ec852b0fe401142898f9a1c5c393424f89763eac114418d8ea60bdc7ce413f86ca2092060c00d0622061c0a981cd1d3a185411a828901820a7c81d84931e7e0884240818c818307341888001001a061c060819f0622000421c83a681830eac14a824f027e11ac0608224862310e41884263812e01bc0078265196d025e04b8d8d04fa01a204bc263012d0c460e6831103220ae477b836d047e0fec00083d5033d0c461fd8001047e03141ea821903ad0a2611f8145001a05a40c342719f723d02115c7bf0c0a09b41e441e184e21912036c31100d90176003805c82d7041486e40438386010a09fc1a702d5026604c813e81530a8c054409d862202720dfc133051105ae0cd816a82d3086c0b4815b09fd05a61578340822309043c740cf9e66005a03cc99d072222dc48f89950c6a3de44a6402380f2033c4ad802302d1033e11a8078804701e4088899f019606fc47880cf139201e401189c10aaa18bc1ed84d6837f008c1fd89c080f3033c03c8023138210bc1db417f93e63cba03cc079124e008c21789c080f308e406789c900f226ac120817f08fa264417b8633117e2a6c4ad40cf804610b44e0407987a2008e01180791392249c067845b12fd05a611e88be819f008c03c89c9124e033c7ab8990819f033c4ad881f103608f445f8339022308fc4e240cf80f2008c11a8239076d01e6011892700f226441798eee80f3033c45f811100f2271440f881b046a0ce44ad40cf847a264403c8023124e06fc2298169019e17ea0b4c23d00022092088c97f022210dc4d5411180f227140888991047a22fc011892722be0fd2088c023124e0ba477740798046249c12088bf047e264431f807912fe0ba42428f2a804705fc40f881b087627243188417138a0dac11e8235117e256c0e48301019614fc68589ab084e26f43b883991dae3ac480b871d0252008c24a81e11d4a1c544bf8ebb045605a42068085015e01140d081110cb90dae21d836b1391105e21d89c9047e0dae1b5899087a310ac4e043b79392264449389c50862267c1db800111e210a417b81bd07d6105a1dbc9c513220bdc45f87cd07a23d8c36989b313561b2420d83b7137a1c9c7ca82448863249c4c889c91eae2702214c9c91322249c17b84291dde2702214c9911392271417b81c308561fcc28b89f31e89105e11b895a87b70f6c26d86ab0546105c33c86830a0e0fb44dc441783a6032c1fac23512b50f6e47788f109b623921e7c8ef117a019c4ce43c78b0e16ea125c24b13490e7e07b808f21050d0e4fb82f31285096e12d8d29044107b62658f33068607b219aca2120a227e209cc3cd1de2259c1208d2b0eaa0f1442f88db1d6e1c7437c89d1066a0fbc09c8969055626221cec59f09e5053e0a78fe0873723747ac88e887231edc4ca438b983a13241d942e180a60b82028c03900a201ea1bec3c707650d9613482a486c32ebc12189388683086c27f433f801a149c2ff8565051d0ce60948efc865f185430d86231f9208b2138c27104de01ba193c9950bd2239a16fc23911850a56127846304a5082e13c827b00dd07c6327850c83cf1a1422e413991d2239446e88eb223e237a07cc8f311de145c473407d9872336c1c08cf0809f32f4660804f198a01f42b5838d003901f6661849900fa30c40278cc502722ed43ad86e30d4a086c5378c9080fb0c9c027c04f176a03e4661807d18620a540f340f9998201f461880ff0aea1f02027ccc100fa30c41c780f905be330c0f8804f092615d4109913f079e1684878820a85bf330403e8c3109a603e410c82de80fb13fc0178cc100fa2ed419c8105007212ac2ba878b098a3eec27883ab0b42105a03ec02f19820cbc66184ab0aea13b42618cbf06a601f2197c02f065d0ce6661832f865e01f216fccc3006e437465f835105bd0cbe660835706a22ed41a08cbe864f087466241e78432324209cc1e7065e000419383fb02710cbe7858cc0864f15c466041e786f2) (q (ReplayFast.packedGroup 6 0xeec0d682410112239c49089770455022618481ad047a00840828089062e377c6168e1b0d520d5c2e58e3a81130c240d68313047a000415588db0482242446c88fd084618ec75b82ed02c6241438f85db1d3e17f41bf8088862f08f400082ab11b60904189890911b223f4211863b1d6e0bb40b189050e3a1a442ed8efe862708f400082ab11b6115c38f8e9f12e60f8c48e431181ae0d6c1bd813506b201cc7c84309a0a206b20e2c43703890a161b7837108f213f2115d05113f61f9c4f142298c7620620e2c2ab07b106b621d82ab000206b4491811b11d906b6027843b047a008415586a90f923e3400740a9847a0aac0008241152e263447689c3045201ba010c021095208540a2800104820c844f284c5047a071409f80a9034a06740d6832d1d9a0a120e2c24100421e0c0e28105028a372c10d8b6b04f61faa0e2c021047a090426985110556000403788e51336260c0e28392804308f415580212172051408283088043086c11e8145020a00043ab802104550c2601083c885f728a482889fa85eb14fc0b34285895244da09cc2ab0776000409c828485d7255c4c68f8d07d50b9e03985ec8397072c03742d58516080a162c001047a242a15ac8e702362482154c9a70eca261214bd0b300de145c50887b28517136c011428980023bc2137cf590bd63c22136c1351c0d0526033814884bb08840088f7a845f309443f8c008453070c0bf42178b5e16cc2da8216844b379466d827d1c29083e45a8a2f1305081e17a88f2840b0e043b640d9847e172c3268e9d033a036413486bd09fd03662e5823f0c9a13fc0f084ab217e1e72034c20701b201a413e8cb083bf0fa462041db87ba0b520ecc011001201ea0e5c6271d6106ee46e9057113d06d662e80ff11f505ee2dc900916a1042611b810881d7083c385409590ee3a4c4f84047812a3ce402380ea82930724607851f0291059e0e28eb081d718cc17d8fcf1d5213a42c78497201a12dc2c287350cb61b9434d80eb0e3615040b3415f939a41444e9408b8972022a0a2c0ed0289055e18b81de824f0bdc4e1411f85f20f7a084c11f08761f1c21185e3086e406c1f7823502123e9c8a08781024e055a084c10902f1055e0ab8c7d1329055e1908219154e1a62093c2870f71047e08f909f0aca166c162411f801a149a086c80300ee09f415a41099e660ec2079c20d10f103b62b8869e81930fec21f409f834e390202ac1fb00aa0e2a040c3d50f9e020204cc0990b7e2f9a04cc35306ae367a037c0ed00de271c04f89bf013203cc0118fbd0e3a1c7c7528743021223bc0ea810d05f2161c76582a90ef618342ea896d12fa26ec099817b036a03248248205045e08a44ac410d813e26fc03789c7013203cc69b80228213027c4df806f138e02640799069004503b604c806f138e04344c74099924a047c47780ed01e6027c04c800d087204241518d31030e0fc44ce84f107aa0f0400a410981da042208fc92501e6008c076898f056e042604f838881db03cc011809f137e01bc4e38099117a072406088ef20161c8c09d823501d903ce079811f00de271c04f89bf1f7a1c8c09d8109131e026445e81c9046a1684076c95901960f3c076411f88722492086c09f1eae26fa079c06f138e026445e809f137e07244d487710e461ca409d86d501e62494053810d0f9a263a086c099117a08d4898895881e703cc4c7810987fa027c4df806f138e3ae447740f3813222f404f89bf00de271c31880c111de445c4b68c85133901be04f89bf00de10dc21d8099124a108c4dd8165021222f44d480a7001a168407987c700fe0f3c1ea85df175a3a4c60f40f3886e03ca084c9251352026445e800d131e18fc84589310bc61f1c079c01d028a149a037c06f086e26a2037c0f311de0424151806f0636263a084c09f0132008c4df80f311de22f40848925014e3af44c7823500ba2562084c09f01820e22079c023013e26fc04c88bd0282146439086831a062674843843b0d7d027e217892507f20fec477842d0236271c04c88bd0376008c681862d0b0e2dcc1f689b68133026404f89250ff6070c07989bf020318fc08640f3885610b420c89a9138e26ec068c2f7051245c41bf8f70813f10ec0e7897d138e0bac2178eef137d026611e898e812b070c1458b5080df0acc020c3fd0045005622080151e763db4671806f088200e403d804d002a01fc0ab822500a23cec7b6809f02d2010404a8099048a040c7d3854d0c4617b44228f4101a102662598015088201fc0ab8039044a014479d8f6d013e05a40208095082a21247a080990a8e151442280d182be42da04cc0410882005479d8f6d00fe01440b488491e8215e442187dd0bee208a020c09500820054220807f02d2210c67187dd121a02642d0814101a2320c0c08b491c6503461a88c7901820c4a04cc5a11c221fc40608108812b0864506406f84e6138a020c3670881005622080f7002a0264079811f072a01042108b9c8083039422080f7023e0de4068844101e6005404a884300de3db4080800100a2010411e81a504d21f2c25988050fb9047e0798441002a026404a80f700de3db40808001023e049c028803900820e74243815f865231f2093c441002a138c7b6826d0fb9047e0008c4508810256220801501320fe411e809481e705a422040d189c6) (ReplayFast.packedGroup 6 0x29605280aa817700846fb40b98656348a059c2111add02c6055827f1a4502ae10c8c6a80a710e4054875d001a3e840298597007213fa029c75d1f4205c40a9807100e6151c08881cd00a60b8404f825b21ee010a054c21909fd026e49e90b8808709042e48219042208fc0288f2908f6044412083ab0eba054c03880ed01363d04773827120520cbc1668023035e0da400789330f3213ec3ed82770cb2010a04dc2410756022612981e080e70f6402c407184823e22036c0010f1d01660eb821901da01646fc8e3904fa33c202cc055044a0e0401785550422224c6538d7f04fa35b202acc87187209f4634403f814e3e62018c0ed044100a6208843e803b0e341e6401b9f4e0152002c12102460012001c02106c6455473e4001811200740308021047a08dc001802900620894120806f09e2134c4f78001007e3abc88881b700b2443400d828f220e0d6c2e7841104d201b44a5891d063a2632036c63d00da14fc48b89570bfa2552036c0db10be04b202cc24100de000c27884d3046e08f429d85651d62255c4c682eb12460fac3e48126807f189c06d899b12ae26bc4c6835305ca0b72018c2410b1900a61208e0500070084014856f044a022400e823701ca00ac0188357129a000c73487630bb20cac01f83d700da3a5c09586fd132d000e1128c471a862bf400140318056008400e88b3005208c2015c145068100a60108089003a086c10880e5044a3ab4014802b10ee31a40188d6c805703940108089003a0184108821b005200ac01090ae805700840448061003a084411e856321423b3444b4029844a01841ab8d751e9600ac71a401d803a02240108237043200a460e805900e6089202cc2370052307410c801d004208f4000824109e2130c64685cb027e3452014c219003a008410e8d21042608f405f80b3017a0224030824100b213c44f2822516e200a403880b90cce1f1c36640598042086400e8d21042608f405e80bb0112018439c8059112e42842278ecd034a035202cc241017a02fc11e821d0042086400e8d211a82022403087390152003411b80b30176026c07d82f109160162054c977099a1f243f9409b80420a0c1d78328803b026c05f80b301120184010824101ca02a400e8df71cd2126c6f691071ab2241c2ec401d89e2279400e8225012a27c425382c9082237b40ed828e8153003405e8089004208f407880fb042602a424d80ab2142225c24885e302e502ae1ab822481530904037823d046e02f400080a9122e247446b853f0386059c0968923056e0a52054c24100de08f411b80a90a7e0bcc4a540a9848201bc82e823d05e626341fc8021047a026c120806f043a13c471a8517085a264a04dc0bf017a09044908237047a253c0378995130a14fc1798021017e02f4490808900c23c942698906811300841128089015203dc00082af013605a401085f5219e0084204409b8072014414d8021000208f4157821b221631148678015013502a6044802100020abc3d08001188a0abc07b823d05360084072821b00a2442c01c82111d5a005404d8c5f0062359a04dc00105120e748614089804202245e68c2704f63002044c2190042309c25180e5175a084410d802f045e2f746128e91015501c61128d431a423514141807080e700840728cfb22723502036ce21183a357a018c02f0b1100ae042820480430084151802b0151008607f8021000208f40158031080a01b403b8277100501b611e800100621d5c01582ab07b202c408283a100da171c04182770fed01b601582ab07b20e8c058823d000200c4152859f00da0aac000823d00620a9408380f5016218ac14e802b046e03fc044852b1cda2bdc21f4031816200ac04482ab0062171c2e18073041203a406b8411087e073c04d40e980560aac11e824101d100c6015823d0556090401880e985520bea018c237011208f415580010482035c3c68031143e057c19a853f0a2e326c43040b18056022411e80210556000412087ad104a285c0118297016100ae07f823d00420aac000824101ca00ac07481310f5a44fc14c8c611b7e376c10280870706373a098c3ef005503a61f7882481370224120913f0642279403985ef051d00ae210823d00020aac21c88db077608dc04482410056134c3d7817901d2026c0e588f8813704140278dcb04fa1faa015c10701ea0aac000802b01360eec183823d0872022409880e880570084128843907760de407f8089047a0aac082800101ca08440b680e90bce020c3eb87bf0fee0eb42fb802b015503a644b80e9001d04c608287e081370aac000843908020eec11b80ff047a008404d81310692004c0be879b06ee04e204dc0210136157a098c4390556022411e810506d219fa054c237011208f41558001048201bc14b90b301524144471894b0d82264a074c8972232231c3ab8b5681af00840da4089847a0004044882501d202241518021055619043e4843705ce0f6409880d70bba041c11b832d0a5503a60008089047a0a92044c43b038a0eec0d6823d00420aac00088db061202243e486a90846013c07488c7045201244fe4229800208f446380e90556236c48e823d0002115c38e87150e421bb408d82c5120a136c0b290630cd20c44305840e81130c240d6823d00020904044893513c227d485088c70451022611e8001038a)))) (q (q (ReplayFast.packedGroup 6 0x8c03781050a62064c15380488143069405080c6819f075476d815d0142033a00dc13b08720382000c0d5003a000409f815f00363e9c1f68f328037007406a845f000303b40a280e10caa085405b81470a6a154400081ed0035035600e814507f20384294853501aa054c2e6864d028e055c0a283f901c214a429a80d502a61734326813e828f03b40a3415387f2038407680d9003a14d40a9415f842a21e20abc7c50001054e2628147842a21e405b401d803a1a7a09fc0ed016d04ee0ee81450ca63a7200dc01b10f104e626d9098826f14dc070c0ed012e1a7a00dc6b301da006c1568385012d00060768fa70aa2038400080968263212c00b407b838e01ea035c03f0f210006000806a825f0004107412b800206ea093c00106f902060008080824700040ab4079800201e2089c00106c100360068112811f000404741218002062208ec0010f9d046e0068176822f000433b4057801a015a087c0010755038e00080e2820f000408b410580021ba2081c00106b903fe000892e81f700040f540f7801a061a07ac001064d03c6006886681d300342d140e58002090a06ec001044d035e006817481ab003429c40d18002325a067c00d025d031e0068136817b000406340b780020912059c00107a502c600088b08157000445c40a38002229a04cc0011169022e00088ba8113000444f407f8002230203dc001115d014600088aa809b380c6ae84970215010e0c78d390c3621c2003c0070073000403f40218d3a09a4200400782b600e40288001075607cc23d800704ce0222003c03903e611ec03d804d00020eac790815b00a2010c08186231e820222001cbfb016e2e9c0588145180e1d8436e873d0702000c5e380ab004e12640038e790145001e0588003178e02dc5d38145180e1d8436c8e5b0156009c60080210aaa001c3df828b0132060c0b640078162000c5e38c09001e02cc05b8ba7028a301c1c0802f0156009c1358be1000e022c5e940b3816e2e9c0588145180e1d8436c87030dc20e04017831f0156009c0078c091806399c2be840301662f5c44984d510c902ce0588145180e000c5e380ab004e126418f8c0104d62f840038bd303c612e434b84f517fe0e0c69440b18156009c5f580b10b6a3022058cbeb00062f1c05b8ba7005e02ac0138c010042086c1088c0717ae0e043b088930db21b6c2aa8e5b0cb63fd45fe809907a6132c59186ab07f61d5204cc0b7174e30041cb83a10161000e3a280b70156009c04c86a5174e300422f80bd180e0e040d5800301661efa05ecc01017300840d940b784322f1c007827f181102ae05b80ab178e30242e5827517d502de89f8c0081670cf45ff40b186c62ffa055c0ab0aaa300435e8021227e0364122821110f22c8a055c21b180e08645d3821117ae18945fd40a384222f5a04cc49b01ba29bc5d3405d8222033a025c42d0846090411f8059003e08e4051804b010e263402e88b4810f0acc011404b848208fc21d80a3009622d412080a30876016400f823f0472012c4c6805d804601744a5404ba0a2248c828824305e60c34369868f1d3606140b288d4808f02646cd8d9306aa2f8a01fc23f1306012c4cd830b000202cc05880b7008e0a8c02c83c3077a021c21680ab007e04ec3688897061900fe01f891e810f01641de83c30616000405980b1016e011c15188ab1192232c04380b911a22d4436986ff083a233451a82de8173228c151859f05e60c34369868f0ad216041f188c4810f0f0c46488ab11a6021c20c88cc8163011c15e80b08167012c217899a815700041938a0f122a2862052c001116d011e0258281000202f405580a5133622dc21a89a100b20ef418585ab127a071c5a886cb1d4a1b4c37f86cf0eb21c3434186d50aaa08e43fe88e5132e2534023826e81570c2c05e85ab127a18e4055804b00b200040688f411e9e02e40fa8247038e2d443658ea50d8e03544a080d714363c2405940d7838e01642a383b9142a029c0cb8195031a28843218581041227a42e782e905a103561e183bd01750346025899b017a0c2c2d5893d000202dc5a886d30cfa01641e183bd01a20c9c4648e3d141d0346369867d0002247c45b803f807e265a05ec023009602f205fc57500b102f61fc899a8173233c03884ee8157012c02c80ab077a266a052c133014902ae2cf80b900b202ec1e180aa81770fec03940b980b2167c2d4845f0801012e828804b06160164151893d0aea07e2025c0b9009604cc82882a3014b014c768404b86160294324859f20a20a8c02585cc8173114c18581ae816708e44e940b187f602ae185809a814b24f48284047808e0c941f2409780420f52043c1bd01a101ae07690e906f9009e04b8c05010e01ac6d981451bfe00946918de7070237dc01380b90d4a1efc22f878d000637ca04bc06b06ce36ca043c00f01623802001c49f0dee1d04001406b80d600960078e01004a37f2035c00f04e6348a022c4670f7d00960128c0506ce01aa012c0ab008a00946f383811bfe0514035c2771b6501160228de7017605040a38db3028a02ac6ff8381064d01166f3837904ee00940558db3028a37fc08d890f016500960878de704ee36cc73786d90e0640441f086e30cda1a040128061064a047404b80071ab6078c0228657014a01ac48387bf02da02ac04383a11be5) (q (ReplayFast.packedGroup 6 0x56151804b007e06bc07b8ef080230354004c01f002203b4004810c802300541fd823f130a004415190b0802b08fc07a823900220a8c01b4011801200840088017002a01cc1568059023a00fc01289ff072e007c0768555066216c42f387d706c6396c19d873b1822125473e402580b200240108011002a01cc08e80f5004a1e241da4025804227fc00b40158042004402c83bd047e005402183fb01e900561fd88e7132a42941f989a3049602aa008c0090022007c0768c5c802300240108011002e134c02c801f01da15dc03b85b5022a008a008c009003e03b4434826c80130084004801713fe005400885750059005600880090042005c4ff8015010200943de8044804b005401f80090042014c00b401580120044010801713fe01ec2a3801f01da192432886430aee0ecc00a81a7127a010c86780f51f4221aa004c009001a004405f823f0a8e01ec01e82c1004a00a201ec009002202fc2a38083074200843f0803e805300a4181400980b215dc11c8011017e01ec1d0823f20c200941d280090042007c12b803d013a0a4c02f80d701e2120423c89710191002602c800903e6004411f82cb08f20e940d882568013016400883a1074a00243c8866713aa009412b8413036215dc06484810912174a008c01101da147400f82208033280c1654011803208e40268373001200440ff404d890211e43b94019847e015c00c800906e602ec19182ca8033015c05d805b050a147400f80ed0aaa3aac0f9825108ee11e423d83730022006411f904901420b2c16082550b560a042cf82a10696152c4428003004e1efc026810b1a9631340f28d5680b73ca423c81d906e5015e05f8021002e27fc11c805700e63c5c01f405783fa102c0fd4053847221c450281fa8043007c076855500c20764003803b06ce00840298063009e433c62e81df011a1b0c05c80af0702372404d821e80a708fc0108071022200ec029898d00c203ec02d809880a70444043402186ce04440298475004223d2029c071216208fc4c24037930a02ac4a780cb08aa45b4011800d135900c6018801f803e00dc0ec805300ae02f2029c01f007700e40128052803f02fc054803b00b2007c3cb4057871e0162025c45f00b100ee02c838f015205640aa80e5020600ec02c823f0096015c1b4809f801e027c13f837481cb009405440e189ea128473e86a10e821a941248062817341c46ed8201026902ce34580b6815f08ec6998c40805f0de40318065015e00bc42c40af80c603b42aa8f611a322ae4689409b8faa376a032c08d00c6010c01b816b015e01c400f806506f208fc04d8f610fdd01960218065015f010c78580b9070e02bc021803702d6046405982e11cc2185c2bf80b68173025c057c04307f600e2046c7870085018e031804f1a1e09fc6e1406580a60e7a031c00700872fcc02180b917ed010e03180430432018e0278bc504fe2fe202dc05b0045010e1088bd5174a2fb4017849f0a2222443b086dd015e000a010c6ab00c6008406c80210c9a21ea010c05909e2008402181d5026603040ae823510e6005403c40438d5601642788021000201bc02182d51c69010e02c806f007213c41c880f90a6638ac145860080431aac323831b1d3a08d40ce800d0802008460e804280c708fc04b40499342247c7b18982800b14fc065830103923adc76b82d320ae012438e872900c601947528ebb097613dc0428005011a038435b4005837206847e180050d590386065816302c2093a06fc4b51f6103561dc8058819f15a402c40958c1e04b2006c00d012a036406f80b6812b035406780950efa0b8c0cf40d5801a10b421b8096812b10dc06787c7001a0ff421d8039084610b42ef85e3012e03544ca90a1012903561438906801b0ff401c80cf0f8e178c0a8843b047e012c006824d01aa0b0401f843701c2000c3dd87bf105e03d43c6883081c300e44bb810d0f1a1f8206fc5cb02110356006814c819f051419f40c785624142050c0ed1415027e3da8d1c810703b4882408181da391a03dc0ed03e100ce2ca803280d7019c2874069916608941ab8e90808f009470283fd07f6009403782a3008e10f404b8069051642e2034ccef004e09f471b404780460fec012806f0546000421c80972172136c71a87b301be041a012c3fd0872055402383fb00e600940c583a900b100960ad854b03223e841fd8073039a01a423c847b0346101c887806b0aea0092034c1911f420fec03980690346443c2ba806907f601cc7d081a30322443c035879101d2152c0e6802505b20202034c1cd0322152c244840721ee01ac012c68701ce01a401283570005011e11f82c307f601cc2a3823f039a04cc03d8fa10322027c24490f7080e01ac1e580470f7e0994041407b839a048402c80570aea1f8203ac57705f9015e00f806a800304dc0004049a00644aa00dc0e50035007609588ec80372ebc03d81128003000409d80e10a6a14a411a8215043a086c0b480d5003a05143a880cf0802028400d8c1d00ad006e063801d000204ec070821d042a05a410d814501aa1d4406784010142006c07684f10a6a14a444d854f004601bc08282a700ea218c0248192818f0074000813b01c2087410a81690436051406a8751019e1004050801b01da14d429482350336069c74e8617024e30741a2889b0236) (ReplayFast.packedGroup 6 0xac485980050562016431e90c702960404053808a8003004c21d842d086e000400782b5007232cc0378036801f0034216843b0002003c58f801d00b501560658235003d013602680590112017447687a90f4a015400688f300ca235c7de845b11c201a611a8129003d01960268055001a23cc02c805d11da18ec0a1823505460aec33d801f11be238429f85d71f6e0fbc475404d80ba23b4032804d00450196002805d11da00341038eee80bb0fe402ac01111c9002600481f6803f007c4ab83f900a9007e00f80558022253200fc01f0162016431d894d00aa245c2d088dd00722af403381490302000a02ac00d12ba253405880c102862374151806a8083268402c804b1e22005c877403d8022029201bc01900d1004600883fb003b00e401080370046017400e4037806e004421680590516008c01e800500aa022447981c70b0e010202ac0670df601fa01ec02300b200dc008842d046a015403380b1007a01fa02ac02300b210b447988dd007b161c19b403780220a8c35588248023008c01b803900420174008801d804e2efc13e8c2a802300f401b80110046017402c8235020a0074033808b21a202c2026c005104a4362020c09502f500de01b803d800a004400d8023056601345a840378022008c02e80010042009c01b8319057200f41318151163e0b3a01ec071111900de010802300ba009c18d80550046017401b80210002376c01e81f700e2270c2fb804080ab00dc010802300ba374c0008ddb004e0504030800700ca013c630818100a900de01b82a303ee0c6c01e8059004601740108071138601044b5823505fe255c013853f0be6085a038c05900ba02b406d81390e42183c29f875904be005c11a895c8083016402e896b046a16444ab85b70e924392008c01101820044011805d046a010402c801d00ce022c17a80b0808300e40108c2308720062008c0230042017402080710072004401380011852001406e85bd0bee10ec50b4071808e10e401f4055809e01840318b491bb1013602c87d1004501060438005800a264c21d8005132610b40098437130a006407d8054806f0a8c004c00709fd001600483fb001200142d58037004204bc01c845f184500264c68059000a16ac01b8099039217c402687230e96008487780170ab9001602c80410012264c00289850a2e0a540978039003201c2002c439000a25cc0048993123a116c14a898c801300340114005801200144c540718d3e3092002c02300e2016400289870132033402088e30c762a4c4c140058132010447181c1004601640028985052a263475b87230e9601cc48e843b13261aec4a580f30f8a00647d340738132010402c812f20010016011800500e30fe44c64005800a01c44c4400580b202641bc804111c61fd43fc83e11dfa001438e894b0e2a083421b899308722474393835b0bc901c61f7802280bb16ac02e406f81b20082036c223003d017e31d814e80bb0a2c02c405b92ea0bb448f4009801202ca02cc00900dd015e004807880a700241c8404d8012079a025c009040501160048a228087002435e403f8012045a01ec009098d00ee0048298806f0024069403180121eca017c009020d00b600487f280530024190402580123812010c00909e1007e00480b68033002404b40178bee009a00acb1f0c8e0ae416740138012004c061842d0432025c0eb4013802610dc21680090432025c3d04013887610dc216800d0026048c1638103027a10b40068400802710ec21b80bd0122024c12b4011804604bc828829f0115002600480d5002600fc02c8019017e0054008804b003e03b4110823f04721f9400b80210b4e16a4148834708e1008609980750542160c28582d701d5005e00c80170096004c00c801100b208fc3f28ee70472007c00a80ed0ad215dc0ec810f01c608b43cd83048033004c00a8687051a13fa00ac0bf002600fc003800906f2007c0768555002a1f5c2f387bf01de084423683ad0e7e02143398b5f0fed0056009805900120ee4008816d09960fc43cb4013801201641dc80110f22007c07680130c8608fc7218015047200841108569002e018400c40218c86007c076887103f6178c12e4019821e00bc2fc89d6802b00443c88014802700443c88013002b001c11c8130802700443c8823f1c86002402c83b9009600641af8369002a004a00cc00906f203b42aa8db51a1a03841c18dae802308fc0084015803e00ec35340138052285a008c0cf002208e4009803903b2038c00c80150c9206fc3158133033100560098019021e005432480cf0bf2096200cc3cb002500560038013817e192411c8013016a005a009c00d0026005405f804b054600843df80fd142d004e32480cf00222f2c0128039002e0b0400c83ef069220a40b68013045a0b5c018402580222f2c05f8649019e43c41fb8f9f00ba0d240b68021002617e42324015802a0084151800d0022012c50b8025005300a48288633135e23b42a4808a80532634471806b01310096151800d0096033c50b8021002219240048439057a006c1b480ff004a26344c3891d12c23f5c303845b1316262430e859d1d11009602582a3001a0af450b801120a218cc18789af12d61b3c3868f5107ee26d2010c2a3009642e200ac06d017e012c076800d00421f5c00a90b8804302fc32480110a05))) (q (q (ReplayFast.packedGroup 4 0x9cc13c8db0803b004c000815b00020184008832b00c6002645280091279004e1fe8000801f0de400c807c80070fec000c00f0002004c00183f9002208d421580568007004c0078001000601644cd80a51342247c3fe88011f7a116c03489748007000402c8003138618ec017400380b218bc017804d003a019c009803900022234001402f803a003c0268055152500760268013000201fc08f80a28027003c000804d00b2004c068801d011608d400f82d3087200ba00ec013009a034401c800f00020164037801d0006009c033899b13421ff4400804b0c7616ac11a8143222e007c1518963060214fc2128125006626643b885d51fae1c940d485130a2a037a00ec00f002600040268059003a08d40a1801f054614fc018803700be270a01bc0cb00b2074c33e874f05de01ac35d897b134e05bc06281d08063013400980d1000201644cd89a11a1607a200ec00f00de000401180110082266a009c00f000201641fc80230022268411a841f0866007c4cc899500a61aec2ea87470e860f1a007c00f07f200f4009842f001d004e02c804d004600142708001002601244ca40138856003e000804d0026003c4e1800512460bdc1ef40138872013400281c300020164007803113862a5c0bf400f818e0012000c04d085a10dc00080050876) (ReplayFast.packedGroup 3 0x1400180150432006458f805a803300342168027086e006443b802c802b001400a8017857e000200ac00107f60a8c4d083f1002e012c013400f81820002001c001000a000c0a880150d0d000e00282bf00062684025800e802f098417c858700a2250449f81c920890016000804700020a8c00283fd07f60044022801b00b20c5401d802721da0d0a007c00f1a8e005c6a4400f801e07bc40587af03ad003e0078d330039003e00781ef0416027a011c02313360104052401d83de0b6a007c00100c2056c0098021001e023c38c8063009e09e47b08d331b620de401a8932801f00040ad801d07f60de4015800f0032)) (q (ReplayFast.packedGroup 2 0x1e00083fb0026004400780070006000407b81ae800b003c10880070006000407b800b000a00440044005801a16840368369000a0ffc0d7400b895600a40218eab098207840058252802b0c6c3558022800b1efc1fb8004801f13fc001c145004a000a002c233003d000e0018005002e0042001c005001e) (ReplayFast.packedGroup 0 0x980110042000c0008015000e10b40098021000a000c21b803b007d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22979 : (runProg 6 (evenMask 217) (s22979,get4 s22979 0) p22979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h84 h86 h88 h94 h100 h106 h108 h110
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22979 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4215 u20 20) u84 84) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),Z5728,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z6832 u40 40) u94 94),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u110 Z3217 110),(R (R Z7731 u94 94) u122 122),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4638,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1341,Z6070,Z1341,Z1341⟩,⟨(R u113 Z2530 113),(R Z7015 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3420⟩,⟨⟨(R u88 Z396 88),Z5004,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6272 u105 105),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2732 113),(R Z7216 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3688⟩,⟨⟨Z688,(R (R Z5257 u20 20) u84 84),Z688,Z688⟩,⟨Z1943,(R Z6627 u122 122),Z1943,Z1943⟩,⟨(R u113 Z2953 113),(R Z7567 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z3982 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4248 u20 20) u84 84),Z35,Z35⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5785 u100 100),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6860,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3256 127),(R Z7780 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z244,Z4740,Z244,Z244⟩,⟨Z1393,(R Z6122 u74 74),Z1393,Z1393⟩,⟨(R u49 Z2548 49),(R (R Z7067 u74 74) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3491⟩,⟨⟨(R u15 Z513 15),(R (R Z5064 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6414,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2779 u22 22),(R (R Z7241 u40 40) u94 94),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3760⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5276 u20 20) u84 84) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2004,(R Z6711 u122 122),Z2004,Z2004⟩,⟨(R u127 Z3056 127),(R Z7604 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4452,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5962,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2401,Z6905,Z2401,Z2401⟩,(R u127 Z3291 127)⟩,⟨⟨(R u86 Z290 86),(R (R Z4783 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z6148 u74 74) u105 105),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2622 113),(R (R Z7111 u40 40) u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3575⟩,⟨⟨Z565,(R Z5153 u100 100),Z565,Z565⟩,⟨Z1791,(R (R Z6506 u40 40) u94 94),Z1791,Z1791⟩,⟨(R u63 Z2820 63),(R Z7275 u40 40),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3817⟩,⟨⟨(R u15 Z763 15),(R (R Z5308 u20 20) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2066,(R (R Z6747 u74 74) u122 122),Z2066,Z2066⟩,⟨(R Z3097 u44 44),(R Z7650 u98 98),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4112⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨(R u26 Z1293 26),(R Z6027 u122 122),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u110 (R u108 Z2492 108) 110),Z6979,(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,Z3325⟩,⟨⟨(R u79 Z346 79),(R (R Z4925 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1496 u94 94),Z6203,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2671 u20 20),(R (R (R Z7136 u74 74) u98 98) u122 122),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3639⟩,⟨⟨(R u15 Z619 15),(R (R Z5236 u20 20) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1893,(R (R Z6567 u98 98) u122 122),Z1893,Z1893⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7413 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5653 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2189,(R Z6807 u94 94),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R (R Z7688 u94 94) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4224 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1046 u22 22),Z5747,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2314,(R (R Z6838 u94 94) u122 122),Z2314,Z2314⟩,⟨(R u63 Z3235 63),(R (R Z7740 u98 98) u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4684,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1364,Z6091,Z1364,Z1364⟩,⟨(R u113 Z2534 113),Z7034,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3451⟩,⟨⟨Z401,Z5009,Z401,Z401⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6292 u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),Z7224,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3703⟩,⟨⟨(R u110 Z706 110),(R (R Z5262 u20 20) u84 84),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u110 Z1958 110),(R Z6647 u40 40),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R Z2986 u42 42),(R (R Z7578 u94 94) u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4332 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),Z5811,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 Z2384 110),Z6881,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3261 127),(R Z7800 u40 40),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z269,Z4757,Z269,Z269⟩,⟨(R u26 Z1398 26),(R (R Z6127 u74 74) u94 94),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2568 113),(R Z7079 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3500⟩,⟨⟨(R u15 Z524 15),(R (R Z5072 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6448 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2789 86),(R Z7248 u98 98),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3764⟩,⟨⟨(R u79 Z749 79),(R (R Z5282 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2010,(R Z6721 u98 98),Z2010,Z2010⟩,⟨(R u127 Z3063 127),(R Z7632 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4055 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4468,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u26 Z1236 26),Z5970,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6915,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨Z300,(R Z4859 u100 100),Z300,Z300⟩,⟨(R Z1445 u84 84),(R Z6164 u74 74),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2633 113),(R (R (R Z7118 u74 74) u94 94) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨(R Z587 u44 44),(R (R Z5209 u20 20) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1813 u100 100),(R Z6524 u94 94),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2841 127),(R Z7291 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3828⟩,⟨⟨(R u15 Z767 15),(R (R Z5312 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2076,(R Z6754 u98 98),Z2076,Z2076⟩,⟨(R u108 Z3116 108),Z7658,(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4132⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4560 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u26 Z1297 26),(R Z6032 u74 74),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 Z2498 108),(R (R Z6985 u40 40) u94 94),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3352⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4929 u20 20) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1503,Z6226,Z1503,Z1503⟩,⟨(R Z2694 u100 100),(R Z7149 u74 74),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3649⟩,⟨⟨(R u15 Z634 15),(R (R Z5241 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1899,(R Z6579 u105 105),Z1899,Z1899⟩,⟨(R u88 Z2895 88),(R (R Z7434 u94 94) u98 98),(R u88 Z2895 88),(R u88 Z2895 88)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5668 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2224 108),(R Z6817 u122 122),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),(R (R Z7695 u94 94) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4194 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4236 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5755 u100 100),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u110 Z2329 110),(R Z6845 u98 98),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3247 63),(R (R Z7751 u40 40) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1371,(R Z6099 u122 122),Z1371,Z1371⟩,⟨(R u113 Z2540 113),(R Z7041 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3458⟩,⟨⟨(R u1 Z421 1),Z5025,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1629,Z6314,Z1629,Z1629⟩,⟨Z2753,Z7229,Z2753,Z2753⟩,Z3722⟩,⟨⟨(R u15 Z728 15),(R (R Z5266 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1966,(R (R Z6670 u105 105) u122 122),Z1966,Z1966⟩,⟨(R u63 Z3025 63),(R (R Z7587 u94 94) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4356,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1161 88),Z5872,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u110 Z2388 110),(R Z6889 u74 74),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u63 Z3267 63),(R Z7817 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4769 u20 20) u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u26 Z1406 26),(R (R Z6132 u74 74) u98 98),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2594,(R (R Z7097 u74 74) u98 98),Z2594,Z2594⟩,Z3517⟩,⟨⟨(R u79 Z543 79),Z5135,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1737 u42 42),Z6486,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u86 Z2795 86),(R Z7255 u98 98),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3773⟩,⟨⟨(R u79 Z753 79),(R (R Z5289 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2027,(R Z6731 u74 74),Z2027,Z2027⟩,⟨Z3082,(R (R Z7636 u40 40) u94 94),Z3082,Z3082⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4500,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1283 u90 90),(R Z5992 u98 98),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6934,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z320 15),(R Z4866 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1470,Z6172,Z1470,Z1470⟩,⟨Z2645,(R (R Z7125 u74 74) u94 94),Z2645,Z2645⟩,Z3617⟩,⟨⟨(R Z591 u44 44),(R (R Z5214 u20 20) u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1821,(R (R Z6530 u94 94) u122 122),Z1821,Z1821⟩,⟨(R u127 Z2852 127),(R Z7331 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3832⟩,⟨⟨(R u79 Z787 79),Z5463,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2080,(R Z6763 u122 122),Z2080,Z2080⟩,⟨(R u63 Z3125 63),Z7665,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4580 u100 100),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u26 Z1301 26),Z6042,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u49 Z2516 49),(R Z6992 u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3375⟩,⟨⟨(R u88 Z382 88),(R (R Z4935 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1510,(R Z6232 u122 122),Z1510,Z1510⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z7156 u40 40) u74 74),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3663⟩,⟨⟨(R u79 Z648 79),(R (R Z5246 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1919,Z6596,Z1919,Z1919⟩,⟨(R u88 Z2901 88),(R Z7442 u94 94),(R u88 Z2901 88),(R u88 Z2901 88)⟩,Z3886⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5708 u100 100),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6821,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3177,(R (R Z7705 u40 40) u94 94),Z3177,Z3177⟩,(R (R Z4206 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4244 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5760 u100 100),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6849 u40 40),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3252 127),(R (R Z7767 u98 98) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4724,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,(R Z6106 u74 74),Z1388,Z1388⟩,⟨(R u49 Z2544 49),(R (R Z7046 u40 40) u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3465⟩,⟨⟨(R u26 Z462 26),(R (R Z5060 u20 20) u84 84),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u88 Z1650 88),(R Z6347 u122 122),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2775 u22 22),Z7236,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3739⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5272 u20 20) u84 84) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1990,(R Z6706 u122 122),Z1990,Z1990⟩,⟨(R u127 Z3045 127),(R (R Z7591 u98 98) u105 105),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4432 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5955,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R Z6894 u40 40) u74 74),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u63 Z3271 63),(R (R Z7832 u40 40) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z284,(R (R Z4775 u20 20) u84 84),Z284,Z284⟩,⟨Z1426,(R Z6140 u74 74),Z1426,Z1426⟩,⟨(R u49 Z2598 49),(R (R Z7106 u74 74) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩,⟨⟨(R u79 Z555 79),Z5144,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1786,(R Z6498 u94 94),Z1786,Z1786⟩,⟨Z2800,(R Z7264 u122 122),Z2800,Z2800⟩,Z3799⟩,⟨⟨(R u15 Z759 15),(R (R Z5301 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2059,(R (R Z6738 u74 74) u98 98),Z2059,Z2059⟩,⟨Z3093,(R Z7643 u98 98),Z3093,Z3093⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4516 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1289 26),Z6019,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6972 u98 98),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3318⟩,⟨⟨(R u79 Z340 79),Z4910,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1492,(R Z6192 u94 94),Z1492,Z1492⟩,⟨Z2659,(R (R Z7129 u74 74) u98 98),Z2659,Z2659⟩,Z3632⟩,⟨⟨(R u108 Z610 108),(R (R Z5219 u20 20) u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z6543 u40 40) u98 98),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2870,(R (R Z7346 u40 40) u94 94),Z2870,Z2870⟩,Z3860⟩,⟨⟨(R u79 Z792 79),Z5607,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2099,(R Z6783 u98 98),Z2099,Z2099⟩,⟨(R u63 Z3136 63),(R Z7675 u105 105),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4168⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4606,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u26 Z1305 26),(R Z6060 u94 94),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u113 Z2526 113),(R Z7002 u40 40),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3394⟩,⟨⟨Z392,Z4980,Z392,Z392⟩,⟨(R u26 Z1519 26),(R Z6252 u94 94),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2717 49),(R (R Z7172 u74 74) u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3680⟩,⟨⟨(R u79 Z659 79),(R (R Z5253 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1924,(R Z6607 u105 105),Z1924,Z1924⟩,⟨Z2906,(R Z7454 u40 40),Z2906,Z2906⟩,Z3966⟩,⟨⟨(R Z941 u20 20),(R Z5716 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6828 u122 122),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3198 u46 46),(R (R Z7716 u40 40) u94 94),(R Z3198 u46 46),(R Z3198 u46 46)⟩,(R (R Z4211 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4216 u20 20) u84 84) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,Z5731,Z969,Z969⟩,⟨Z2295,(R (R Z6833 u94 94) u105 105),Z2295,Z2295⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z7732 u94 94) u122 122),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z194,Z4644,Z194,Z194⟩,⟨Z1343,Z6071,Z1343,Z1343⟩,⟨(R u113 Z2531 113),(R Z7019 u40 40),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3434⟩,⟨⟨Z397,Z5006,Z397,Z397⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6288,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2733 113),(R Z7217 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3697⟩,⟨⟨(R Z694 u46 46),(R (R (R Z5258 u20 20) u84 84) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u110 Z1952 110),(R Z6628 u122 122),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u113 Z2956 113),(R Z7568 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z3984 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4250 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R Z5786 u100 100),Z1129,Z1129⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6866 u40 40),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3257 127),(R (R Z7781 u40 40) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z247,(R Z4741 u100 100),Z247,Z247⟩,⟨Z1394,(R Z6124 u74 74),Z1394,Z1394⟩,⟨(R u49 Z2549 49),(R Z7070 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3495⟩,⟨⟨(R u15 Z517 15),(R (R Z5069 u20 20) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6416,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2781,(R Z7245 u94 94),Z2781,Z2781⟩,Z3761⟩,⟨⟨(R u79 Z746 79),(R (R Z5277 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2006,(R Z6712 u122 122),Z2006,Z2006⟩,⟨(R u127 Z3057 127),(R (R Z7617 u40 40) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4052⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4456,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1228 88),Z5963,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6907 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u86 Z292 86),(R Z4803 u100 100),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6158 u74 74),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2623 113),(R Z7115 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3578⟩,⟨⟨Z567,(R Z5155 u100 100),Z567,Z567⟩,⟨Z1808,(R (R Z6507 u40 40) u94 94),Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R Z7276 u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3823⟩,⟨⟨(R u15 Z764 15),(R (R Z5309 u20 20) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2070,Z6751,Z2070,Z2070⟩,⟨(R u108 Z3105 108),(R (R Z7651 u98 98) u122 122),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4116⟩⟩,⟨⟨⟨Z146,Z4550,Z146,Z146⟩,⟨(R u26 Z1294 26),(R Z6028 u122 122),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u110 (R u108 Z2493 108) 110),Z6980,(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,Z3326⟩,⟨⟨Z349,(R (R Z4926 u20 20) u84 84),Z349,Z349⟩,⟨(R Z1497 u94 94),(R Z6206 u40 40),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2673 u20 20),(R (R Z7138 u40 40) u74 74),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3641⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5237 u20 20) u84 84) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1894,(R (R Z6568 u98 98) u122 122),Z1894,Z1894⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7422 u122 122),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5654,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2205,(R Z6808 u98 98),Z2205,Z2205⟩,⟨(R u127 Z3154 127),(R (R Z7689 u94 94) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4230 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1048 u22 22),Z5749,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2315,(R Z6839 u98 98),Z2315,Z2315⟩,⟨(R u63 Z3237 63),(R (R Z7741 u40 40) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z207 1),Z4688,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1366,Z6094,Z1366,Z1366⟩,⟨(R u113 Z2535 113),(R Z7035 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3452⟩,⟨⟨Z406,Z5010,Z406,Z406⟩,⟨Z1606,Z6302,Z1606,Z1606⟩,⟨(R u113 Z2744 113),(R Z7226 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨(R u110 Z712 110),(R (R Z5263 u20 20) u84 84),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u110 Z1959 110),(R (R Z6650 u40 40) u122 122),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3018,(R (R Z7581 u40 40) u94 94),Z3018,Z3018⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4336,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1154 u24 24),Z5812,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z6882 u122 122),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u127 Z3263 127),(R Z7801 u40 40),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4758 u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1400,(R (R Z6128 u74 74) u94 94),Z1400,Z1400⟩,⟨(R u113 Z2571 113),(R (R Z7081 u74 74) u122 122),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3501⟩,⟨⟨(R u15 Z525 15),Z5091,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1733 u42 42),Z6460,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2790,(R Z7249 u98 98),Z2790,Z2790⟩,Z3765⟩,⟨⟨(R u79 Z750 79),(R (R Z5283 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2015,Z6722,Z2015,Z2015⟩,⟨Z3071,(R (R Z7633 u94 94) u98 98),Z3071,Z3071⟩,(R (R Z4056 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4470,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1239 26),Z5982,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6920,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z308 15),(R Z4860 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z6166 u74 74) u122 122),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2634 113),(R (R Z7119 u74 74) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3614⟩,⟨⟨(R Z588 u44 44),(R (R Z5211 u20 20) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1814 u100 100),(R Z6526 u94 94),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2846 127),(R Z7296 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3829⟩,⟨⟨(R u15 Z768 15),Z5443,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2077 u100 100),Z6755,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u108 Z3117 108),(R Z7659 u122 122),(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4140⟩⟩,⟨⟨⟨Z163,(R Z4568 u100 100),Z163,Z163⟩,⟨(R u26 Z1298 26),Z6035,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2509 49),(R Z6989 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3357⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4931 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1504,Z6227,Z1504,Z1504⟩,⟨(R Z2695 u84 84),(R Z7150 u74 74),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3651⟩,⟨⟨(R u79 Z645 79),(R (R Z5243 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1901,(R Z6580 u105 105),Z1901,Z1901⟩,⟨Z2897,(R Z7435 u94 94),Z2897,Z2897⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5671 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2241 u105 105),(R Z6818 u94 94),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u127 Z3165 127),(R (R (R Z7696 u94 94) u98 98) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4196 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4238 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5756 u100 100),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u110 Z2330 110),(R Z6846 u98 98),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3248 127),(R (R Z7752 u40 40) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4712,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1376,(R Z6100 u122 122),Z1376,Z1376⟩,⟨Z2541,(R (R Z7042 u74 74) u94 94),Z2541,Z2541⟩,Z3460⟩,⟨⟨(R u65 Z446 65),Z5032,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1630 u24 24),Z6338,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2755,Z7230,Z2755,Z2755⟩,Z3724⟩,⟨⟨(R u15 Z731 15),(R (R Z5267 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u110 Z1970 110),(R (R Z6672 u105 105) u122 122),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u63 Z3030 63),(R Z7588 u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4364,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1181,(R Z5882 u74 74),Z1181,Z1181⟩,⟨(R u110 Z2389 110),(R (R Z6890 u74 74) u94 94),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u63 Z3268 63),(R (R Z7820 u40 40) u105 105),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4771 u20 20) u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u26 Z1407 26),(R Z6135 u74 74),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2595 49),(R Z7098 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3521⟩,⟨⟨(R u79 Z544 79),Z5137,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1765,(R (R Z6494 u94 94) u98 98),Z1765,Z1765⟩,⟨(R u86 Z2797 86),(R (R Z7256 u98 98) u122 122),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3774⟩,⟨⟨(R u79 Z754 79),(R (R Z5290 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2028,(R Z6735 u74 74),Z2028,Z2028⟩,⟨Z3084,(R Z7640 u94 94),Z3084,Z3084⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4502,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1285 u90 90),Z5996,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2454,Z6968,Z2454,Z2454⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z328 79),(R Z4867 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1471,Z6182,Z1471,Z1471⟩,⟨Z2647,(R (R Z7126 u74 74) u94 94),Z2647,Z2647⟩,Z3618⟩,⟨⟨(R u108 Z600 108),(R (R Z5216 u20 20) u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1822,(R (R Z6531 u94 94) u122 122),Z1822,Z1822⟩,⟨Z2855,(R Z7332 u94 94),Z2855,Z2855⟩,Z3847⟩,⟨⟨(R u79 Z789 79),(R Z5469 u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2081 u100 100),(R Z6768 u94 94),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3126 63),(R Z7670 u40 40),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4156⟩⟩,⟨⟨⟨Z172,(R Z4584 u100 100),Z172,Z172⟩,⟨(R u26 Z1302 26),Z6050,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2517 49),(R (R Z6994 u40 40) u98 98),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3378⟩,⟨⟨(R u88 Z385 88),(R (R Z4936 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u26 Z1512 26),Z6242,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R (R Z7157 u40 40) u74 74) u122 122),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3665⟩,⟨⟨(R u79 Z656 79),(R (R Z5247 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1920,(R Z6598 u122 122),Z1920,Z1920⟩,⟨(R u88 Z2903 88),(R Z7444 u98 98),(R u88 Z2903 88),(R u88 Z2903 88)⟩,(R (R Z3907 u20 20) u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5713 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z2274 108),(R Z6822 u40 40),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3184,(R Z7709 u94 94),Z3184,Z3184⟩,(R (R Z4208 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4245 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5764 u100 100),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u110 Z2376 110),Z6854,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3253 127),(R (R Z7768 u98 98) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4726,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1389,(R Z6108 u74 74),Z1389,Z1389⟩,⟨(R u49 Z2545 49),(R Z7050 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3467⟩,⟨⟨(R u26 Z471 26),(R (R Z5061 u20 20) u84 84),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1655 u94 94),(R Z6348 u122 122),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2776 u22 22),(R Z7237 u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3756⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5273 u20 20) u84 84) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1999 u40 40),(R Z6707 u122 122),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3049 127),(R Z7594 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4436,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1218 88),(R Z5958 u74 74),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6898 u74 74),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u63 Z3272 63),(R Z7852 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4780 u20 20) u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1427,(R (R Z6142 u40 40) u74 74),Z1427,Z1427⟩,⟨(R u49 Z2609 49),(R (R Z7107 u74 74) u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3542⟩,⟨⟨(R u79 Z556 79),Z5145,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1787,(R Z6499 u94 94),Z1787,Z1787⟩,⟨Z2806,(R Z7265 u40 40),Z2806,Z2806⟩,Z3810⟩,⟨⟨(R u15 Z760 15),(R (R Z5304 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2060,(R Z6739 u74 74),Z2060,Z2060⟩,⟨(R Z3094 u44 44),(R Z7644 u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4538,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1290 26),Z6022,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2478 u40 40) u46 46),Z6973,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3320⟩,⟨⟨(R u79 Z341 79),Z4917,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1493,(R Z6194 u98 98),Z1493,Z1493⟩,⟨Z2664,(R (R (R Z7130 u40 40) u74 74) u98 98),Z2664,Z2664⟩,Z3633⟩,⟨⟨(R u108 Z611 108),(R (R Z5220 u20 20) u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1871,(R Z6558 u98 98),Z1871,Z1871⟩,⟨(R Z2880 u40 40),(R Z7350 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3861⟩,⟨⟨(R u79 Z793 79),(R Z5611 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2104 u42 42),Z6784,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3140 63),Z7685,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4172⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4608,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u26 Z1306 26),(R Z6063 u98 98),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u113 Z2527 113),Z7006,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3395⟩,⟨⟨(R u88 Z393 88),Z4987,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6256 u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2719 49),(R Z7181 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3683⟩,⟨⟨(R u79 Z660 79),(R (R Z5254 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1930,Z6622,Z1930,Z1930⟩,⟨Z2912,Z7458,Z2912,Z2912⟩,Z3976⟩,⟨⟨(R Z964 u84 84),Z5722,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6829 u94 94) u98 98),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3200 u46 46),(R (R (R Z7717 u40 40) u94 94) u122 122),(R Z3200 u46 46),(R Z3200 u46 46)⟩,(R (R Z4212 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4218 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5739,Z1023,Z1023⟩,⟨Z2312,(R Z6836 u94 94),Z2312,Z2312⟩,⟨(R u63 Z3233 63),(R (R Z7734 u40 40) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4676,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1349,(R Z6075 u40 40),Z1349,Z1349⟩,⟨(R u113 Z2532 113),(R Z7020 u40 40),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3436⟩,⟨⟨(R u88 Z398 88),Z5007,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6290 u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),Z7218,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3699⟩,⟨⟨(R Z695 u46 46),(R (R Z5259 u20 20) u84 84),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1953,(R (R Z6631 u40 40) u105 105),Z1953,Z1953⟩,⟨Z2966,Z7575,Z2966,Z2966⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4252 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,(R Z5788 u100 100),Z1141,Z1141⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6867 u40 40),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3258 127),Z7794,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z249,Z4747,Z249,Z249⟩,⟨(R u26 Z1395 26),(R (R Z6125 u74 74) u94 94),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2550 49),(R (R Z7071 u74 74) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3496⟩,⟨⟨(R u15 Z518 15),(R (R Z5070 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6438,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u86 Z2783 86),(R Z7246 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3762⟩,⟨⟨(R u79 Z747 79),(R (R Z5279 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2007,Z6719,Z2007,Z2007⟩,⟨(R u127 Z3061 127),Z7630,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4053 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4460,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5967,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6909,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u86 Z293 86),(R Z4839 u100 100),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1443 u90 90),(R Z6160 u74 74),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2624 113),(R Z7116 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3579⟩,⟨⟨Z576,(R Z5156 u100 100),Z576,Z576⟩,⟨Z1809,(R (R Z6512 u94 94) u105 105),Z1809,Z1809⟩,⟨(R u127 Z2834 127),(R (R Z7277 u40 40) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3826⟩,⟨⟨(R u15 Z765 15),(R (R Z5310 u20 20) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2071,Z6752,Z2071,Z2071⟩,⟨(R u108 Z3107 108),(R Z7653 u40 40),(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨Z152,(R Z4553 u100 100),Z152,Z152⟩,⟨(R u26 Z1295 26),(R Z6030 u74 74),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u110 Z2494 110),(R (R Z6982 u94 94) u98 98),(R u110 Z2494 110),(R u110 Z2494 110)⟩,Z3328⟩,⟨⟨Z353,(R (R (R Z4927 u20 20) u84 84) u100 100),Z353,Z353⟩,⟨Z1499,(R Z6207 u40 40),Z1499,Z1499⟩,⟨Z2678,(R Z7142 u74 74),Z2678,Z2678⟩,Z3642⟩,⟨⟨(R u15 Z622 15),(R (R Z5238 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1896,Z6572,Z1896,Z1896⟩,⟨Z2886,(R Z7424 u98 98),Z2886,Z2886⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5659,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2212 u44 44),Z6809,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),(R (R (R Z7690 u40 40) u94 94) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4232 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1051 86),Z5751,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2318 u46 46),(R Z6840 u98 98),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3238 63),(R Z7745 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4696,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1369,Z6095,Z1369,Z1369⟩,⟨(R u113 Z2536 113),(R Z7036 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3455⟩,⟨⟨(R u1 Z414 1),Z5011,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1627 u24 24),(R Z6306 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2745 113),(R Z7227 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z5264 u20 20) u84 84),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u110 Z1964 110),(R (R Z6651 u40 40) u122 122),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u63 Z3019 63),(R Z7585 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4340,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1156 88),Z5869,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6883 u122 122),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u63 Z3265 63),(R (R Z7802 u40 40) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z271 u22 22),Z4760,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1401,(R (R Z6130 u74 74) u98 98),Z1401,Z1401⟩,⟨(R u113 Z2574 113),(R Z7095 u74 74),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3505⟩,⟨⟨(R u15 Z531 15),(R Z5128 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1735,(R Z6466 u40 40),Z1735,Z1735⟩,⟨(R u86 Z2792 86),(R (R Z7250 u40 40) u98 98),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3767⟩,⟨⟨(R u79 Z751 79),(R (R Z5284 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2024,(R Z6724 u40 40),Z2024,Z2024⟩,⟨Z3073,(R Z7634 u94 94),Z3073,Z3073⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4492,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1273,(R Z5986 u94 94),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6921 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z309 15),(R Z4863 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1447,(R (R Z6168 u74 74) u122 122),Z1447,Z1447⟩,⟨(R u113 Z2635 113),(R (R Z7120 u74 74) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3615⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5212 u20 20) u84 84) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1815 u100 100),(R Z6527 u94 94),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2847 127),(R Z7321 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3830⟩,⟨⟨(R u79 Z785 79),(R Z5454 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2078 u100 100),(R Z6757 u40 40),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3119 u122 122),(R Z7660 u40 40),(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4142⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4572 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 Z1299 26),Z6039,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u49 Z2510 49),(R Z6990 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3359⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4933 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1506 26),(R Z6230 u122 122),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7151 u74 74) u122 122),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3654⟩,⟨⟨(R u79 Z646 79),(R (R Z5244 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1911,Z6594,Z1911,Z1911⟩,⟨(R u88 Z2898 88),(R (R Z7437 u40 40) u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5679,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6819 u98 98),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3166 127),(R (R Z7698 u40 40) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4202 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4240 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5757 u100 100),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2341,(R (R Z6847 u98 98) u122 122),Z2341,Z2341⟩,⟨(R u127 Z3249 127),(R (R (R Z7753 u40 40) u98 98) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4714,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1382,(R Z6102 u74 74),Z1382,Z1382⟩,⟨(R u49 Z2542 49),(R (R Z7043 u74 74) u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3463⟩,⟨⟨(R u65 Z449 65),Z5043,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1631 u24 24),Z6343,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2764,(R Z7231 u40 40),Z2764,Z2764⟩,Z3733⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5268 u20 20) u84 84) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1973 u98 98),Z6702,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u63 Z3031 63),(R Z7589 u98 98),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4424,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5890,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u110 Z2390 110),(R (R Z6891 u74 74) u98 98),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3269 63),(R Z7830 u40 40),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4773 u20 20) u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1410 26),(R Z6136 u74 74),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2596 49),(R (R Z7100 u40 40) u74 74),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3524⟩,⟨⟨(R u79 Z550 79),(R Z5138 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1770,(R (R Z6495 u94 94) u98 98),Z1770,Z1770⟩,⟨(R u86 Z2798 86),(R Z7258 u40 40),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3793⟩,⟨⟨(R u79 Z757 79),(R (R Z5299 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R Z6736 u74 74),Z2029,Z2029⟩,⟨Z3086,(R Z7641 u94 94),Z3086,Z3086⟩,(R Z4084 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4508,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1286 u90 90),(R Z6002 u40 40),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z6970 u122 122),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,Z3316⟩,⟨⟨(R u79 Z331 79),Z4894,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1490,Z6186,Z1490,Z1490⟩,⟨Z2652,(R (R (R Z7127 u74 74) u94 94) u122 122),Z2652,Z2652⟩,Z3619⟩,⟨⟨(R u108 Z601 108),(R (R Z5217 u20 20) u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1828,(R (R Z6532 u94 94) u122 122),Z1828,Z1828⟩,⟨Z2859,(R Z7336 u40 40),Z2859,Z2859⟩,Z3854⟩,⟨⟨(R u79 Z790 79),Z5602,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2082 u100 100),Z6781,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z3127 63),(R Z7671 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4158⟩⟩,⟨⟨⟨Z178,(R Z4588 u100 100),Z178,Z178⟩,⟨(R u26 Z1303 26),Z6054,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u49 Z2524 49),(R Z6998 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3380⟩,⟨⟨(R u88 Z389 88),Z4955,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u26 Z1513 26),Z6244,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2706 49),(R Z7170 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3668⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5248 u20 20) u84 84) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1922,(R Z6599 u122 122),Z1922,Z1922⟩,⟨(R u88 Z2904 88),(R (R Z7446 u40 40) u98 98),(R u88 Z2904 88),(R u88 Z2904 88)⟩,Z3922⟩,⟨⟨Z917,(R Z5714 u100 100),Z917,Z917⟩,⟨(R u108 Z2275 108),Z6826,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3192,(R Z7710 u94 94),Z3192,Z3192⟩,(R (R Z4209 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4246 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5775 u100 100),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u110 Z2377 110),(R Z6855 u122 122),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3254 127),(R Z7769 u40 40),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4733,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1390,(R Z6112 u74 74),Z1390,Z1390⟩,⟨(R u49 Z2546 49),(R (R Z7052 u74 74) u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3488⟩,⟨⟨(R Z481 u42 42),(R (R Z5062 u20 20) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1659,(R Z6410 u98 98),Z1659,Z1659⟩,⟨(R Z2777 u22 22),(R (R Z7238 u94 94) u98 98),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3758⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5274 u20 20) u84 84) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2001 u40 40),(R Z6708 u122 122),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3050 127),(R (R Z7596 u98 98) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4038⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4440,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5959 u74 74),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u110 Z2394 110),(R Z6899 u74 74),(R u110 Z2394 110),(R u110 Z2394 110)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u86 Z287 86),(R (R Z4781 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1430,(R (R Z6144 u40 40) u74 74),Z1430,Z1430⟩,⟨(R u49 Z2610 49),(R (R Z7108 u74 74) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3543⟩,⟨⟨(R u79 Z557 79),(R Z5148 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1788,(R Z6500 u94 94),Z1788,Z1788⟩,⟨(R u63 Z2814 63),Z7269,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3813⟩,⟨⟨(R u15 Z761 15),(R (R Z5305 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2064,(R (R Z6741 u40 40) u74 74),Z2064,Z2064⟩,⟨(R Z3095 u44 44),(R (R Z7645 u40 40) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4540,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1291 26),Z6023,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6974,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3321⟩,⟨⟨(R u79 Z343 79),(R (R Z4922 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1494 u94 94),Z6200,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2668,(R (R Z7134 u74 74) u98 98),Z2668,Z2668⟩,Z3635⟩,⟨⟨(R Z612 u74 74),(R (R Z5221 u20 20) u84 84),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1873,(R Z6563 u98 98),Z1873,Z1873⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7351 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3863⟩,⟨⟨(R u79 Z794 79),Z5621,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2107 u42 42),(R Z6786 u40 40),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3151 127),(R Z7686 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4174⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4616,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u26 Z1307 26),Z6067,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2528 113),(R Z7009 u40 40),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3397⟩,⟨⟨Z394,Z4991,Z394,Z394⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6260,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2727 113),Z7194,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩,⟨⟨Z669,(R (R Z5255 u20 20) u84 84),Z669,Z669⟩,⟨Z1931,Z6623,Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R Z7471 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3978⟩,⟨⟨(R Z965 u84 84),Z5723,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6830 u94 94),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3201 u46 46),(R (R Z7720 u94 94) u105 105),(R Z3201 u46 46),(R Z3201 u46 46)⟩,(R (R (R Z4213 u20 20) u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4222 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z5742,Z1038,Z1038⟩,⟨Z2313,(R Z6837 u94 94),Z2313,Z2313⟩,⟨(R u63 Z3234 63),(R Z7739 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4680,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1356,(R Z6079 u105 105),Z1356,Z1356⟩,⟨(R u113 Z2533 113),(R (R Z7021 u40 40) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3437⟩,⟨⟨(R u88 Z399 88),Z5008,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6291 u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),(R Z7220 u40 40),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3701⟩,⟨⟨(R Z697 u46 46),(R (R Z5260 u20 20) u84 84),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1954,(R Z6642 u40 40),Z1954,Z1954⟩,⟨(R u26 Z2978 26),(R Z7577 u122 122),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4320,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,Z5803,Z1142,Z1142⟩,⟨(R u110 Z2383 110),(R (R Z6868 u40 40) u122 122),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3259 127),(R Z7795 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z262,(R (R Z4751 u20 20) u84 84),Z262,Z262⟩,⟨(R u26 Z1397 26),(R (R Z6126 u74 74) u94 94),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2551 49),(R (R Z7075 u40 40) u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3498⟩,⟨⟨(R u15 Z519 15),(R (R Z5071 u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6446 u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u86 Z2788 86),(R (R Z7247 u94 94) u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3763⟩,⟨⟨(R u79 Z748 79),(R (R Z5281 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2009,(R Z6720 u94 94),Z2009,Z2009⟩,⟨(R u127 Z3062 127),(R Z7631 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4054 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4464,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,Z5968,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6910 u40 40),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨Z295,Z4855,Z295,Z295⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6163 u74 74),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2632 113),(R (R Z7117 u74 74) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨Z579,Z5189,Z579,Z579⟩,⟨(R Z1812 u100 100),(R Z6522 u94 94),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2840 127),Z7290,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3827⟩,⟨⟨(R u15 Z766 15),(R (R Z5311 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2072,(R Z6753 u94 94),Z2072,Z2072⟩,⟨(R u108 Z3114 108),Z7657,(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨Z159,(R Z4556 u100 100),Z159,Z159⟩,⟨(R u26 Z1296 26),(R Z6031 u74 74),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u110 Z2495 110),(R Z6984 u94 94),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3351⟩,⟨⟨Z364,(R (R Z4928 u20 20) u84 84),Z364,Z364⟩,⟨(R u26 Z1501 26),Z6222,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2684,(R (R Z7144 u74 74) u122 122),Z2684,Z2684⟩,Z3644⟩,⟨⟨(R u15 Z630 15),(R (R Z5239 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1897,(R Z6576 u40 40),Z1897,Z1897⟩,⟨(R u88 Z2892 88),(R Z7427 u40 40),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3875⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5660,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2214 u44 44),Z6815,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),(R (R Z7694 u94 94) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4234 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1075,(R Z5753 u100 100),Z1075,Z1075⟩,⟨(R Z2319 u46 46),(R (R Z6841 u40 40) u98 98),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3241 63),(R (R Z7747 u98 98) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4704,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1370,(R Z6098 u122 122),Z1370,Z1370⟩,⟨(R u113 Z2537 113),(R Z7040 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3456⟩,⟨⟨(R u1 Z415 1),(R Z5017 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1628 u24 24),(R Z6308 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2750,(R Z7228 u98 98),Z2750,Z2750⟩,Z3721⟩,⟨⟨(R u15 Z727 15),(R (R Z5265 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u110 Z1965 110),(R Z6667 u105 105),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u63 Z3024 63),(R Z7586 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4348,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1158 88),Z5870,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6884 u74 74),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u63 Z3266 63),Z7815,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z272 u22 22),Z4764,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1404,(R (R Z6131 u74 74) u98 98),Z1404,Z1404⟩,⟨(R (R Z2593 u98 98) u122 122),(R (R Z7096 u74 74) u94 94),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,Z3506⟩,⟨⟨(R u79 Z539 79),Z5134,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1736 u42 42),Z6482,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u86 Z2794 86),(R Z7254 u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3769⟩,⟨⟨(R u79 Z752 79),(R (R Z5288 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2025,Z6728,Z2025,Z2025⟩,⟨Z3075,(R Z7635 u94 94),Z3075,Z3075⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4498,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1282 u90 90),(R Z5988 u94 94),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6925 u40 40),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z318 15),(R Z4864 u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1452,Z6170,Z1452,Z1452⟩,⟨(R u113 Z2636 113),(R (R (R Z7121 u40 40) u74 74) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3616⟩,⟨⟨(R Z590 u44 44),(R (R Z5213 u20 20) u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1817,(R Z6528 u94 94),Z1817,Z1817⟩,⟨(R u127 Z2849 127),(R Z7322 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3831⟩,⟨⟨(R u79 Z786 79),Z5460,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2079 u100 100),Z6761,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3124,Z7664,Z3124,Z3124⟩,Z4146⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4576 u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u26 Z1300 26),Z6040,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u49 Z2515 49),(R (R Z6991 u94 94) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3372⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4934 u20 20) u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u26 Z1507 26),(R Z6231 u122 122),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7155 u40 40) u74 74),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3661⟩,⟨⟨(R u79 Z647 79),(R (R Z5245 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1918,Z6595,Z1918,Z1918⟩,⟨Z2899,(R Z7441 u94 94),Z2899,Z2899⟩,Z3885⟩,⟨⟨Z864,Z5704,Z864,Z864⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6820,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3175,(R Z7702 u94 94),Z3175,Z3175⟩,(R (R Z4204 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4242 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1108 86),(R Z5759 u100 100),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2347 u105 105),Z6848,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u127 Z3250 127),(R Z7766 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4716,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R Z6104 u74 74),Z1383,Z1383⟩,⟨(R u49 Z2543 49),(R Z7044 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3464⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R (R Z5058 u20 20) u84 84),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨(R u88 Z1649 88),(R Z6346 u122 122),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2767,Z7235,Z2767,Z2767⟩,Z3735⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5269 u20 20) u84 84) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,Z6703,Z1977,Z1977⟩,⟨(R u63 Z3037 63),(R (R Z7590 u40 40) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4428,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5918,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6893 u74 74),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u63 Z3270 63),(R (R Z7831 u40 40) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u86 Z283 86),(R (R (R Z4774 u20 20) u84 84) u100 100),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1413,(R Z6139 u74 74),Z1413,Z1413⟩,⟨(R u49 Z2597 49),(R Z7104 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3525⟩,⟨⟨(R u79 Z551 79),Z5139,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1783,(R (R Z6496 u94 94) u98 98),Z1783,Z1783⟩,⟨(R u86 Z2799 86),Z7262,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3794⟩,⟨⟨Z758,(R (R Z5300 u20 20) u84 84),Z758,Z758⟩,⟨Z2058,(R (R Z6737 u74 74) u94 94),Z2058,Z2058⟩,⟨(R Z3092 u44 44),(R (R Z7642 u94 94) u122 122),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4510,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1287,(R Z6007 u105 105),Z1287,Z1287⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z6971 u94 94),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,Z3317⟩,⟨⟨(R u79 Z335 79),(R (R Z4904 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1491,(R Z6190 u94 94),Z1491,Z1491⟩,⟨Z2653,(R (R Z7128 u74 74) u98 98),Z2653,Z2653⟩,Z3620⟩,⟨⟨(R u108 Z609 108),(R (R Z5218 u20 20) u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1834,(R Z6536 u98 98),Z1834,Z1834⟩,⟨Z2860,(R (R Z7343 u94 94) u98 98),Z2860,Z2860⟩,Z3858⟩,⟨⟨(R u79 Z791 79),Z5604,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2096,(R Z6782 u94 94),Z2096,Z2096⟩,⟨(R u63 Z3128 63),(R (R Z7672 u40 40) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4160⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4592,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u26 Z1304 26),(R Z6058 u94 94),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2525 113),(R (R Z7000 u98 98) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3392⟩,⟨⟨(R u88 Z391 88),Z4962,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1516,Z6248,Z1516,Z1516⟩,⟨(R u49 Z2707 49),(R (R Z7171 u74 74) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3670⟩,⟨⟨(R u79 Z658 79),(R (R Z5249 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1923,(R Z6600 u122 122),Z1923,Z1923⟩,⟨(R u88 Z2905 88),(R Z7450 u98 98),(R u88 Z2905 88),(R u88 Z2905 88)⟩,Z3950⟩,⟨⟨(R Z940 u20 20),(R Z5715 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z2278 108),Z6827,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3195,(R (R Z7715 u40 40) u94 94),Z3195,Z3195⟩,(R (R Z4210 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4247 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1121 86),(R Z5783 u100 100),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u110 Z2378 110),(R Z6856 u40 40),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3255 127),(R Z7779 u40 40),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4734 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,(R Z6118 u74 74),Z1392,Z1392⟩,⟨(R u49 Z2547 49),(R (R Z7057 u74 74) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3489⟩,⟨⟨Z512,(R (R (R Z5063 u20 20) u84 84) u100 100),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6412 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2778 u22 22),(R Z7240 u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3759⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5275 u20 20) u84 84) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2002 u40 40),(R Z6710 u122 122),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3051 127),Z7602,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4040⟩⟩,⟨⟨⟨Z88,Z4448,Z88,Z88⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5960 u74 74),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u110 Z2398 110),(R (R Z6900 u74 74) u122 122),(R u110 Z2398 110),(R u110 Z2398 110)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u86 Z289 86),(R (R Z4782 u20 20) u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1439,(R (R Z6147 u74 74) u105 105),Z1439,Z1439⟩,⟨(R u113 Z2621 113),(R Z7109 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3572⟩,⟨⟨Z562,(R Z5151 u100 100),Z562,Z562⟩,⟨Z1789,(R Z6504 u94 94),Z1789,Z1789⟩,⟨(R u63 Z2815 63),Z7270,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3816⟩,⟨⟨(R u15 Z762 15),(R (R Z5307 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2065,(R Z6745 u74 74),Z2065,Z2065⟩,⟨(R Z3096 u44 44),(R Z7649 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4108⟩⟩,⟨⟨⟨Z139,Z4542,Z139,Z139⟩,⟨(R u26 Z1292 26),(R Z6026 u122 122),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u110 (R u108 Z2491 108) 110),(R Z6975 u40 40),(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,Z3324⟩,⟨⟨(R u79 Z344 79),(R (R Z4924 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1495 u94 94),Z6202,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2670 u20 20),(R (R Z7135 u74 74) u98 98),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3637⟩,⟨⟨Z618,(R (R Z5235 u20 20) u84 84),Z618,Z618⟩,⟨Z1892,(R (R Z6566 u98 98) u122 122),Z1892,Z1892⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7381 u40 40),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3864⟩,⟨⟨Z810,Z5639,Z810,Z810⟩,⟨(R Z2108 u42 42),Z6790,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3152 127),(R Z7687 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4176⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4636,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u26 Z1308 26),Z6068,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2529 113),Z7013,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3399⟩,⟨⟨(R u88 Z395 88),(R Z5002 u100 100),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6264,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2731 113),Z7215,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3686⟩,⟨⟨Z671,(R (R Z5256 u20 20) u84 84),Z671,Z671⟩,⟨Z1934,(R Z6626 u122 122),Z1934,Z1934⟩,⟨(R u49 Z2927 49),(R (R Z7473 u40 40) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3980⟩,⟨⟨(R Z966 u84 84),Z5724,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z2287 108),(R Z6831 u94 94),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u110 Z3211 110),(R Z7730 u94 94),(R u110 Z3211 110),(R u110 Z3211 110)⟩,(R (R (R Z4214 u20 20) u84 84) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22979 ok22979)
