import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s36142 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506479) (lf 909830483788398600) (lf 90117)) (node (lf 6509830169) (lf 1008918477656555596) (lf 8560172049193664806954) (lf 6509830169)) (node (lf 8634004080183119200394) (lf 9297996768450533867548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 6912794663) (lf 103360468844552) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3539313) (lf 1098979473543856140) (lf 11476770955)) (node (lf 12684927117) (lf 1116976278524854288) (lf 7748515319844572790844) (lf 12684927117)) (node (lf 7584096333) (lf 918836583665713204) (lf 7584096333) (lf 7584096333)) (node (lf 16846332147) (lf 860280998322323492) (lf 16846332147) (lf 16846332147))) (node (node (lf 702645114753925252) (lf 89620398735384) (lf 8117396136133673811988) (lf 702645114753925252)) (node (lf 66524816023607) (lf 927853678659469328) (lf 1098997069890912330) (lf 66524816023607)) (node (lf 6510288921) (lf 9298077849736501100602) (lf 6510288921) (lf 6510288921)) (node (lf 2056315) (lf 134152767397944) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 112163272884276) (lf 1098981674177757220) (lf 8043618171440365453450)) (node (lf 565315) (lf 8264961083723387158552) (lf 565315) (lf 565315)) (node (lf 1135030266232520860) (lf 1117004865827897420) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 134156257165407) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204363) (lf 3506491) (lf 990900775847247880) (lf 1204363)) (node (lf 1466531) (lf 123158389325908) (lf 8117414167024857743410) (lf 1466531)) (node (lf 5167947789) (lf 8265069172313467502620) (lf 5167947789) (lf 5167947789)) (node (lf 16712016103) (lf 129755190755336) (lf 16712016103) (lf 16712016103))) (node (node (lf 10537246859) (lf 3359103) (lf 7748542315054057996300) (lf 10537246859)) (node (lf 92487031319406406267060242) (lf 102258474074128) (lf 1098997068951388220) (lf 92487031319406406267060242)) (node (lf 1089990970954113218) (lf 963882476215304244) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138555110105316) (lf 860285396503117862) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12282159251) (lf 89620667072540) (lf 7969876226739257507860) (lf 12282159251)) (node (lf 33539064422427) (lf 7516880912) (lf 8707908156658962727000) (lf 33539064422427)) (node (lf 104576584825608357357895706) (lf 112155823800384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 990899682979577924) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 918841538581725238) (lf 8707773020082839044132) (lf 121506572230805)) (node (lf 1026932878448541828) (lf 7896125281440327368728) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961569) (lf 117655261069396) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050849) (lf 882786895388639240) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 1062970465587003400) (lf 4630814725)) (node (lf 15503515783) (lf 119854284357667) (lf 1099005864373452850) (lf 15503515783)) (node (lf 130305886822541) (lf 1134992876326748188) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 909832137485139980) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140957193) (lf 10939121680) (lf 1099008060846604300) (lf 1140957193)) (node (lf 33538930286629) (lf 5637570576) (lf 8707773037675025088580) (lf 33538930286629)) (node (lf 1761367) (lf 1135026961187029044) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 945860936517435434) (lf 16577781975) (lf 16577781975))) (node (node (lf 84628054252200188107210772) (lf 89620667564060) (lf 1098997066267033620) (lf 84628054252200188107210772)) (node (lf 9224227823600260169882) (lf 138546787516432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817045) (lf 117655261069376) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719037) (lf 1044946171204460618) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414155484147122316) (lf 927848738104918074) (lf 6936741474914936373286) (lf 8117414155484147122316)) (node (lf 729159) (lf 981868289167409176) (lf 729159) (lf 729159)) (node (lf 1876163) (lf 9150593984532266614870) (lf 1876163) (lf 1876163)) (node (lf 3260685) (lf 1044925280483049480) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 7453223273088327909388) (lf 13355901063)) (node (lf 15771984011) (lf 138551552344176) (lf 8560181064089500958776) (lf 15771984011)) (node (lf 1071978770998050958) (lf 119854284357678) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1957999) (lf 828743701672427540) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 117658683621392) (lf 1098969578475929620) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1135007169977434128) (lf 1099008064604700740) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 100063075008566) (lf 5973401685) (lf 5973401685)) (node (lf 136905775325369) (lf 1044940128856637490) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 972878685320454292) (lf 119857706909742) (lf 6936777502612443775012) (lf 972878685320454292)) (node (lf 16980091067) (lf 819738698689445912) (lf 16980091067) (lf 16980091067)) (node (lf 68725718556749) (lf 963882476215369804) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007735) (lf 1062968272133914712) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 13086916672) (lf 1099005863568146470) (lf 1269911)) (node (lf 1663051) (lf 85767544537116) (lf 1663051) (lf 1663051)) (node (lf 7315693637) (lf 107764958093380) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 972875381952888840) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 1062952873400696840) (lf 155655)) (node (lf 10805813401) (lf 1117004870861127756) (lf 8560262121186212380714) (lf 10805813401)) (node (lf 5167996997) (lf 1008892084880932892) (lf 5167996997) (lf 5167996997)) (node (lf 15638257831) (lf 108858027065352) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3424633) (lf 8707709956493916209164) (lf 11476885643)) (node (lf 61026049810471) (lf 837755296490422288) (lf 8707746011679214305340) (lf 61026049810471)) (node (lf 794641) (lf 102262098051124) (lf 794641) (lf 794641)) (node (lf 16577880243) (lf 846766896274964516) (lf 16577880243) (lf 16577880243))) (node (node (lf 85772108734596) (lf 927848735823216664) (lf 7231970434992514236436) (lf 85772108734596)) (node (lf 66524279119897) (lf 1008918473160097808) (lf 1099008065007353930) (lf 66524279119897)) (node (lf 123709622509721) (lf 1135009369000935482) (lf 123709622509721) (lf 123709622509721)) (node (lf 8255266875) (lf 990895278490615868) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537319477269) (lf 117660831105076) (lf 7969876235535350530084) (lf 33537319477269)) (node (lf 1630403) (lf 837753099212242968) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 113257214541902) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 846753699786227720) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3350935) (lf 972888576092618760) (lf 1597587)) (node (lf 1315106069256880132) (lf 136350381572180) (lf 7305793456577180106802) (lf 1315106069256880132)) (node (lf 59929625468997) (lf 1008892084881096732) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742795) (lf 16375341064) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479093893) (lf 3473791) (lf 8707773006888699510796) (lf 112710479093893)) (node (lf 133603213598867) (lf 5637521424) (lf 8707908141265799938108) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 1135019264605519924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 882810541465698342) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 89620667170844) (lf 1098986071150592020) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 1008923970718318608) (lf 1099008066215313500) (lf 94902964506261946789871642)) (node (lf 121510733439131) (lf 1135019264605519936) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227553852) (lf 1044957722250641476) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 103914654638229) (lf 981891933365026870) (lf 8707809048879858073636) (lf 103914654638229)) (node (lf 127008023109831) (lf 9150503878454858579992) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445746397716005191840) (lf 1117012562409111636) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3219847) (lf 990873288056143880) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3342675) (lf 134156257165320) (lf 11074183301)) (node (lf 1908903) (lf 1117012565295038554) (lf 8560136028093227171896) (lf 1908903)) (node (lf 1062962225558880396) (lf 4295393326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429734148749317144652) (lf 990868890211549196) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5570207763) (lf 100066497314832) (lf 6789140490831622602772) (lf 5570207763)) (node (lf 93089501971846011145191444) (lf 7516618768) (lf 8560235113882099269700) (lf 93089501971846011145191444)) (node (lf 135804250415315) (lf 138546787516468) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 1044940128319766570) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 1135014318951071772) (lf 8707908119275567382548) (lf 101715094462613)) (node (lf 68723839311931) (lf 6715317487938654404632) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294605) (lf 1117015860944044096) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104664527037) (lf 134153975357514) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270351) (lf 981891933633462330) (lf 6936804525309719674918) (lf 270351)) (node (lf 5973270537) (lf 9298167903037351002136) (lf 5973270537) (lf 5973270537)) (node (lf 1892547) (lf 1008926170815397978) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 134151558971400) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1140924423) (lf 3539297) (lf 6936723446222775697420) (lf 1140924423)) (node (lf 1400973) (lf 83565970915344) (lf 8117513249515194957880) (lf 1400973)) (node (lf 6510207053) (lf 136347495825454) (lf 6510207053) (lf 6510207053)) (node (lf 16040943823) (lf 882786897200971796) (lf 16040943823) (lf 16040943823))) (node (node (lf 29138736029715) (lf 123156241842192) (lf 1098971777499217940) (lf 29138736029715)) (node (lf 100617327796375) (lf 981886979388424208) (lf 8117513257211776352326) (lf 100617327796375)) (node (lf 66526963769431) (lf 8265123229802647207990) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238745) (lf 134153237839922) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3959644179) (lf 13087146030) (lf 6936804524210208047140) (lf 3959644179)) (node (lf 1564735) (lf 83568521281560) (lf 1564735) (lf 1564735)) (node (lf 123709890977997) (lf 1117004865827668044) (lf 123709890977997) (lf 123709890977997)) (node (lf 974943) (lf 1044956072647655516) (lf 974943) (lf 974943))) (node (node (lf 1237135) (lf 119859854393408) (lf 1098976177022189610) (lf 1237135)) (node (lf 99740291179273090748661770) (lf 85769423585308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443580645) (lf 129755190755423) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 846777889042399240) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 945863679390810120) (lf 1106053)) (node (lf 1335331) (lf 981897981551394894) (lf 6936804531906789441586) (lf 1335331)) (node (lf 51132458688581) (lf 7600977378459460927516) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781927) (lf 115455096930312) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3187075) (lf 7748515293456293724172) (lf 1155085)) (node (lf 32439284441139) (lf 85767544340496) (lf 1098987173346590780) (lf 32439284441139)) (node (lf 50033618231379) (lf 117653516058676) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 945860936114782244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 1008895936929988632) (lf 7969840197942238478356) (lf 5838675991)) (node (lf 12416639129) (lf 113255335444496) (lf 8560280157574954451026) (lf 12416639129)) (node (lf 123159866687640) (lf 981886980865081402) (lf 123159866687640) (lf 123159866687640)) (node (lf 16980599003) (lf 134153035833404) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 123158389325876) (lf 1098986072224333860) (lf 51131384569869)) (node (lf 5704884293) (lf 963853888912883736) (lf 5704884293) (lf 5704884293)) (node (lf 1843423) (lf 981897975981359182) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 990868890009567240) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 972892974139195400) (lf 1409359877)) (node (lf 1876133) (lf 1008923975214694486) (lf 8560181060790966075442) (lf 1876133)) (node (lf 121509793849541) (lf 8043744272225569259548) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040960235) (lf 860278797688422412) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 89620667195420) (lf 8117540246923703418892) (lf 1171471)) (node (lf 1089973376418857106) (lf 7516569616) (lf 8117459212916736180292) (lf 1089973376418857106)) (node (lf 51132995625029) (lf 123151745450036) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 1044940128051331110) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759285257) (lf 927831143905607708) (lf 1098989369685524500) (lf 31337759285257)) (node (lf 103916399648923) (lf 1008926169741606928) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 113257214492736) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025498287898684) (lf 134153572704324) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 103914386137229) (lf 1116999922186387510) (lf 8707836070477622345764) (lf 103914386137229)) (node (lf 963883583311200390) (lf 1008889885857841176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 942181) (lf 1135030259721961556) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 828752495148040200) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 7231790286609372577804) (lf 2617319431)) (node (lf 127555698213028) (lf 123158389456992) (lf 7748515317645549535288) (lf 127555698213028)) (node (lf 1695823) (lf 100063074762798) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 1062926485121916940) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5570453523) (lf 10939269136) (lf 7748371182666264117268) (lf 5570453523)) (node (lf 31339772796967) (lf 918834384642424848) (lf 8560262135479863541828) (lf 31339772796967)) (node (lf 135804116164807) (lf 981884780365217846) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259286072) (lf 846774592856358962) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 119307817394325) (lf 102265520603182) (lf 8560036937906308562980) (lf 119307817394325)) (node (lf 35738221977629) (lf 702645110390882328) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398229021) (lf 1135043453861691456) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513900345131196) (lf 1044957723190165586) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 778267) (lf 107214866874426) (lf 8560136018197622521894) (lf 778267)) (node (lf 565257) (lf 85769423536156) (lf 565257) (lf 565257)) (node (lf 1925283) (lf 1135026961187209306) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 891806189405683720) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006739467) (lf 3342691) (lf 6789203536828359393292) (lf 1006739467)) (node (lf 15906349227) (lf 83567178874896) (lf 1098997068682952760) (lf 15906349227)) (node (lf 925775) (lf 100059853537332) (lf 925775) (lf 925775)) (node (lf 7584211053) (lf 990873288258060308) (lf 7584211053) (lf 7584211053))) (node (node (lf 46732801187861) (lf 136350381572112) (lf 7969795161945964691476) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 113254932676624) (lf 8560280150977884684358) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 918836583665762362) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956054201) (lf 891813887665029176) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537361547) (lf 100066497314868) (lf 8117396144929766834212) (lf 10537361547)) (node (lf 516143) (lf 83570400329752) (lf 516143) (lf 516143)) (node (lf 121510733389981) (lf 963882477960216652) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105591) (lf 134155183317084) (lf 2105591) (lf 2105591))) (node (node (lf 8191210140627507527822) (lf 13087146048) (lf 8560118005998136262698) (lf 8191210140627507527822)) (node (lf 129206509478091) (lf 819740899725983772) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676933) (lf 81370235961352) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 945857082320945160) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1062957271447273480) (lf 1597573)) (node (lf 417827) (lf 1117005970372755534) (lf 8707691962986127622194) (lf 417827)) (node (lf 51132458688525) (lf 918820093407363100) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121032807) (lf 120952655151112) (lf 8121032807) (lf 8121032807))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 8707745985290935238668) (lf 9887797105876965343236)) (node (lf 63225878470707) (lf 85769423388688) (lf 7969939299124273365052) (lf 63225878470707)) (node (lf 102158438020456222074355730) (lf 136347495432244) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 1062954526426628132) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893331) (lf 1116982327987077144) (lf 1098981673104015380) (lf 10268893331)) (node (lf 136351858475160) (lf 1117005965339246608) (lf 1099008065544224850) (lf 136351858475160)) (node (lf 136354476007576) (lf 1116994970223247418) (lf 136354476007576) (lf 136354476007576)) (node (lf 16846250203) (lf 945863686705791044) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 138549404860468) (lf 8560181053094384680996) (lf 85837127663781805736280076)) (node (lf 97926681115943859833552900) (lf 1116976278525181976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 1117005965339525198) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 738671705165299720) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 1044953867785797640) (lf 2483134469)) (node (lf 56628003266567) (lf 1117010366271782998) (lf 1098993769745367090) (lf 56628003266567)) (node (lf 121509793849485) (lf 9298140883638609985564) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943819) (lf 846753702135431180) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 107212584452112) (lf 8560280119092047478796) (lf 5301985295)) (node (lf 31339638579221) (lf 102258474123280) (lf 7748542345840383574084) (lf 31339638579221)) (node (lf 51133264076821) (lf 1008923970718318644) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130775) (lf 860288695306485802) (lf 16712130775) (lf 16712130775))) (node (node (lf 48930482233353) (lf 981874339434151964) (lf 1098993767732101140) (lf 48930482233353)) (node (lf 7010609527555859234970) (lf 123152819290128) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 136347495596096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 134153706922054) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6936696433977169445004) (lf 107214866481210) (lf 1098999266364063780) (lf 6936696433977169445004)) (node (lf 581701) (lf 8265105198911463276568) (lf 581701) (lf 581701)) (node (lf 106994141370981130044981282) (lf 981902374027870294) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 909817289648668680) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79187223900077411688054791) (lf 3473755) (lf 8559955859918876213260) (lf 79187223900077411688054791)) (node (lf 10994736874783047434250) (lf 1135030264486920288) (lf 8707746009480191049784) (lf 10994736874783047434250)) (node (lf 131405532717199) (lf 1117004865827602478) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980484325) (lf 860278798225293332) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161191059) (lf 113260637044752) (lf 8707601874500905631764) (lf 14161191059)) (node (lf 65424633258023) (lf 981884780365135888) (lf 8707854102468317904964) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 7896125297933001785398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554793) (lf 945860937054306354) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972865490711134356) (lf 112163272884270) (lf 7453250307880231714852) (lf 972865490711134356)) (node (lf 11658630518499585720348) (lf 702645112269930520) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332555767837) (lf 8265069198701746569292) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872510601273245884) (lf 134154512228434) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319063) (lf 112161125400640) (lf 1098986072358551590) (lf 1319063)) (node (lf 860249) (lf 837755296490618908) (lf 860249) (lf 860249)) (node (lf 1876069) (lf 105013293342740) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 846774590507466760) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2885902347) (lf 3309933) (lf 7748461250260765179916) (lf 2885902347)) (node (lf 1941669) (lf 963853888912556048) (lf 1099005864776106040) (lf 1941669)) (node (lf 7583948817) (lf 100063074762804) (lf 7583948817) (lf 7583948817)) (node (lf 1990771) (lf 1062930883168428052) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371454885892) (lf 878287699444989976) (lf 7231952420594004721684) (lf 83418980840616371454885892)) (node (lf 35737953558581) (lf 123151745286160) (lf 8117513259410799607882) (lf 35737953558581)) (node (lf 8120901717) (lf 102262098100282) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 1044936275599810616) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698111123) (lf 10939269172) (lf 7231970443788607258660) (lf 14698111123)) (node (lf 11806492703664705601592) (lf 7527091320773662916632) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139103322218653) (lf 9298140910026889052236) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 134155989409896) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 927853686511222860) (lf 8560136020396645777450) (lf 4362346525)) (node (lf 120410416439435) (lf 7896044218846057807900) (lf 120410416439435) (lf 120410416439435)) (node (lf 9003074085041038983332) (lf 105014769303560) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195179) (lf 1062950674377408520) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 972880879511109640) (lf 155653)) (node (lf 4362346513) (lf 1008918479804039244) (lf 1098986072626987050) (lf 4362346513)) (node (lf 8634058123378647646346) (lf 918820090991345692) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040927463) (lf 107764957872136) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3252619) (lf 7231970430594467725324) (lf 13624254603)) (node (lf 15906349197) (lf 1134990677302771728) (lf 7969876248729490063420) (lf 15906349197)) (node (lf 6510190609) (lf 102260219002932) (lf 6510190609) (lf 6510190609)) (node (lf 16443662547) (lf 860285396368900132) (lf 16443662547) (lf 16443662547))) (node (node (lf 85772108734610) (lf 107212584779800) (lf 8560117993903508357140) (lf 85772108734610)) (node (lf 66524279136281) (lf 112155823800336) (lf 8707854105766852788298) (lf 66524279136281)) (node (lf 66526963769369) (lf 927843783457488954) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615707) (lf 882810542942093372) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 113262784528436) (lf 7305793448880598712356) (lf 1286173)) (node (lf 614467) (lf 819738702581776408) (lf 614467) (lf 614467)) (node (lf 1135028616763637916) (lf 1135019264605814860) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1958111) (lf 666609712007053320) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335435) (lf 3522875) (lf 1044943972181000200) (lf 1335435)) (node (lf 1351717) (lf 10939662420) (lf 8560136024794692288562) (lf 1351717)) (node (lf 7315628109) (lf 927827292662120476) (lf 7315628109) (lf 7315628109)) (node (lf 16712016101) (lf 129749620613128) (lf 16712016101) (lf 16712016101))) (node (node (lf 112710479093899) (lf 3383707) (lf 7969903243938975268876) (lf 112710479093899)) (node (lf 102816619585683) (lf 4295344144) (lf 8560280145480326545468) (lf 102816619585683)) (node (lf 981902380672499858) (lf 981896874993221684) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 860288695038050342) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 107212853116956) (lf 8117450179329202356244) (lf 14429642899)) (node (lf 32439015923739) (lf 136347495596048) (lf 1099005866923589720) (lf 32439015923739)) (node (lf 104576584825607806998102042) (lf 1008918473160097856) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 70926889492541) (lf 990899676537126980) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121506572230797) (lf 927848737836482614) (lf 7969939285930133831716) (lf 121506572230797)) (node (lf 125357547602052) (lf 8043699234030272217112) (lf 125357547602052) (lf 125357547602052)) (node (lf 141302345441441) (lf 1117010363385823316) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249018081) (lf 891794094777597960) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 134155183292424) (lf 10000375941)) (node (lf 1035927981061849222) (lf 119857707090010) (lf 1099008063396741170) (lf 1035927981061849222)) (node (lf 130306960629901) (lf 9298275991627431346204) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 972882532268441612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035172900632860393480) (lf 10939170832) (lf 6125057704176870785044) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 117653515960336) (lf 1098989372906750020) (lf 33538930286613)) (node (lf 65426780905495) (lf 123152819290164) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 972882534281707562) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054252196339615170568) (lf 107212853608476) (lf 8560280123490093989908) (lf 84628054252196339615170568)) (node (lf 1548349) (lf 1135043453861691408) (lf 1548349) (lf 1548349)) (node (lf 53332555817037) (lf 119854284357696) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224653533) (lf 1062960575552520266) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615890572) (lf 963872585778118714) (lf 1098971778707177510) (lf 8117414157133615890572)) (node (lf 860231) (lf 9150566928849641881624) (lf 860231) (lf 860231)) (node (lf 1876131) (lf 9298167937122211463254) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 1062939679260966920) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 8560027917512914272268) (lf 13356032135)) (node (lf 1053944578863022218) (lf 1135043456478969976) (lf 1098987173078155320) (lf 1053944578863022218)) (node (lf 1071978770998018190) (lf 1117012562409111598) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211023) (lf 860290892853379092) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161436819) (lf 117660831105040) (lf 6567806583544469602324) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 102258876825616) (lf 7748542346939895201862) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 1116992771199762486) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283625) (lf 1044932977064927282) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 123156241842222) (lf 7969795170742057713700) (lf 1269787)) (node (lf 139100906021021) (lf 837753097467363352) (lf 139100906021021) (lf 139100906021021)) (node (lf 51132995575837) (lf 981896874993287244) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007727) (lf 1062968266563772504) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 117658683621440) (lf 1099008062591434790) (lf 1269903)) (node (lf 50033081294923) (lf 963856087936040988) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693605) (lf 115461539487826) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 990889780730806280) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 134153035546632) (lf 155659)) (node (lf 15100813469) (lf 1135019269370642508) (lf 1098997067743428650) (lf 15100813469)) (node (lf 6241755211) (lf 85769423683612) (lf 6241755211) (lf 6241755211)) (node (lf 16040911047) (lf 122608834625544) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3449251) (lf 1098981672567144460) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 85766202163216) (lf 1098986073834946620) (lf 11142328850567594852366)) (node (lf 925713) (lf 1135009369000722484) (lf 925713) (lf 925713)) (node (lf 16846315731) (lf 882810541331480612) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 107212584943640) (lf 7305757411287486660628) (lf 1237015)) (node (lf 66524816023577) (lf 112157702848528) (lf 8560262143176444936274) (lf 66524816023577)) (node (lf 136903762043033) (lf 8043744288718243676218) (lf 136903762043033) (lf 136903762043033)) (node (lf 8255135803) (lf 1044938474623066172) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 119857706909748) (lf 8117450188125295378468) (lf 33537050976269)) (node (lf 1663171) (lf 9297996766251510611992) (lf 1663171) (lf 1663171)) (node (lf 778331) (lf 8043744299713359953998) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 882782497342062600) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 1044946171204288520) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 136352529055828) (lf 7969876243231931924530) (lf 10773348927598900822020)) (node (lf 51132458639373) (lf 85769423847452) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742763) (lf 860268902083624972) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758472325) (lf 3506559) (lf 1098989369148653580) (lf 13758472325)) (node (lf 837769598262853778) (lf 117653515911184) (lf 1099005865044541500) (lf 837769598262853778)) (node (lf 51133264076883) (lf 1008919572671742004) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 909832139229970470) (lf 8121147447) (lf 8121147447))) (node (node (lf 7896026202252887867526) (lf 107212853215260) (lf 8117459186528457113620) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 117655261069328) (lf 1099008067020619880) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 113255335444544) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227422780) (lf 1062957277017636932) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121506840682645) (lf 1008913531129298998) (lf 1098993768805842980) (lf 121506840682645)) (node (lf 118211393151111) (lf 927825091759816728) (lf 118211393151111) (lf 118211393151111)) (node (lf 1153045214564941984) (lf 1135026961187029076) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227907) (lf 1044916484389896200) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 6051198665889813790732) (lf 13221666949)) (node (lf 1515685) (lf 1117012567442522202) (lf 8707709980683172020280) (lf 1515685)) (node (lf 1062970472097464460) (lf 5637570606) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429788193594314408012) (lf 1044940126306500620) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 3422740499) (lf 107214597963792) (lf 6936714443421567451156) (lf 3422740499)) (node (lf 11363464596172608782372) (lf 136347495333904) (lf 8707809066472044118084) (lf 11363464596172608782372)) (node (lf 119311441748119) (lf 8264979114614571089974) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 1044928579018416170) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 119307280507029) (lf 10939170862) (lf 1099005862360186900) (lf 119307280507029)) (node (lf 33539064504349) (lf 6862891440528599253016) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605909) (lf 1135030259721961536) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 972892981051457618) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778273) (lf 1008908582051905594) (lf 7969822193439333613606) (lf 778273)) (node (lf 7047012361) (lf 1116976278525575192) (lf 7047012361) (lf 7047012361)) (node (lf 1892515) (lf 9150593986731289870426) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 828755793682972680) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677860873) (lf 3162467) (lf 8707610877302113878028) (lf 1677860873)) (node (lf 1941675) (lf 83566373568528) (lf 1098993770148020280) (lf 1941675)) (node (lf 7583948877) (lf 138546787516462) (lf 7583948877) (lf 7583948877)) (node (lf 16040911055) (lf 909832138022010900) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 123158389325840) (lf 6789203541226405904404) (lf 29139004497941)) (node (lf 135801968418983) (lf 1116994970222805008) (lf 8560235114981610897478) (lf 135801968418983)) (node (lf 53332287348761) (lf 1008906379606097974) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905641238713) (lf 846777891391242296) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959644171) (lf 136350381572142) (lf 7231952429390097743908) (lf 3959644171)) (node (lf 532543) (lf 963853888912785432) (lf 532543) (lf 532543)) (node (lf 139103322218715) (lf 1135019264605585484) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 1044956066809110620) (lf 909407) (lf 909407))) (node (node (lf 1564823) (lf 123156241842240) (lf 6936804527508742930474) (lf 1564823)) (node (lf 99740291233316286277107722) (lf 1134992876326256668) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638241477) (lf 105012755791880) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 882806686598234120) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 972885277557686280) (lf 1138821)) (node (lf 303139) (lf 1008919579315667022) (lf 7969822200036403380274) (lf 303139)) (node (lf 59928551710789) (lf 918820091528314908) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 118760074313736) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143965709) (lf 3219847) (lf 7969876222341210996748) (lf 42333143965709)) (node (lf 32439150206995) (lf 963856087935844368) (lf 8117477222917199183932) (lf 32439150206995)) (node (lf 102157552558725185994768402) (lf 119852807749684) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028083) (lf 972882533879054372) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691175955) (lf 1008913529116033048) (lf 8117414150532183326740) (lf 3691175955)) (node (lf 16711622839) (lf 963883575726948368) (lf 8707854110164899299410) (lf 16711622839)) (node (lf 1117015867454570648) (lf 9150566947541339553850) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980598971) (lf 891820484734795844) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 10939662388) (lf 7748524313849688014884) (lf 85835946946058649289785356)) (node (lf 6778691653) (lf 981868287690801176) (lf 6778691653) (lf 6778691653)) (node (lf 1827035) (lf 9150566958536455831630) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 1044912086343319560) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 990907372917112840) (lf 2483101701)) (node (lf 1368103) (lf 1008923977362178134) (lf 1098987172675502130) (lf 1368103)) (node (lf 130305886871749) (lf 8265105201110486532124) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 860280996711710732) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154255887) (lf 112161125400643) (lf 8560262104693537964044) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 136347495284752) (lf 8560181070686570725444) (lf 8929061901273685835922)) (node (lf 51132995624981) (lf 7516880948) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 1062954526560845862) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 927848736091652124) (lf 8117513229723985657876) (lf 48929945329673)) (node (lf 138001394393267) (lf 119854284357648) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 117653516222528) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 909835989198389318) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572181645) (lf 1135007172595253302) (lf 1098997067340775460) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 83570400591896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 876647) (lf 136347495825492) (lf 876647) (lf 876647)) (node (lf 3457287) (lf 846766893925957640) (lf 3457287) (lf 3457287)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 7453151215494289850380) (lf 2617368583)) (node (lf 1400875) (lf 1117015863829921888) (lf 7969876246530466807864) (lf 1400875)) (node (lf 5302214727) (lf 102262098051118) (lf 5302214727) (lf 5302214727)) (node (lf 16980484331) (lf 134153237528588) (lf 16980484331) (lf 16980484331))) (node (node (lf 10134659219) (lf 13086752784) (lf 7969732111551181389844) (lf 10134659219)) (node (lf 31339772698647) (lf 927841584031383568) (lf 8707836088069808390212) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 1008906378532094006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543862660726840) (lf 882810542271004722) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 119309428007061) (lf 10939269166) (lf 1098969579549671460) (lf 119309428007061)) (node (lf 68723839311925) (lf 7895909108658213191704) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605853) (lf 927853679062138956) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 1062964973599031378) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778263) (lf 1116994973108994106) (lf 8707709970787567370278) (lf 778263)) (node (lf 7047159877) (lf 1116978477548290076) (lf 7047159877) (lf 7047159877)) (node (lf 1990851) (lf 1117015860944175200) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 1044928579017981960) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1812045835) (lf 3211625) (lf 6936777489418304241676) (lf 1812045835)) (node (lf 15906201741) (lf 918817891967762448) (lf 8560280143281303289912) (lf 15906201741)) (node (lf 647185) (lf 918834384642424884) (lf 647185) (lf 647185)) (node (lf 70926084186217) (lf 1044940126843371540) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 83417800140907063963435012) (lf 136352529055760) (lf 8560090972305744085012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 5637668880) (lf 1098999268645765190) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 102260219052090) (lf 6510288981) (lf 6510288981)) (node (lf 136904835801273) (lf 909832140437930040) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550643867) (lf 100060054863924) (lf 8560118002699601379364) (lf 12550643867)) (node (lf 1564859) (lf 1116976278525083672) (lf 1564859) (lf 1564859)) (node (lf 139103053766813) (lf 9150548943038434689100) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 1062977068226936936) (lf 2105583) (lf 2105583))) (node (node (lf 1318945) (lf 136350381572160) (lf 1098979475557122090) (lf 1318945)) (node (lf 113813212455051) (lf 837755296893321244) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443547845) (lf 105014366601224) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 972878680487821320) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 134153572483080) (lf 1138823)) (node (lf 1351843) (lf 1135020368882270286) (lf 1098979476093993010) (lf 1351843)) (node (lf 59928551710733) (lf 9298077833243826683932) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121032805) (lf 127556167467016) (lf 8121032805) (lf 8121032805))) (node (node (lf 9887797112474236461066) (lf 3441021) (lf 1098986070613721100) (lf 9887797112474236461066)) (node (lf 63225878437907) (lf 1116978477548142608) (lf 1098993770416455740) (lf 63225878437907)) (node (lf 133605361377491) (lf 138546787123252) (lf 133605361377491) (lf 133605361377491)) (node (lf 138555110105330) (lf 134153237725220) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10268893319) (lf 1116999920173121560) (lf 7305793440084505690132) (lf 10268893319)) (node (lf 1531963) (lf 117653516222480) (lf 8560280160873489334360) (lf 1531963)) (node (lf 1794139) (lf 1135009369001164858) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 945863680263340100) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 837769597188259894) (lf 1098987171735978020) (lf 85837127663781805736230924)) (node (lf 125907840311429) (lf 1134990677303099416) (lf 125907840311429) (lf 125907840311429)) (node (lf 6510321753) (lf 1135020364117442638) (lf 6510321753) (lf 6510321753)) (node (lf 8657969217) (lf 801722100888010760) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 1062968266563715080) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 1117010368419266646) (lf 8560262125584258891826) (lf 10847144912192639614982)) (node (lf 130305886871693) (lf 1008892085954936860) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 882810539720867852) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 89620666875920) (lf 8707854071681992327180) (lf 13892706443)) (node (lf 33538661834789) (lf 4295393296) (lf 7969903274725300846660) (lf 33538661834789)) (node (lf 48933972254741) (lf 117655261069364) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 882810541734133802) (lf 16712130743) (lf 16712130743))) (node (node (lf 48932092846089) (lf 981891931620196380) (lf 8117540251321749930004) (lf 48932092846089)) (node (lf 9224227824150620029098) (lf 1117015860944044048) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 138546787287104) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 972888583004946506) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117288054694580748428) (lf 918836589504331834) (lf 8707908128071660404772) (lf 8117288054694580748428)) (node (lf 5973270597) (lf 963853890657894424) (lf 5973270597) (lf 5973270597)) (node (lf 1892581) (lf 9150566962934502342742) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 945846087204503560) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 8707529812508821061644) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 136350381572208) (lf 1098986073566511160) (lf 10994736881380117200906)) (node (lf 131405532684431) (lf 1117005965339246638) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676941) (lf 860280997248581652) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 113262784528400) (lf 1098968478964285460) (lf 12013723795)) (node (lf 65424633258007) (lf 1008906378532012048) (lf 1098999268511547460) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 8265060179407863906358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554777) (lf 972882534818578482) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7969822190145161576596) (lf 113260637044782) (lf 8707628904894762926116) (lf 7969822190145161576596)) (node (lf 11658900734477227950108) (lf 9297861658262689251352) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 68725987057741) (lf 927853680941187148) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056891) (lf 990910678095855704) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 112163272884288) (lf 1098993768940060710) (lf 1319055)) (node (lf 729097) (lf 85766202359836) (lf 729097) (lf 729097)) (node (lf 7315726437) (lf 105015306608690) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 882803388063301640) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033517067) (lf 3342701) (lf 7969822179145682452492) (lf 5033517067)) (node (lf 1548429) (lf 981868287690473488) (lf 1099008063799394360) (lf 1548429)) (node (lf 794701) (lf 1116992771199516724) (lf 794701) (lf 794701)) (node (lf 7986896947) (lf 134153237594132) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321931657363) (lf 89620398587928) (lf 7305739396888977145876) (lf 86321931657363)) (node (lf 31339772813337) (lf 7516717072) (lf 1098993771355979850) (lf 31339772813337)) (node (lf 5973385241) (lf 1116994970222854202) (lf 5973385241) (lf 5973385241)) (node (lf 9187586568371679461560) (lf 1044957721445335096) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627467) (lf 4496818228) (lf 7969840206738331500580) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 819738700702728216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053652125) (lf 1008918474234003532) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056431) (lf 134155988697183) (lf 2056431) (lf 2056431))) (node (node (lf 6509830173) (lf 112163272949836) (lf 1098981674580410410) (lf 6509830173)) (node (lf 129206509461643) (lf 8264979100320919928860) (lf 129206509461643) (lf 129206509461643)) (node (lf 1892455) (lf 105015306240008) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 134152767078408) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3195187) (lf 990895278289027080) (lf 548869)) (node (lf 6509830161) (lf 112161125695564) (lf 8560181056392919564330) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 85767544635420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577798375) (lf 107758515421192) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3375481) (lf 7969840193544191967244) (lf 11476787339)) (node (lf 1062952877562298508) (lf 85764994203664) (lf 8117450201319434911804) (lf 1062952877562298508)) (node (lf 7583932433) (lf 963872580610506804) (lf 7583932433) (lf 7583932433)) (node (lf 16443662515) (lf 860288694903832612) (lf 16443662515) (lf 16443662515))) (node (node (lf 83572884127876) (lf 918823944382414872) (lf 8707691946493453205524) (lf 83572884127876)) (node (lf 35737953542169) (lf 963882476215304208) (lf 1098999268914200650) (lf 35737953542169)) (node (lf 8120901657) (lf 1008908577555513402) (lf 8120901657) (lf 8120901657)) (node (lf 8389615675) (lf 882808887433527356) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944730714125) (lf 13086916660) (lf 7453367401470543560740) (lf 15944730714125)) (node (lf 680003) (lf 9150404799263056248856) (lf 680003) (lf 680003)) (node (lf 1135030266232406172) (lf 981897974504915022) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1958079) (lf 738667307118723080) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3244349) (lf 1062958370958917640) (lf 1597579)) (node (lf 1315079680977813508) (lf 7516880963) (lf 8707709977384637136946) (lf 1315079680977813508)) (node (lf 6241755149) (lf 963856087936303132) (lf 6241755149) (lf 6241755149)) (node (lf 136355080093924) (lf 16375078920) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13758472331) (lf 3408255) (lf 8117477196528920117260) (lf 13758472331)) (node (lf 133603213631667) (lf 112155286683664) (lf 8707854098070271393852) (lf 133603213631667)) (node (lf 1089988771729391762) (lf 1008918473160097844) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147507) (lf 860290894061338662) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159239) (lf 878301993364799516) (lf 8560172037099036901396) (lf 12282159239)) (node (lf 67623924949035) (lf 138546787287056) (lf 1099008065946878040) (lf 67623924949035)) (node (lf 121510733439179) (lf 112157702848576) (lf 121510733439179) (lf 121510733439179)) (node (lf 68726792364093) (lf 1044942878508122180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730843) (lf 107214598209590) (lf 8117513238520078680100) (lf 121508719730843)) (node (lf 1026932878448541828) (lf 8265060162915189489688) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1153045214564942040) (lf 1008926169741606996) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304157634784) (lf 945837291111350280) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 11074117765) (lf 3227987) (lf 1062977062656868360) (lf 11074117765)) (node (lf 1368229) (lf 119854284357699) (lf 7231970454783723536440) (lf 1368229)) (node (lf 1062970472097464516) (lf 100059182432302) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941613) (lf 972854491702034444) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 4496719888) (lf 6272631656766815633428) (lf 1204243)) (node (lf 31339638464533) (lf 119852807651344) (lf 7969939303522319876164) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1135030259721961524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 972870984376451114) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054252200188107210760) (lf 1116982328255512604) (lf 8707854076080038838292) (lf 84628054252200188107210760)) (node (lf 35738222026805) (lf 702645107840745496) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057755) (lf 1117012562409111616) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224522429) (lf 1062960569982378058) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270363) (lf 963877535123947578) (lf 6936777503711955402790) (lf 270363)) (node (lf 581641) (lf 1008889886931681304) (lf 581641) (lf 581641)) (node (lf 1925351) (lf 1117010363386036310) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 134151424737288) (lf 3326221) (lf 3326221)))) (node (node (node (lf 891803995751956615) (lf 3490145) (lf 8707601870102859120652) (lf 891803995751956615)) (node (lf 1400997) (lf 1135043458626453624) (lf 7969903268128231079992) (lf 1400997)) (node (lf 8781650092016033906830) (lf 123152819290158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 846758100181942292) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 119857706909712) (lf 6789167512429386874900) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 918836583665713168) (lf 1098989373040967750) (lf 101717107957927)) (node (lf 48934106603545) (lf 8043744286519220420662) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956283609) (lf 1062954527366152242) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3959660571) (lf 123158389325870) (lf 8560090981101837107236) (lf 3959660571)) (node (lf 16980091037) (lf 83567179104280) (lf 16980091037) (lf 16980091037)) (node (lf 68725718556701) (lf 1008918473160163404) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007711) (lf 134154915668056) (lf 1007711) (lf 1007711))) (node (node (lf 1564827) (lf 117660831105088) (lf 6789203553321033809962) (lf 1564827)) (node (lf 99740291233317385855918146) (lf 981870486713958428) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 6778560549) (lf 120959097626716) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1044932977064558600) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 891820483057057800) (lf 548883)) (node (lf 15100813465) (lf 113262784577614) (lf 1098999266766716970) (lf 15100813465)) (node (lf 7315497035) (lf 1116978477548437532) (lf 7315497035) (lf 7315497035)) (node (lf 16040911015) (lf 111063492804616) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3506553) (lf 7305793435686459179020) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 918820090991050768) (lf 7969885255928744820796) (lf 11142328850567594819598)) (node (lf 7584096273) (lf 112155286831156) (lf 7584096273) (lf 7584096273)) (node (lf 16846315699) (lf 891817740586237988) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 963859940656201752) (lf 7453331363877431509012) (lf 1677910023)) (node (lf 11511056563710617616408) (lf 1117004865827602448) (lf 8707836095766389784658) (lf 11511056563710617616408)) (node (lf 136904298930329) (lf 8265105217603160948794) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980599027) (lf 1062952873400983612) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 119859854393396) (lf 8560172045895129923620) (lf 51129237020685)) (node (lf 1728707) (lf 918817891968090136) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 8265105228598277226574) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 891789696731021320) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3408193) (lf 1062960569982205960) (lf 1089541)) (node (lf 10773348927598900822020) (lf 138551552344148) (lf 8560172053591711318066) (lf 10773348927598900822020)) (node (lf 59928551661581) (lf 1116978477548601372) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255266859) (lf 666609717040283660) (lf 8255266859) (lf 8255266859))) (node (node (lf 13758603405) (lf 3539327) (lf 8117513225325939146764) (lf 13758603405)) (node (lf 1089973376620322978) (lf 119852807602192) (lf 1099008064067829820) (lf 1089973376620322978)) (node (lf 48933972369477) (lf 113257214492724) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986896983) (lf 972882534013272102) (lf 7986896983) (lf 7986896983))) (node (node (lf 1253401) (lf 918823944650850332) (lf 8560181044298291658772) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 1117010363385823248) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 981897974504865856) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 1062957271447494724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682637) (lf 100066497790006) (lf 8117540260117842952228) (lf 121506840682637)) (node (lf 127007486173319) (lf 8043708241229526974488) (lf 127007486173319) (lf 127007486173319)) (node (lf 1153045214564909216) (lf 123152819290196) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293443) (lf 1062930883167813640) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 6789068428839538032652) (lf 13221798021)) (node (lf 1908901) (lf 1135026965952036954) (lf 1098981675519934520) (lf 1908901)) (node (lf 8707854107422429315212) (lf 7516618798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590604) (lf 1044912086343999500) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422773267) (lf 102265520603152) (lf 7231862348601457147924) (lf 3422773267)) (node (lf 11363464596172608782356) (lf 138546787024912) (lf 1098993770953326660) (lf 11363464596172608782356)) (node (lf 135804250415303) (lf 918834384642506806) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259417176) (lf 1062954526829281322) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 119309428007063) (lf 13086654510) (lf 1099008061383475220) (lf 119309428007063)) (node (lf 68723570860085) (lf 702645109048705048) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294557) (lf 136347495825472) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104127525053) (lf 972892974609006674) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221207) (lf 1008913531397734458) (lf 7231970444888118886438) (lf 221207)) (node (lf 729157) (lf 1134990677303492632) (lf 729157) (lf 729157)) (node (lf 1990891) (lf 9298167939321234718810) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 846770192460890120) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9739988966106397196292) (lf 3195235) (lf 1098969577939058700) (lf 9739988966106397196292)) (node (lf 11476967565) (lf 819738698689216528) (lf 8560262128882793775160) (lf 11476967565)) (node (lf 5302231057) (lf 1135043453861691438) (lf 5302231057) (lf 5302231057)) (node (lf 131407344877774) (lf 945860935041040404) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46731190542357) (lf 10939662352) (lf 6936777493816350752788) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 1135009369000722448) (lf 8560262136579375169606) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 9150593966940080570422) (lf 8120901719) (lf 8120901719)) (node (lf 136905641107641) (lf 882810542673657912) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6107389979) (lf 138549404860462) (lf 7305739405685070168100) (lf 6107389979)) (node (lf 516155) (lf 981868287690702872) (lf 516155) (lf 516155)) (node (lf 123709890977949) (lf 8043744298613848326220) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 1062970465587028060) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826967) (lf 123158389325888) (lf 7969822195638356869162) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 6863008536317934354460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638241445) (lf 76972189384712) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 891813885987192840) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 990899676335603720) (lf 1204357)) (node (lf 319523) (lf 113260637323342) (lf 8117396152626348228658) (lf 319523)) (node (lf 42336231399437) (lf 8043699236229295472668) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 118753631862792) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887580933094851559428) (lf 3375485) (lf 8117450174931155845132) (lf 9887580933094851559428)) (node (lf 63225878454323) (lf 981870486713761808) (lf 8560199080687033729084) (lf 63225878454323)) (node (lf 102158438002440724053245970) (lf 123151745286196) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 990896932388569124) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838659591) (lf 89620399128600) (lf 8560136008302017871892) (lf 5838659591)) (node (lf 136901614297241) (lf 1008919572671741968) (lf 1098999269451071570) (lf 136901614297241)) (node (lf 136354006220952) (lf 9150593969139103825978) (lf 136354006220952) (lf 136354006220952)) (node (lf 16846315739) (lf 909834889686761540) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 7516741684) (lf 7969885242734605287460) (lf 85837127537679366701088780)) (node (lf 5704818693) (lf 1008889885857677336) (lf 5704818693) (lf 5704818693)) (node (lf 1827031) (lf 9298140911126400680014) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 1062926485121237000) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1044950569250865160) (lf 4630585349)) (node (lf 30239724199943) (lf 117658683834454) (lf 8117477217419641045042) (lf 30239724199943)) (node (lf 112713566560397) (lf 8265123215508996046876) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 860285394758287372) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154239499) (lf 10939662403) (lf 8707836057283482812428) (lf 3154239499)) (node (lf 33538930286643) (lf 138546786975760) (lf 8707755023276515573828) (lf 33538930286643)) (node (lf 46734814781461) (lf 138546787287092) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 134153237741606) (lf 16712130803) (lf 16712130803))) (node (node (lf 48932092846101) (lf 107212853379100) (lf 8560235087493820203028) (lf 48932092846101)) (node (lf 102816351084699) (lf 1117012562409111568) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 123151745450048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 1044943978019749958) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719730837) (lf 1135014320695902262) (lf 8560280132286187012132) (lf 121508719730837)) (node (lf 1035945575395639430) (lf 1116976278525345816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942183) (lf 138546787516500) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 882795691481792520) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 7969660049559096819724) (lf 2617434119)) (node (lf 32438747488267) (lf 1117015865977405536) (lf 8117450199120411656248) (lf 32438747488267)) (node (lf 131405532717255) (lf 7516717102) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726093) (lf 134149814607884) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403094675) (lf 112161125400592) (lf 8117306064141126238228) (lf 10403094675)) (node (lf 65424767508519) (lf 100061195714576) (lf 1098997069488259140) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 100063074844726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 882803389875388466) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 119309428072601) (lf 13086752814) (lf 6789167521225479897124) (lf 119309428072601)) (node (lf 68723839311901) (lf 8043483061248158040088) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767885) (lf 7896134317226884448332) (lf 53332555767885) (lf 53332555767885)) (node (lf 9445872513899808129212) (lf 1062964968028889170) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614215221262) (lf 1135009371618508858) (lf 1098981674311974950) (lf 86441664369572614215221262)) (node (lf 5973254153) (lf 1134992876326207516) (lf 5973254153) (lf 5973254153)) (node (lf 1990819) (lf 1135030259722092640) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 134151827439624) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2885787659) (lf 3178861) (lf 1098976175008923660) (lf 2885787659)) (node (lf 1548453) (lf 927825091356721168) (lf 8707854095871248138296) (lf 1548453)) (node (lf 7584096335) (lf 100061195714612) (lf 7584096335) (lf 7584096335)) (node (lf 7584194665) (lf 1044957719029415956) (lf 7584194665) (lf 7584194665))) (node (node (lf 83418980732527781374738436) (lf 138549404860432) (lf 1098976175545794580) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 117653516058640) (lf 8707908146763358076998) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 963872580610555962) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302812360920) (lf 972878680957845560) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698127515) (lf 102265520603188) (lf 8707691955289546227748) (lf 14698127515)) (node (lf 1564855) (lf 1134990677303001112) (lf 1564855) (lf 1564855)) (node (lf 139103322218701) (lf 8265123241897275113548) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105567) (lf 1062977062656868447) (lf 2105567) (lf 2105567))) (node (node (lf 2214830105) (lf 136352529055808) (lf 7453331375972059414570) (lf 2214830105)) (node (lf 120410282221707) (lf 7527109337371195686940) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443547813) (lf 105014500835336) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 990893079265738760) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 945864778902454280) (lf 1204359)) (node (lf 1368227) (lf 117660831105108) (lf 7231970451485188653106) (lf 1368227)) (node (lf 6241755205) (lf 927827290783072284) (lf 6241755205) (lf 6241755205)) (node (lf 8121098345) (lf 127550328922120) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887797112474035109892) (lf 3506557) (lf 8560181039900245147660) (lf 9887797112474035109892)) (node (lf 92487031301390908245950482) (lf 1134992876326060048) (lf 8117540273311982485564) (lf 92487031301390908245950482)) (node (lf 133605092909203) (lf 927853678659469364) (lf 133605092909203) (lf 133605092909203)) (node (lf 136355885498596) (lf 134151425220644) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12282175639) (lf 1135014318682636312) (lf 7453367392674450538516) (lf 12282175639)) (node (lf 33539064487979) (lf 119852807913488) (lf 8707854113463434182744) (lf 33539064487979)) (node (lf 51133398278219) (lf 9298276008120105762874) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 972885284470063172) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 100066497396790) (lf 8117477209723059650596) (lf 86322065875085)) (node (lf 125358017388738) (lf 7600977376260437671960) (lf 125358017388738) (lf 125358017388738)) (node (lf 106390194929471084095537184) (lf 981902372551442516) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657838145) (lf 828743699054886920) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 134154914824200) (lf 2483200005)) (node (lf 12282290311) (lf 1135024766928781398) (lf 1098997068280299570) (lf 12282290311)) (node (lf 130306960629957) (lf 9298167905236374257692) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846250187) (lf 882782499154460684) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706439) (lf 85766403489808) (lf 1098999264753451020) (lf 13892706439)) (node (lf 33538661834773) (lf 112155286732816) (lf 8117477227315245695044) (lf 33538661834773)) (node (lf 51132995510293) (lf 1008926169741606964) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 882798991828877354) (lf 16577880279) (lf 16577880279))) (node (node (lf 84626873552489231146975240) (lf 1008895937198424092) (lf 8560262109091584475156) (lf 84626873552489231146975240)) (node (lf 9224227824150620029082) (lf 1135030259721961488) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 981902372551442496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 972888576562495562) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414157133615939732) (lf 918841538850160698) (lf 1099005863433928740) (lf 8117414157133615939732)) (node (lf 7047012421) (lf 9150548914451132366872) (lf 7047012421) (lf 7047012421)) (node (lf 1925349) (lf 9298140915524447191126) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 972867685371379720) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 1098959682334261260) (lf 13355835527)) (node (lf 12550758539) (lf 136352529055856) (lf 7969885253729721565240) (lf 12550758539)) (node (lf 1071978770998051014) (lf 7516880942) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484301) (lf 860285395295158292) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161207443) (lf 10939432976) (lf 6936723450620822208532) (lf 14161207443)) (node (lf 65424633159703) (lf 100063074762768) (lf 8707908145663846449220) (lf 65424633159703)) (node (lf 1777753) (lf 9150503894947532996662) (lf 1777753) (lf 1777753)) (node (lf 136905775554745) (lf 972875382422962226) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 972878684850667668) (lf 10939433006) (lf 1098971778572959780) (lf 972878684850667668)) (node (lf 11658900736126696718364) (lf 83566373748760) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 53332555702301) (lf 9150512914241415659596) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056887) (lf 1044953867785855064) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 113262784528448) (lf 1098997067474993190) (lf 1564833)) (node (lf 860169) (lf 918820090991247388) (lf 860169) (lf 860169)) (node (lf 7047258181) (lf 105015709261880) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 891810587452260360) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597722763) (lf 3285391) (lf 8560117989505461846028) (lf 9597722763)) (node (lf 1941693) (lf 1008889885857349648) (lf 7305793462074738245692) (lf 1941693)) (node (lf 925773) (lf 1135007169977434164) (lf 925773) (lf 925773)) (node (lf 7718199347) (lf 134150351478804) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657349) (lf 83567380430872) (lf 7748461254658811691028) (lf 86321931657349)) (node (lf 66524279136309) (lf 136347495432208) (lf 8560262138778398425162) (lf 66524279136309)) (node (lf 66526426865689) (lf 1135009369000771642) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445854497302006923448) (lf 1062954527768805432) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698111115) (lf 13086752820) (lf 8117414159328276348964) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 7896026202248525037592) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135030266232520908) (lf 9150593979034708475980) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056383) (lf 134155989672040) (lf 2056383) (lf 2056383))) (node (node (lf 2214797329) (lf 963882483530252364) (lf 7305793452179133595690) (lf 2214797329)) (node (lf 8634058124478226456770) (lf 837755300114546716) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7047274535) (lf 105015708942344) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 882808885621522440) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90119) (lf 3227955) (lf 1044938474622779400) (lf 90119)) (node (lf 6510092321) (lf 112163273179212) (lf 8707773023381373927466) (lf 6510092321)) (node (lf 1679437) (lf 963856087936139292) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 108864469516296) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3408249) (lf 8560136003903971360780) (lf 13624270987)) (node (lf 25841409253391) (lf 85765396856848) (lf 8560172059089269456956) (lf 25841409253391)) (node (lf 925793) (lf 1008908577555300404) (lf 925793) (lf 925793)) (node (lf 16577880275) (lf 860290893927120932) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771907383428) (lf 918841536568459288) (lf 1098979474080727060) (lf 85771907383428)) (node (lf 66524816023605) (lf 981896874993221648) (lf 1099005865984065610) (lf 66524816023605)) (node (lf 136904298930391) (lf 102262098264122) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255332411) (lf 972882535489667132) (lf 8255332411) (lf 8255332411))) (node (node (lf 18143888187405) (lf 117658683621428) (lf 7748515306650433257508) (lf 18143888187405)) (node (lf 1614019) (lf 837753097870065688) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 1008919572671791182) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 828739301008310280) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3277117) (lf 134153706717192) (lf 1335443)) (node (lf 1315106070263537698) (lf 13087146068) (lf 1098981675117281330) (lf 1315106070263537698)) (node (lf 7315496973) (lf 981870486714220572) (lf 7315496973) (lf 7315496973)) (node (lf 1925227) (lf 16376127496) (lf 1925227) (lf 1925227))) (node (node (lf 10537246853) (lf 3441023) (lf 8560199054298754662412) (lf 10537246853)) (node (lf 133602945163411) (lf 113254932529168) (lf 1098999267974676540) (lf 133602945163411)) (node (lf 1089990970752647314) (lf 112157702848564) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147495) (lf 846767995786592294) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429642887) (lf 837759151358033948) (lf 8707745989688981749780) (lf 14429642887)) (node (lf 67623924883483) (lf 981902372551442448) (lf 1099005867192025180) (lf 67623924883483)) (node (lf 138003542139091) (lf 1117004865827602496) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227553884) (lf 1044942872669577284) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 88521223348365) (lf 963877534855512118) (lf 8560235096289913225252) (lf 88521223348365)) (node (lf 56630687883271) (lf 918817894384107544) (lf 56630687883271) (lf 56630687883271)) (node (lf 1013431976714764448) (lf 119854284357716) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162371) (lf 972858889278226440) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 134155988697096) (lf 13221601413)) (node (lf 1515687) (lf 119859854573658) (lf 7969840217733447778360) (lf 1515687)) (node (lf 990904631520952460) (lf 102258474123310) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930637) (lf 990896930777956364) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3422724115) (lf 13086654480) (lf 6567779561946705330196) (lf 3422724115)) (node (lf 33538661720085) (lf 123151745187856) (lf 8117513256112264724548) (lf 33538661720085)) (node (lf 119311441748167) (lf 136347495825460) (lf 119311441748167) (lf 119311441748167)) (node (lf 9150697582724241866934) (lf 990896932791222314) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252200188107194376) (lf 1116999920441557020) (lf 1098999265290321940) (lf 84628054252200188107194376)) (node (lf 35738222026781) (lf 702645108243398680) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555816989) (lf 123152819290176) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527069) (lf 134153976143946) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270359) (lf 981886984287633466) (lf 1098976176753754150) (lf 270359)) (node (lf 7047159879) (lf 9150593950447406153752) (lf 7047159879) (lf 7047159879)) (node (lf 1990887) (lf 1135024762163953750) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 945847186716147720) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 1098968478427414540) (lf 13745036271623)) (node (lf 1548459) (lf 702645106632753168) (lf 7969939296925250109496) (lf 1548459)) (node (lf 647245) (lf 1135030259721961518) (lf 647245) (lf 647245)) (node (lf 7449731119) (lf 882810540257738772) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 119859854393360) (lf 6936741465019331723284) (lf 1220629)) (node (lf 135802102669491) (lf 102260219002896) (lf 7969939304621831503942) (lf 135802102669491)) (node (lf 6510288983) (lf 8265105215404137693238) (lf 6510288983) (lf 6510288983)) (node (lf 141303956283577) (lf 1062947375842844722) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107144219) (lf 10939662382) (lf 1098976176619536420) (lf 6107144219)) (node (lf 138551150198940) (lf 918817891967991832) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725718491165) (lf 112157702914124) (lf 68725718491165) (lf 68725718491165)) (node (lf 974959) (lf 134154914881624) (lf 974959) (lf 974959))) (node (node (lf 1826971) (lf 119857706909760) (lf 6936777505910978658346) (lf 1826971)) (node (lf 99739700883462732043010058) (lf 1008892084880834588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906709733) (lf 127556167467103) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 134152364376072) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 909834881834975240) (lf 77978150488493595035746308)) (node (lf 123156108116120) (lf 963883583041880142) (lf 1099005863836581930) (lf 123156108116120)) (node (lf 5167996941) (lf 1134992876326354972) (lf 5167996941) (lf 5167996941)) (node (lf 16577781959) (lf 111057050353672) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7453367388276404027404) (lf 7453250302387237781643)) (node (lf 1466419) (lf 927827290380009488) (lf 8560181066288524214332) (lf 1466419)) (node (lf 1728595) (lf 5637668916) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 909832139095752740) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 963877532842246168) (lf 7748479269057321205780) (lf 3691192343)) (node (lf 11511308765289750364184) (lf 1135019264605519888) (lf 1098997070427783250) (lf 11511308765289750364184)) (node (lf 136354476007638) (lf 963872582355566650) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599019) (lf 134153237921852) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 123156241842228) (lf 8707745998485074772004) (lf 51131384569877)) (node (lf 1613893) (lf 83568521379864) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 963883577471844430) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 972854491231649800) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3440961) (lf 134153975185416) (lf 872488965)) (node (lf 1351813) (lf 981902379597906006) (lf 1098986073163857970) (lf 1351813)) (node (lf 59929625468941) (lf 1134992876326518812) (lf 59929625468941) (lf 59929625468941)) (node (lf 7181262891) (lf 860277698176778252) (lf 7181262891) (lf 7181262891))) (node (node (lf 918820095354028164) (lf 10939293712) (lf 1098993767195230220) (lf 918820095354028164)) (node (lf 1089971177395601554) (lf 123151745138704) (lf 7969885260326791331908) (lf 1089971177395601554)) (node (lf 48933972369429) (lf 119852807913524) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986896951) (lf 990896932522786854) (lf 7986896951) (lf 7986896951))) (node (node (lf 13745439023113) (lf 918841536836894748) (lf 1098987170662236180) (lf 13745439023113)) (node (lf 103916399648939) (lf 1135024762163740688) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139035) (lf 1008919572671742016) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020088513050138345532) (lf 134153573490756) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 121508719763613) (lf 107214598438966) (lf 8560262117887677497380) (lf 121508719763613)) (node (lf 1035945575865442498) (lf 963853888913047576) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 876645) (lf 1117015860944044116) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 134150350864392) (lf 3318163) (lf 3318163)))) (node (node (node (lf 882795696851353733) (lf 3408215) (lf 6936642381429482881036) (lf 882795696851353733)) (node (lf 1908921) (lf 123156241973344) (lf 7305793459875714990136) (lf 1908921)) (node (lf 1062970472097415308) (lf 138546787024942) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13429788193594314358860) (lf 1062954524816015372) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5570256915) (lf 107214866432016) (lf 7305649324896429572116) (lf 5570256915)) (node (lf 1499191) (lf 100059853537296) (lf 8117540277710028996676) (lf 1499191)) (node (lf 119311441649815) (lf 100061195796534) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259417144) (lf 134153237774378) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 101715631349909) (lf 100066497314862) (lf 6936723459416915230756) (lf 101715631349909)) (node (lf 68723570860061) (lf 7526974227183351070744) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 138546787516480) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131228) (lf 1044950569250971730) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 102265521045562) (lf 7453331373773036159014) (lf 221199)) (node (lf 860229) (lf 85765397004316) (lf 860229) (lf 860229)) (node (lf 1925315) (lf 1117012562409291866) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 882798990016725000) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1138699) (lf 3309923) (lf 6789167508031340363788) (lf 1138699)) (node (lf 12684976269) (lf 837753097467133968) (lf 8707836081472738623544) (lf 12684976269)) (node (lf 794703) (lf 837769590141796404) (lf 794703) (lf 794703)) (node (lf 62129856946281) (lf 972882532805312532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801155093) (lf 13087146000) (lf 7231925398996240449556) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 112155286831120) (lf 1098997069622476870) (lf 9076653869361651925158)) (node (lf 5973401625) (lf 1116992771199991862) (lf 5973401625) (lf 5973401625)) (node (lf 141303956185305) (lf 882806688410271800) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361555) (lf 138551552344110) (lf 7969822192339821985828) (lf 10537361555)) (node (lf 516151) (lf 1008889885857579032) (lf 516151) (lf 516151)) (node (lf 139103053766861) (lf 8265105227498765598796) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105595) (lf 134155184103516) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 10939662400) (lf 8117396148228301717546) (lf 1564815)) (node (lf 120410416455883) (lf 819740898383806492) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443613413) (lf 105013292728328) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 909828284765110280) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1044942872669356040) (lf 1335429)) (node (lf 352291) (lf 113262784806990) (lf 8560118010396182773810) (lf 352291)) (node (lf 59929625469003) (lf 8265060165114212745244) (lf 59929625469003) (lf 59929625469003)) (node (lf 1908841) (lf 120959097602056) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 8560172032700990390284) (lf 81000833945388945089052676)) (node (lf 32439284424723) (lf 1008892084880637968) (lf 8707773033276978577468) (lf 32439284424723)) (node (lf 102158438020455122562727954) (lf 7516717108) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 1044940127917113380) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 107212585173016) (lf 8707709960891962720276) (lf 5838921751)) (node (lf 16711622809) (lf 113257214492688) (lf 1099005866520936530) (lf 16711622809)) (node (lf 1117015867454570648) (lf 9298167921729048674362) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16846315707) (lf 909834883244310596) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 13087146036) (lf 8117459195324550135844) (lf 85837127663781805736280084)) (node (lf 55531042086981) (lf 83570400428056) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827023) (lf 1008919573745631310) (lf 1827023) (lf 1827023)) (node (lf 8658034753) (lf 134149813927944) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 134154512121864) (lf 1409392645)) (node (lf 56628540203047) (lf 117660831318102) (lf 1098989371698790450) (lf 56628540203047)) (node (lf 130306960629963) (lf 981870488190664732) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726059) (lf 860288693293219852) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239495) (lf 89620398407696) (lf 1098997065730162700) (lf 3154239495)) (node (lf 31339638579237) (lf 100059182432272) (lf 1098987173883461700) (lf 31339638579237)) (node (lf 51133264076869) (lf 981902372551442484) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 860285396771553322) (lf 16712130791) (lf 16712130791))) (node (node (lf 31338296188937) (lf 963877533110681628) (lf 8707809040083765051412) (lf 31338296188937)) (node (lf 138001260109995) (lf 1135026961187029008) (lf 138001260109995) (lf 138001260109995)) (node (lf 8191345281055680184474) (lf 7516880960) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 1044943972181205062) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730829) (lf 102265520652346) (lf 8707854084876131860516) (lf 121508719730829)) (node (lf 8486466157489704943750) (lf 8043744270026546003992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 942187) (lf 8265123247394833252438) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 891802890870751240) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 8117234002149041668108) (lf 4765048839)) (node (lf 58827831894059) (lf 1135030262339436640) (lf 8560172056890246201400) (lf 58827831894059)) (node (lf 113813078204559) (lf 112157702848558) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590605) (lf 860277698713649172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 112163272884240) (lf 8560027921910960783380) (lf 12013707411)) (node (lf 30239992635415) (lf 963870381587218448) (lf 8560280149878373056580) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1116992771199598646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070709319761976) (lf 909832140035276850) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 828750302635278484) (lf 112161125400622) (lf 6936741473815424745508) (lf 828750302635278484)) (node (lf 68723570810909) (lf 8264843990133075312664) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057749) (lf 8043708269816829296716) (lf 68725987057749) (lf 68725987057749)) (node (lf 9335178535360133824700) (lf 134154513014866) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319067) (lf 1135014320964337722) (lf 7453367402570055188518) (lf 1319067)) (node (lf 7046995977) (lf 819740897712701468) (lf 7046995977) (lf 7046995977)) (node (lf 8929278100447367282850) (lf 1135043453861691504) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 828760191729549320) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033271307) (lf 3244397) (lf 7231952416195958210572) (lf 5033271307)) (node (lf 1351821) (lf 83568521052176) (lf 1098999267706241080) (lf 1351821)) (node (lf 6510206993) (lf 1008906378532012084) (lf 6510206993) (lf 6510206993)) (node (lf 13577380161132323242088) (lf 1062954525352886292) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83418980840614172431630340) (lf 138551552344080) (lf 6936804515414115024916) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 119852807749648) (lf 1099005865715630150) (lf 1515577)) (node (lf 53332287332377) (lf 1008908577555349562) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445854497302812360888) (lf 990896933730746424) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 102259078152244) (lf 1098979475154468900) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 819738699360550936) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709890863261) (lf 981896876469731404) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105535) (lf 134155988697151) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 138551552344128) (lf 8117414162626811232298) (lf 2214830097)) (node (lf 129207314800843) (lf 837755298235498524) (lf 129207314800843) (lf 129207314800843)) (node (lf 15369543845) (lf 122606686879752) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 1044936275599491080) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 972886377069330440) (lf 1597575)) (node (lf 1400995) (lf 119859854393428) (lf 7969840214434912895026) (lf 1400995)) (node (lf 7315497029) (lf 8043708243428550230044) (lf 7315497029) (lf 7315497029)) (node (lf 13282196226605860044900) (lf 127558314950664) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9887797112474236461060) (lf 3539325) (lf 1098987170125365260) (lf 9887797112474236461060)) (node (lf 92487031319405306755432466) (lf 3490037776) (lf 8560262131081817030716) (lf 92487031319405306755432466)) (node (lf 133605361344659) (lf 112155823800372) (lf 133605361344659) (lf 133605361344659)) (node (lf 138554908754148) (lf 860280998456541222) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429659287) (lf 89620667023388) (lf 7748515297854340235284) (lf 14429659287)) (node (lf 67624059232307) (lf 123151745450000) (lf 1098999269853724760) (lf 67624059232307)) (node (lf 104576584825608357357961242) (lf 927853678659469376) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 972885278027612228) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 107214598045750) (lf 8560199067492894195748) (lf 103914386186389)) (node (lf 112163408068740) (lf 918817892505059352) (lf 112163408068740) (lf 112163408068740)) (node (lf 141302345474265) (lf 1008923970718318676) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249050873) (lf 846758097832804360) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 1044956066809085960) (lf 4630683653)) (node (lf 15503646887) (lf 1008926176385433690) (lf 1098999267303587890) (lf 15503646887)) (node (lf 121509793800333) (lf 1116978477548830748) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 891817738975625228) (lf 16846250155) (lf 16846250155))) (node (node (lf 113259295359110) (lf 107212852920336) (lf 1099005861823315980) (lf 113259295359110)) (node (lf 29140480991253) (lf 113254932578320) (lf 8560199085085080240196) (lf 29140480991253)) (node (lf 12544200349672429617172) (lf 119854284357684) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16577880247) (lf 909832139498405930) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054144109948558278664) (lf 1008913529384468508) (lf 8707836061681529323540) (lf 84628054144109948558278664)) (node (lf 9224227824150619963546) (lf 136347495825424) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 1008923970718318656) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 1044946177043005514) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615939724) (lf 927843788759089210) (lf 1099008062457217060) (lf 8117414157133615939724)) (node (lf 4765294601) (lf 8265123213309972791320) (lf 4765294601) (lf 4765294601)) (node (lf 1990885) (lf 1008923971792142422) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 990882084149297160) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 6789140486433576091660) (lf 11208417415)) (node (lf 15772115115) (lf 138549404860528) (lf 8117459206319666413624) (lf 15772115115)) (node (lf 999912930287337614) (lf 117655261069358) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135037413930598604) (lf 860288693830090772) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12013756563) (lf 13086916624) (lf 8707610881700160389140) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 1116992771199516688) (lf 1099005865581412420) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 1008906378532257846) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456473) (lf 990896933328093234) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320454294) (lf 117658683621422) (lf 6789203550022498926628) (lf 972878685320454294)) (node (lf 12685107357) (lf 83570400280600) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057693) (lf 9298086866831360507980) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 1044957723592818776) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 10939433024) (lf 8707854085975643488294) (lf 1826977)) (node (lf 7047159817) (lf 927827290380206108) (lf 7047159817) (lf 7047159817)) (node (lf 7047258149) (lf 105015977697340) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 945853783786012680) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10403029131) (lf 3482023) (lf 8707691942095406694412) (lf 10403029131)) (node (lf 1941645) (lf 83570400100368) (lf 7453367414664683094076) (lf 1941645)) (node (lf 630801) (lf 102258876825652) (lf 630801) (lf 630801)) (node (lf 16577896691) (lf 860278799299035172) (lf 16577896691) (lf 16577896691))) (node (node (lf 702645114753925252) (lf 878301993096364056) (lf 7969822183543728963604) (lf 702645114753925252)) (node (lf 35737953558553) (lf 138546787123216) (lf 8707836091368343273546) (lf 35737953558553)) (node (lf 8120967257) (lf 8265060181606887161914) (lf 8120967257) (lf 8120967257)) (node (lf 9445854496202495295672) (lf 134153237889080) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14698373275) (lf 112161125400628) (lf 8560136017098110894116) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 8043600154838469885976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1008927827197264028) (lf 9298167931624653324364) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023663) (lf 134156257845356) (lf 2023663) (lf 2023663))) (node (node (lf 4362346521) (lf 981896882039767116) (lf 7969876238833885413418) (lf 4362346521)) (node (lf 8043708269824413548682) (lf 9150422815860589019164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798631) (lf 105015977410568) (lf 7986798631) (lf 7986798631)) (node (lf 3457327) (lf 891816085010481160) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p36142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134e2ca84d289ab165426a45a98b2216a229ec5930a7914e62c985388a6f164c29b453b8b2614ea9a5c38b2695169e2c885a68b4b16442d245ab8b2216aaa18c389286150be18a942ea7f30e349fc537f8b2a4dfa9ccc22127314e361ba938ca87b012c9af543b836a040a3e7c88b0f9d1f763ee81d4a873067c0f8485390ce214a409c88b102550de0b981b8a86b09dc0dc54338c22182437b543180c6184c1db542f86ea1aec08e82f0a85b16243ce859ca77312049dc53b58f3a13dc2ac80ed28324ed4a12542b868e509aa14c7110ae61d4a252c38d0949509e2ac9408a84b07e41a3942382ca065aa10c7950b1a462c248885510ae228c44c885f109e4f240e384c48fb320d43ec5409840e50228c5c16d0e16124428f51878e260cea868d0d1230e4334259918aa83f16542c8850ea83b4b4489e84bd2635506e1ba811d05d922264458888a83316240fd85590b395056a0a9417a82e063c0c88f82a82f3ea40c58f90a82b3e7c7c4818d2009504e89492d5095e4b32a08d14725b612d498a540f8ee21de43a744a58d1e12928edc171014206e2870d0e123b612d48ec540da232502e94d84b52515129607184a4a81316243ce859d274e0df2a03c38b0c82175a9c1c04727050cf61b9833ca80b075c0f08156874b10c41d2540383be07b40ab5401809a0e929ffc0d9094d4ff69fe84b1095646229fed1a3096e461a9fdc7730c621d529fcc5930b2a12829fbc6110c1a1e1a14ec21905394fd61048156a34b0e3406c84a4a1ab1c4c19e50d1a34a434425890d4a34b12f425a91a4a7e70e3425247b990ba1ee29f8d2b708a64b0a9f7c0b305191ec62ff867b05b216e411d87b110e10cfe1b9833ea7db0dcc389833ea7d705cc0df53e98f161caa9f3c21700ea096a9f2d3e525a20f2c95753e587ae0efc9764c9999324f9484a841321754f9664c93e5082242629f2c417193342a48528429211d31ee2128421081e4af25b9c62b042e01d49cd825b26de1eea5b0cb7716c22dcc638830b18f52dce17f830319312d865bb8b7316c20c045b253e38ef21dbc37e53e18f1a1caa9efc11f09ad4da61c1862f26d24f5a9eec419082a4b629edc1d703c205629ecc3730d021a1419d53d7842e01ec12d483790ba20da9eac1d703c2057a3e5c85d0f954f4e3a5869aa7a310a42158f94a79f410c2599036a79b17142e3871ea79703c40cb53c989ea16729e3c66506e202cc14553c58f220dea3acc0ad01421d6402d802aa73701d49cd53c38bc618ac10b8075272e09649e0d36f0fc94efe9d8879f0f0d4ef603d8258900722444014161a322178c970415d82ba07640b042e186de0b829ddc4df09d62e7a153c02b26ae0a9c17853b9891a11d458053b790561ff645187fca76b21843eac8990fa94ece08f815ea7631c3c38685d6a75f18e433653ad8e2215cc3aa53ab8106100a9d4c57306ca1d5a9d3c83110cb219c43253a58e1605b419553a38b260dcc38e87868743012c1d053998d1e038c15741c38cfe175c35b869c838307040eb81c2a70f16e49cc864c8457177c11548938fce1ed644987b48dff4e8493685eb270e494a37dc6ff0ee21bea9d0c3dd1fe54e7e43b87e8909b213445187cca73b010c0d980aea73700bc21380c101314e6643a889110d5089e1098226a72f084c01c822ca72b18a432453938c56192243bc88310ed4e4643a86488f5f20dc3d7938f8fda08a29c6c6c502520bc29c5c7e504514e2633a8648a70f0f447f953858ba616fc9c1c43f07494e06346871d05614dfe362812909ad4df607c937b8fd61f2643e87c8907720ec44887baa6f31b643718786a6ef011c1d053758fa2219c44641098e2214e2081c109002a040a2d6c5910b5900162068004a6ab1b7c37787868c9f0e2c9aa464b8c9e16bc325536d8c52105c32653558c820234200533581aa034c0f8439f870e0e7a3acc19d034e02840f880d326691d5e3ab876f0eb14cd610e80af005606740d393348feb08849aa4005800a00049b644618b2e11823d8c7b10fe94d9632687f7a6ca1fda9b9c89110754dc61c383a4a6bf0e1c9af51598c5618a48ac536f91221fda9b5c62b26d521ce08f81f08f531ea4439536d8c520fa2402c83d110621121d1c38707451fce3f9889310094dae43a864ca6d30fa441f87faa6cf193441d9365912221d29b1c8930fe54d862f485eb23214d7e2f983a4a6bb035c083483f8f5e20fa3fcc7f311261fe23f8c8910fe14d6e06c8106a6b3048c093802aa6af0494090802a99af046c08c802a970b1c440ba853886fb0dac1be46a181ae0aba34dc6a10b7e1a6a5bbcb8519ae0c2417e8b7699af2e1466b82fb17312e1618382f9060a2e129aac0d70d0a0aba9a9c1d903c206fa9a8cba91afa13ac6b9534f84124d3608e815ea69705c40ba8402a6931ddc3ba81a1035607c29a3c1db03c606fa9a2c4b124d54d0e1de83d707a6407a114c21304514cf699d933d23020adc913533ba6760ad41609166a68327fc24889fca67f1ddc3b7817306794cf6926933ba2ee0aec90d524ba49219d49255339890e11c46ac533780b64cd602f81f0a65f011c99753338086041a899c4ad096e44ca998d331266600bc019904aa6674cc47cc80391f054cc60188037007a3e1298ed331216a10ac98e5331885a10a4858532f886a0e92996c20706f5) (ReplayFast.packedGroup 6 0x373c1be80b30e1605b4a64882aaa170d94a3388f111e62bf459d8b3f2a0a120423a8b0d163219742bd95090eae112c9a985f5049a092c12283f10386492c1798adf85f22b7aa84c3650cba15ec1428757089e112c2f9808d0c821a7413187170d0a4cfc3aa550586ca541457e8b3f068a12045758b0d02e619742bd90d50eae113ca83c685295154161b28483091a35346c083450cba15ec68c8757089e05cc2f990d52a071a1434e55018af2082c9f554ff84064f1c3cd87fd10560dfaa7ec1670a9a4f2a40ac1170d66075440a82e0a9e353c40bc82aaa9f717bc34c54f980a208eaa7bc06b028953c69cc94f1055953d607581f5032d53ce381872ca9e31a3429c53818ef24e0417854ef82420bb2a76c0ad06be4faaa75c0ad037153a614893a4a9cf0a4419554df822e537aa72c0d70555538e09484d8a9c31674456872aa9bf16341b686b305220b8440b88a0a9bb0e341c58536a9b71acc17043f587ea05f429d54d587de5352a6cc0f1228d535e08b86b3114d53563b787730a76534e0f18460a9a31c143818d12a99f1f640cc54cd82a6040aa65c7d90e55532640d94c906560a4467754c986da206c3d6832b02160a3c17854c782ce147aa62c1e30a75530e3e7882f06fd515e3889456a98305d42b681bea97f16f42e6869ca97b17a434e54bb8aea16aaa5cc85710c152de1be8199296b1f5c41854b390fe1482a58c16f02e200aaa57c10f028952b634191a4a95705cc9f654a98be61a72a53c7710ef21d52a52c7c510f5528e1318284a9431af43c3549f8d121e1aa4ec667051520fe41f87dea93718fc13154998e360cfaa4bc7110ad61d52a4ac7a70fca08b2a34c35528d1524e2f983a290e7165443954918f22523e1be872d291b21f4416548b81fa03ec01554898a124ecaa43c04904a1519e3d09466998f05d4a2b4acb998e122c5655485808e0e7a41cc22d0fde20e2a41c1e902ad520638583e30a4151fe10685a8a8fb4d5c179547b8e3a14f2a3cc11d05e151de02180aea8eb1f543ee47d98fb2227aa39c16d0e160cb2a38c1db03d20562a37c11d05e551b62f8839ca8d71f1c1be54698f220df2a33c20b0af216aaa32c20b0aee16aaa31c60708b951860ba853aa8bf184c1da545d82ce154ca2dc7030a415166414889ca8af0fbc29d54558bc6514ea209451a73e1932a27c3f3011d51361f7944b82fe1c7429d544981da065aa23c77f09b151160fc94218f360df23e3c7c710614fbe3ce837ca7bb09f49e4c27b089d22064198880a78b1f4441853bd82ce1c0c248851ea6d3199c146532d8e06147a8c5c1e902bd22b643e88609157113c22483ef0b0122a60888140914f075443748a581c61a3c15848a380220074083489990fa1cc23acc0430eb10a9e1ba82a6912f1aa4a1047b1842a1ec2448c7952791222e2c5918a9107106c9ee487f80f64da21d2c38b0749219e1b893ee90bb0dac9e2485b8c5e4ef2115c21304550896109822486ff0dac1bf428b86e20a2a12dc21704b5096610b825887db0e0c1f642e386de0b8a11dc21504750a361b8828c87d30e0c1f442df86de0b7a116c21304590a8610c82a0853f086414f483586d64cb21bdc36b06f50de61b5837886ef0dac1bb439987020e6224ac385092912661c2849889270e1424945218b1614823d9c8350f6520ce41a8832904720d44114817906a205a0eac86703a91f5e43387d69053219c42d47c790ce1f1a3e8c8670fa11fbe41487ee8f8b20a43e2480990522022007c85d001d1f0e42e87c2908f2174423405990fe01623ffc87f0ffd2036445880c90a3222c428487d9132225a42bc89910ad212e44c884a903b226440e486b914621aa3d6c8a30f59215645188549037228c40d480f9146203a413c87d104d206643e8818907b220c41e4825910620923dfc8830f7d1f8e44887e28f4f22443d348439122210a3b6c8a90ed92286456876c90e322943b6486f91561db2436c8a70ed921ae450876c8b7321b42dc47e390d616e23f0c8710b711f7e43785b883ab1f840ea47db8fbe07523d9c7e303a91eb63ed81d480b31ecc02c400f8f5a003a3d5c7ab001d1e9e3d3800ea887113c201432986da0ca2195c36d06550cb61b6832c8a47162c291451f8b16147a262c58d09894ce623e933887cf0e0c1f343eb87060faa1f2c38307c9125e1c284968b3b16242ce5133897644caa16c2072859461e1b991868213164c08453fb8ef64fea9c1c387270550061c39400a7bf16549ef5407843e501a86ac37321a94ffe1c693fea7af18bc9eb53ab87164eaaa20c5e3272d4e061109380a74b0db49d25385808e4e121d0c38707414dde1c39376a87f17ac1d14b858ae62e129b0c5ed26c111962cb8464a65f0e2c99745358b2614d21cec387073910161c5840487ff0e2c1ff43fd87160ff2350c2210d41117e2cb845e88bb165c22e44638b2e118a177c37505dd0bce1ba82f285eb0dd417a44a1871a12821a0c37306810cee1b9833a86730dcc19c4243843a090a155c22105550abe11082ae89530e3425444a3871a128a1dac3890769136e2ca84da89b3165426c44d78b2a135a176c37505d90bc61ba82f08567088415942ad84420ab2158c2210561098e10f8262876f0e241db43b387120eca1d7c389075d0ec61c483b088030e2c20044038716100a253c38d094d)) (q (ReplayFast.packedGroup 6 0xa0c0db8f6f1efd03de7518f572b72574c203804106e60dd411687e50fda210c3e580f701f2060cae382b32b6e19e434284951c4e13bc0988f650de63bfaae9c0411d463d5c3d7c7af07313d5e25d84b51e961ba47ab4e6d9d4639b425a95cf1ead39b6127804106e60dd4adc8e6d045a1fb43e5883701f20e640c184072b8e0accae8c5c70b7e1892736c37306ea0b1415686851dfd398e7398e63049e397a731c27b1cf6398c1608ea31cda1a14020822d04fe39dc1348e5b0c56107c2f487e910ee1fb441b83990c9a12b439095d11cdd56e606295b8aba31ba434b55cf86e60dd475455cd80a204c403655cb851e566aae4c37306ea5392040c37301013dbe2148f6eab2b0f3caca55c7802a0084057559587ba380a31bc3730c6e0202ac7c51d07d54e7e9cf86489e6b1924aca887a9beb3cd41e18f351bea561c1ee8e069e6b563c70d958f1bea561c1e28f349c8338ccac98e40ab8b00441d155c3aafa1fec3e18eb0ab1700f4ac58deeab831a0c9f9536d8e4a4db2adfc31d1d7556f62e68262ab771ba431255b9819256de1b983751d460acc3428f569d23031c0648e831d463a42adac07500ee3aecac98f14ab6756cc2ef85dd1d1556ce79285e51d2d56c62e2865eab5f1ea430f55a78bde569aad6d375028156ae2f787470d2d56a629284a0ab4f197cad2c5cd0d31568e03a9588ab43004400e8104ab3f0ab415585c72b3b0074121559b86e60dd47978ea91da502060408262ab3301d404c55978b8a090aacac7ef0451564e1b995918c8202341315351881a192298ed3511ade4c745d0558f849237d2ac6c62f07d1562e01980311cad4d46260935109d213c45d24893912608a2115c0c7057e08aa423c8470fd9562600787ecab0f0dd4ac2c61300c6090aac1c03d058a04c4115536d8bc608b49cf936cab03006c057483990720e62abcc7e50fda1fa49b987c310ee0fa404c84790c9155dea5a8196aaeb01dcaa8c7ed286b1f0c04e53658a4a4eaa75ac07b0c5e0faa759c34706aa3422757c5f327053ab620f864c9d571a0c34b4ea58bd60e72751c37306ea038c34782b29d4318d432f4e7f8bd64dda72cc04b287d38c622093709beb38c47568e7f1bea00bcac04e319c623964abb8ea51d423ab473f81eb06e607740f2824b1bea055c751813116ca2d8c1a39435168d3a861b98375057a3ad47508ea98d0a0ab2645c347191538c67188eb49d3f529404e4e3186ea0dcca728ea11d5a39fcaa895791d66560c75481832aea3abc74f826d1c62027403780771d553abe75281831d661df41b98777063a3ac471881b3015a3abc3aa87251a013ac603a809c9d533ab473f80490bea07ac0ee810326ca0c5c6fa815f0dd23ac41d183d71d514d967568e7f0092041c01095791d66560c2fa837506e65394750869b0d3a17341318e9f1d6618ac3908ead1cfe09dc718824d04ea3ac475285db26ca55f2ac1cead1cfe101ca1e8ea9085a5602abccead04f239faaa8cead1cfe5544abb87bb26de3ab473f95792b0309dc71855799d4a0dd41b994e51d4255f4abc8e9eaaff1c8434f557d863a55ee31593e6aaf33ab41328e7eaaef3ab413a8e7eaaeb0dcc0c181b503623abc7189575013a01bc03a80771d3e3aae755864104c555d6203842b287a3aa2ab9c04b292555c61ba81532a9f1bb418c4ead9d5a093caa7556f83664ccaab6c7470d3555ae34187470d3d55a65ed8bd906922faa115c0f726f608aaaa7d54f1be955762f8843d0739553e1ee8eb09d5b088c756955d1d52553c1285567807a03dcab2d37b0459553e2f581eb03ba553aab1c6e92ac317a434e955f8b8e1892aaec3d11be9556e26391a4aab3131caabc6070769554e0f581dd02bd3ab67518eb51d5a554aaaac0d902093ab61ba8b610dd23ab41ed8df4aaa7088c128555184f23acaaa7c3a30096055aaa6c68327fd552e1a9885caa930db4382886aa9d7076c0f194eaaa8f20cc450449d8b8e0ecc24e84daaa8b12441f1854925f1527e346949eaa87323455d848319295506382872caa7f00f4112553d8d5213b4366553b83c214f2a9cc11f02b154de043807d089154d60bf871d0a7153863c794e0aa671e8c37c55318f465492a97c20d29771e84a5d47c78f8e0dfaa96c1652a571c1419555298aea1e8432e83610ea9549e36182f4aa4b082c2d45523903a21c2a90c5530a9a36c2a8fc48708de308aa8ed51d178e13b45dc551d89de14146e0551b89fe13cc5da5519831e064482a55158a025452a8bc12909b5545627f84e71779544e35486d0a607326444192bd085a4c0a98ec50326a1037607080dd03e14b3e98e92ce99b3043c0888cd89a231c143818d10aa231c0c2a593e0aa1f07fc1a98791060a0deaa86c37302e607c2a85c56d0b5536660b9833e96332c64239848b1b312c6659f8471163152be03594aeaa13155c27b9408a89f02eca2754db822e536aa82d4e5267953260258104a957207441653ef86c652aa68ac20727dd1dd6a338d15015a1dd45654d159a2a2cec59f8481161934660b990d48eeb519ca8587751a2b3454241848d1b0134566e984851af91dd6a85836528ce19742bd95090eae4d4c2fa824d0496099434e93d90e1a1a0c342867f0eaa0bc43c48775170a34646a48dd31a2a33b41a282f9249534662c49505040a12346a68c691a32) (q (ReplayFast.packedGroup 6 0xe9c02c87da892f03240c6851d1d62125c42187ba9d6f0b147fd843d2092178c7a38fc905ca0aac18d8eb69e8f178c03b82132716216e317936f0f4e1f8c11c885a9dcb01347e28723019201c4203802d086610c482490430bc60d648058bd91d5b1f0c9c74bd9831a3ac4423c2671fa920669be94408e47012c7d7407180e20e72353c35f05611a9638885348a4314746b1439b8bbe08a21acc2c703162f62187c63508010256320840280e3011c026804b005a005400980110b7617642de85bf0be617c41cd85eb108e033c25984af00e202548248fc51f2e3b34a2087e910ee0c3c2db842727110c3ea2087e910ee1f9442180c91d9e40bc201851b093213041da830d8786409a04ac0cf096612bc1ee807080cf019c04a412f884e030404f4071819216fc2de85d90b760e1499591bd217e411c756807080e701dc20d809880e351043f588270fda1f2c3f28213019200b41c2830d23c2014403987a700ea01c49078f7b1eee00b400982630636099c955818b06b203cc1ad81ff025e04c439181d510620dfa186c01128821fac40c87ed0f961f944218213019200b41c28243059e091c93c8131061a03cc18781f90f2e062c0c2837d105e20c444488290d9a1d8435486a50d4e12643f186290a41033e772914a80e70e1406780730f4d3c3e0aa814d03e13bf62be81750b093bde2be85851de705d429e4ee98a321ae42884ecf8c5219d49a84847908e3b3c772c3dd1f5d3b1e03b86291d8d3b7e03b841b01393b661e591949daf17f4a7c4ecf819216fc2ec85bb005a00540088ecf20ce3e5c76b90750cfa0afc11687e51086125426083b50796427a76bc0c920ce560c84082af059e0b9483685fd00a208ec71982289d9f3b3c1ee90489d9f16fc2ec802d002a0f747e28ecd084e327a766c2bf058e3f9c80582b106360cbc75b8fd49d8f106c1f44ec185ca0aba423c5bf0b7a17642dd83852296032499591bd217e411c7569441108e3b02756c213005a005415f82c7058a3ab492092ab24f20b9415891e1065e014490795a304513b06064801300223b0426084930a36100c983841b193d3b061da83c525ed3ade315822927824f9a756c2bf055e490272dd2f70792411a729c6c52a2d391e03b862908364d9c1f44e4186c6540271bc03900663e2a1ccc0d105760a7c1cc822c9c6b08b411d8e33a6c61f9a715c6830a4a4ffa625c5e5008208b241bc79704e30dec07bce850da1020604080f704e10e6640187e484e309ec71d40f781023a0c07b8df50082179413d8e351c560afc06382711d5a38da138c271097a12ec7238e431d72394a138c0f71c6a312c7198e41057e1794020822d0fda20dc13883990826393a625c0c7057e3adc6fa837306ea31d46418e5b18953ade06382bf0bca010425e84bb1c8e390c7298eb71c6e3ae637693d29d6f37d4756c2d1045a1f943f88803053a16d411d80511bd539760fc94b69cb709542f280410702085411a949497b3559407c47e186e606dc0c4c74b06cd020604081891e0518de3a386278bde1a7a0c4c3d11bfd020674180f703ba07940408e3b1c6a38ac0dc80410bca0aec11687e50fda1fbc3e580c7070237d414182d105b238dc31b8189063a189c719418986e631fc64184bb01da06245b146279bea08541b98299068e312411b82350fc21e9c313806f04c518de063837517c203cc25d812d1ca6553c72140819d0603dc04080f71da60aec6fa837306ea09a475d831d18de0b44776827f049e3cac77b8f2481030dcc04086371cba0aec641831d1cb518de1b981dd03ca0b1c6418c8f068e0d245f08cb5037a02b42bc8c9f1582120c658408197b2397477484b51db21a0c25d8edb097a3b7c16385e5008208b43f487e710ee1ea404086370e421d1c7728e6b8c563ab231bcdf50d361a7c36486e90bde3b8477285fd0cea187a040cee91db21a0c75b86372b2602047728ed70c4e16f4209869f0e4219325eccdf506e607740f2837505762f6472d84b5097a12ec73582d118de31c41418349037a31f4056857918e62adc2418c769cd718dc2f280411d723b3411687e910ee39aa31bc6371d9e3b0476385ef2ad53b367bf8efd1ea63d8476686830dda3d5c0404e6b8c52104c7354eb99d72564c0408f471e763bcc2de85cd1d7f1bb434e4eb99d9e3b0475c8ec71d863afc3418f0f0dda3d5e2de869c9cd7193439082691d9e3ae47618e5f8dda1a6a72dc5e50082396cac98637010239ac73b86270b7a1734209822d0fd221dc326957f1cf52f6615d85e5008237d41b98375063a08b463787e50fda0b443e58bd91cbe093c13f8e731cee3bde33a8c8897b30c749b793d706e60dd46378df505b20b4406384bd17b23bcc77b827f08723bf420f8c8097b312ec1b98c7f03122d8c0768bd9015a0e446404189825a0c5c0798acb03123bfa742c833111d3a0e07b8e8b1d063a141278e9707ae37ca787c43926c93bfe3cb8ea38da2223c419837e9d371e5c1bf4e839c5e3a0c13d8e87056a37d4168837306ea31bc18e82691d01398e2de95a485070dcc1ba8c6f18e20d1c5eb40f781ee0a0c7314e6d869e33ca731c37306ea0ab43428e9a8507573c13b8e5281ef0a3c07b85e52b3503deaca95c92b9603dcae78e5281ef398c07b95cf1ef103de73695d301ee101c1b98375058e0aacae795c71e1e) (ReplayFast.packedGroup 6 0x58c60bf8340ac5f3ef41ee91aea6c317a49b083d11f8958b669884771a8d58ae1bd8e850da94d0e81c9343202558a603084cf0769589e69b8d430a96353aa8dc5012a3553666618c3b1b5a53646ea56258f161b42b11c6ab021e229a8b6d16b22da3ec28cad1952c463ed41dd8fb6ac470f241ea9182ac433f141df919aa32b3ef48c483bf232945b61df916cac3f00c47da561da66a03fa95ac3cb07ae4ad29d3d42d274e20d204fc6ed0a31026e35586d48003027c000809aac07036c1574759843a1d62449c03311250e6633e839881f3103407c48158b1a2052afbc63928850a9e2e982a6a92b01d4a4a412f805e04ba115c03d045552be0fe94aea9b31594a6c489789d2225aaf5c6032c05562e06f95ea9073179441c5523807a548a767c5db1d9d54862a39520a90305b4a4053bd8a9a4ef2448c5891121049609295f6874f04741d34e37808238daa96c34f2a5954a63899528aa17088cac554c18416542aa34c1f928d1522610594c0a8af15bca2b4cc7841a52225c2c571198d20d63ce88348b27164c5c2561b82e60d02b0cc5e5097a20e2b0bc0750c560962b0ac5250805019e1c1807700ce1e9ab09d335020d0fce1f980bb08bd538e36294e2ac23180c3028786ac1f1aac170560d82ea14e2b05c20b0b4d58261628fc4ac0f581c1ee83c32039581e97583c52069580603083b0a55f58041e883c5255d580680f83b920252ce60f081d90375127600e812309392c56b008b1508e6122c6cb4b15ac022c542388b38ac0b18e420256038c62179c2eb56018912121c2378b16abff182c1d955fd80ba07c2afcd5f92bf71224243847b161557e6afc8b3908fa2c22afcc48b08fe35eaafbc23d05e5458e8b190f10576434a8b1c2c7057a458aaf6c1050375408eaf695f720460f0c80b55f7abee57b61e895ecabef408c80655f5878a4662af9c3b9079e4bdaaf8d233057e44baaf7d241057e452aaf6c3dd078a4aca811c3cf0772408a449c89300d957ae0f381e52bd3527c15855e783fe0502487c21d0712184c9d8490d921a243c2eb55e583f2080c0ff8a66aaff13a4abf55e3947213ac52955e18b1216346e055ddabba577c64780eb171d577e07880ed16c957765a68bdb01de3012aedc345068e2f9a5f1c345068e2f8aaecc2910599575e320808d0af615cc20155d58cd2175aae9c56907de53542d581d703b614ecae4c77b08c156e6045852d080520e60208838ab6f1dcc3bd874eab4b1e7c37a55a399ae055aac7c1fb032d560e0fd8198aaff1e54a8954018bee5002abcc5f326ed55ae2a38b1caacf0324ab355658d0a1a626fbc3c31bed206640c8c28aa470b1411641ed9b1207b46d654318b7e00541d14e0b8bee01341d1439b80660e6a6fbc3dd0b2a165c70594311bed148606b80430209104625884110a410b9617282acaa2f011c1d15501860a52de0a0949da78a0deaa4ac1910139523e2af8da4a8bf17dc02483a2a83f008407f54038bde1d247b753f981ae03fa9e0c67d05a20a7231bc6850c6d4786103879d06fe4e9ca1648418be20e8a3e2c091088d025e42087c5012d3df601c82289ebf177c9cb4f298d0a3bee06b82b09ceb1b3470fc88910d9077e7be91e11e5217cc73a81df1df63d7c0998e1e9df73df40ef812d0b2216542898e1f0dda04c477d4e31808e17c471853518f5620f476347bf809204120efc1df26a107b623b8b2083bf3df43df81df1ebe55cca0186ed283d077e2f987bf03da077c26e936502b14e3e220943c9ceb4d9473a538b887a4e262f883a0a6fb005425153678be24d9602583a2a6a33ca48f0c3d11c3d40be046864108093f5639083669ea31a1415847bf8f7e40bc7a893510b22164c7ea849123c22efa9a8c5930b2e2eb42488baaa3c311d45e0502fa7f21a0c7be4fd58b22165c5d88bab08ea2eca7e4d48d0e513dfe00d84048f5f01043d74f7781ae0412353c68501ae1a9a7b7c6850d3d3d1e05c949c9b1b0bcc15647bf8b2a165c7a38d8c8f6f1efc3db4f5781321efc3d54f538e16548ca744d8d8b2216542cb8d8d1b7e11e45944f479e8e11d42468b129e8f16542cb8d8f08ee2caa772c79b06f13ade103879d0e0615141a9954b1c4b52343954bd981b2128a42dc63507f9211e3d085792a4920666178545184d1f6e38e817f067d1f261aa834f170d1f063c88703291d1c8e031945e874f0c44179435981ba4fca0c2c0770832563a08ac81d06550166026802d091e01c420387231f8a01649e7843d0862412481785e3045203e603b86292af101660268fc50e4603240388407005a005402c85b10cf219f47f38359201604548178433086241248218bd90f764dbc158831b065e03e208ac077005a1c8c0268fc500b216c433c85b700e2101c00a8185031a410c21e90491d9a04520c3c6070765061603b802d0e4603240268fc500b216c41ac900b0cfa3f9c33c85b700e2101c00a809d0f764dbc9b983eb0a3a410c158843d04ce0c6c82480f9aaf63f5202cc04d1f8a1c8c0648071080e00b4772902f00ee016480582c70316027407c87c90f81016602c8846822b55e4a2040599dca40bc7128e29009a3f1439180c900e2101c0168015070a125c821843d2092016415f8eb71fcd01662f1862f00ee084c0648385288220649e187e5030e061442187a70fc6216c24a8115016e)))) (q (q (ReplayFast.packedGroup 6 0x5a2c3964c43ae2a246a5ffcc4306920d545ff4c4398860d1c68e489986a62264b6757558bde5592ba9c80d2bb15d461b293acae9f204457f4115822a583a411c7850f0618ec1319711010a07c240bc36d0d560bf414888a1102e208ca70d60f260707341954c9989ea155ca70488399324c0c441842f08564b02ba6c34d19e122662b38898ae973a1436957438a0a5d0aba4caff06ae2aeaba3c8a51ca55d1602b823aae8701ac0a1573386a65ccaa24c565289152de27894b6951319743aa481195122a2c1a78ae2822b0454408574183b216a2607c34b069a303ab9fc353069a33ea3ecc3570fb1066e075819a95130d241aa8a88ae7b1e2c10183072a965cee7429512ae7307fc0fa8a8aae6f18c432f5169a1ee484415f9168acc71564b31573586be0cf2b99c34d19f15cc632c85d6ae5f2bec2408aeeae5b038c253572b8ad61d3ab94cffb077e496ab1fd63f2e522bf41848a70ae530c141838a80ac7f2b2c55d830b14d52b7e56f963f15f92b7e56f830706022ada56fcadf15954bb6355830125d95c9e24684831a495c96b92835306aa2a1ab92ca9d06a22b32b91c1d70b5501961d58064ae271634b895721841616b2b8fc3bf25dd2b5e0fc971e81371b5404d86a915ad5c7e1a892ecadc71414b71571d802e008c057571b8e4a0d6aac0c0112b015c660ec82f2ae2f5b4c18088feae2b27d417f89b0accb1e143c180db2cc95c4e3549549110a54f2b88c0892e015c363cb837aae17302467b834f1a950b7e08782deac87590cb86970b17895c3e3239328ae1b140c2788dbeae1713a45dd57098d0a0abab15cbfd192e33e41a58c0aa5db1e5cb15426f8ef609bc19e9700a03f4bb41ee83c3203d4bb681c83c525d95c1e0c68000aca7594c8d756bd8b1a5af2b82d70507a60f7c7fe5705a50e0f54803570386ae3542b1cd29f25060f5c8014bbd977a13bc28284fb1b452ef6b1c8bb509c22ef2b80c63b04c55bfe2f496acadfb17acb56563bac76325ab7dc60b075d5bce2dd96f2adf30af490d551d969a0d5c5cd5515aa2a5472b7bc125054d30061a2835106a63002a5bc111296d066e1a896cf296a066ab7ac5e72d595bce2de866c9a27059c0b28d12ade307e41a896cf296a064a627c35106a6310a5e7cbcf06aa313a5fecbfd17d20d1c6444bfd86a20d145fe4bd586a20d4c5ea56ef86a20d4c62056e78f0a1dec3c187732dcd4bc631c840080ff4bc41df92d680fb01fc03e81f0addb004400980beadd7037c19882aaadd301741d954db8522536ab73d3f704855ad64fb89dd13ca24ac4dc878b0b1e1aa4b5a56e596ae03c45b756e38a0213ec6d756e187ae3e3ab6bc3032dad5b7e10f822113ce58c44db56dd861613f4b6247d98e06154c0b387d8adb70e34a9a8a4cadaf1e2cb6b4bf181d603bc5f856d988e211f464e56d783ea13f407696c2adab126c2b7853890c7156443156d392060c0c4cf54fd86a253f2b68d64b078a466ab67c1f906a20deab31c3072cc55b360fc835510ba5b2e7429624ad93171c2e6866cad8f163ca40870b2d5d591e0fa964706f55b1607681ff06aa159442e9647905e20c43e787d72c8d1f660cb87d927d15b0e08786ab2b595b061828acaad7f076426b56b98ef61dfc15296b905e903de18580f72a1d5a362b2968cad7b1aa4aa456bb82ca0d2c9e556b983c20d02b5bc21d04420bba431c1f50b3a218c43087cf0faa591eb238140ad6b5524382834f2d67225439556b18b1a4ef438196af90ae21c2b56c6030c49575633595d4a24f44dc2569126ad570c14a5bc1ff01d60d44a5b56a980860402b53c4d709a6049c1d956a5871a0e2426956a384420e3434785d6ad4346641df918c8daf1a0c34e46d38dae1d743694691854a1a42b4fc175094d5a760ba81baad370d24382872aad3302fc0f8569783f62a2ab4ac42f212559ce26c967309a55a4e9f9853cad2303bc0768bcead1f1c0c0b3968d8e565a2e3ec8196acef222443e9676ad131584398568790260b82af9d5f325be0f0c95b54618ae65182ad6d5ad0da13d4e2c58f52ad0b008400e80bead0704a417a5681abde466c1e5964aacff045c262567d8a7657c2b3dd67d2cf62fa2b3ec0eb01da32cab3dc0ef18553d4e1b78f52abdf57bc8de564bac963f12b3cd14b079e44a2b3bc7290ec21b42b3ac78f0aae1672b39c123094d57b601081712bd959c60f082f4acdf043cb07566d8a7614d40bc93f2acd74f14af355f1a7fe4f7a8cdd5f123354f962b5853aa6874f949a1566987ae0f2c8c1566789d63682a4ec1ff01d60d44a4e8142accb037c0f84899913220b2b31c351274d568e2e185c12b4559860bf8177094d597e25384d6a6eb05149ba86d0acbb04a4179565b8a0e1bf2b2ccac908e632b297ad04525ba0efc97a565786c61d52b2ac1d90b59594e89e82bf247559460fc835510b9593e42b882c9d5b00e47569598800300e47568000ac9b059ca6794f2827b03ac09e564b9f5e0afc7f34147828e3eaab24c03d0451051e15f8fe48287051c0e38142ac8f07340cb564581de43d2b21cdd3179613ac6e25641959211dc661563f959e0bf455d563dac7a2b2c63c830316e158f6b1e830905fa2e0ab1eccef05f62f2ab1dcb9706123532b1cc4ed09f22ebab1bc43f073d58d62b7874eac6758cc1ed83cd1f6958ce7de83d12311) (ReplayFast.packedGroup 6 0xa1204dc5090a1a13740568577041616ac3c487710ede53b434d8671110e0d0c9ee827d08960f84beb8b33111e2bfc5a08acd01360c1c30e8311074e092493c488f911e2bac2458d4e95d7080c1be488f906220a45758cf9111e122c6da4cf98916346a599c1752c1a06ec8d280fd165716fc1d14aeb8916371a447caeb0e16223a575c48b1ba1223e0b684910a45221e28697d70382054c286869b110e332468d888f1a9d221e0e081530a1a1a6c443848b15fe2bb4447c307068a4932443c48b159919c62bb820b29da16ac3c485090a1a13745758671091615dc10594ed0b561e244438cb3192e3224101834906fa20b4239887d195a5a6cae9854b1665221e2bb820b29da16ac3c4973308e6221c69897cd1a8233e4ae987051666589cbef872a910f5ccc183973d06f2363c6d08d0f105a574c43e8b330a965a6a338c67115925ccc57d83072f962caa338c61d0ce22aec55c8a9f15860dac38286650b1a1aa470f953c8ce319c41a6835315c519c630e867115ea0c1cba583788ce31874a9e888f106619c4bec8ae28ce31874a9e888710fa1c14b8986710e512bae2bb820b29da1434565973f0b561e242848b192ba65344bed97dd167e2cb45758b350a965444befd45911155f762458d4d1b9e080c2a58e2506f95f6e6d9848b16455f661838378afaf2d0c2458dd69667350c6dc8b332e7a32fa04dc79315be0de441788890c3a026abeac11d02ad4dee01e822d26f603ca96bc24f02ad4b2696b84b3259151ae101946b01855f4eac5845cafa31a0c25057cf8c0e1892be6c48b1a6d1b5630e86d496572cfc5958ac9060e544abe5ce8506f15eaebd592deaf9315dcb0557c789c228aabe2c54b28215efe1d7958b876a017423054df86ca4c0e32e87569c6b0c1417f8e349bef012c1cf43fd86a61e44712950e838f18f41fe4115838e071408a4ae9905e20ac409881b26060b8256cc71115ee1c4456287112f8a2a541b294df166a2ccc3cd871315d21c343bd876f0e021de41a2830706f220c441588651bee5f1c05680a701422c1c56c958b1df606f4105848116612b665568b330cca0db4bdf8ad905223b4440b57bf955a2ccc33288e511ce5efc9ab97c29bef37dc2bc820716615f1e3888b330f36537c59a83070e262ba41a28379105e203441597c5152a0d94556866506da1c34380877926a607040738efb2bb22b64be197be9bef37dc2bc8b30af8b1c44a6f8b3516661e6c3898ae90e021de41a3944502ca20ac40d832b051e2b14183829115b25f0453d94b7164e04a49c697c3848e0bd2be0c31128f15efe775938d10d61aa459354df8e22239447397c12f861c445568b330cca1e6c388871315d21dbc38087792f7e1bdc37a8313158a2b64a6f8b270a0e121c59857bf8f361c443898ae90e6e2c74562834506f220bc40697bf24955f0e38888e511ce1dbc3bc82f72f821bdc34a93b1158a0be41828ad914f608fc1d357c18c4618849d857bf862e0c4c53d8ad901de57626fbc53f11222c720efcdf703bd5ef6106850d2f771e8c2d655678bca12d4ab3558984260144ac48224a5df4c8c1e592eeaecb180cadd570b8be210f432f52c187124b0268ecd1d2e154986bb2925707724982ae6c0312b99225e2a088968c1b18ec30657a18bca5e82bb7c6452edd5ce60fe9738a7cb1c449f2566f860659ba24ec6bd093959762f18f7ca8c31c44a304ecd8d8a597268cc3631a31125e01c8ecc80cf00bc03344198832125a960c60b0bad4966960841f084e10348475077a4b2107c2139076a4b34964210907eabc75eecaf18918af775eec48884f114615eee28184e912195ee651b8a470922289abdbc63907f94b06bdb840f08424b02bdbd099081242a2bdac089066a037c0c057b38c0619b2b23d413097612b489c5339ac8e36b26cbc3cf251d11ee99c847b08ce365abd8c1452f5f4f141bb57ad8aa215746d257aba62e12d48a55799af32436abd4c4f909da368233bc6772e2d591eb238bb32ccf137c5dd564789ee599a306c60d0cd958e60769646a147109c20690a291035c14b1c4677910219dabd3cf8d077a3e4aac6c07b2b195e9625784b926291e0e258903686b31e143c18358af47177c995502d8812107c81657a18bc217748dd579f8bbe178c2f292dcaf3b496c25a926aaf373ebc80d84b5206d5e6625a91aaaf2f131c811579589da13e450e579380a2224abc8c5190a1e047c26d578daf1a11ecbc7c48714095e36500978b88fa293a976c34725d95e2689283d11f555d66bac8fcf079e3f4abacc3dd2eb15e16bc290072f0f0f3c7fe578587ba0f4494357838bb617849685781a6420f7481d577f8bc6176c8d7577da1a604c48b7577b88aa4ebabbcccd702bd5dde2569036aeeb4b8499284ad26315cb6347972caee711542245771807a3e82bb7c5e102c15db6bb6847d08e23042bb6cc192ed7119c61157698a8e358abb3c50f27a95d961e783c3249d5d8e3cb974b06fd5d8606e84a2aebf1dfc30596a72df55d7610381ff1221310eb698c42adc7059c2a3958eaa37546cb718bb109f22f1ab8bc79b06fd5b4eb8b830b2da55d6e67582ff178942761df909caeb30f449005757adc6546c5ca46778f3619da87bc13321ed5c563cd867711025082b45c3dd1f1d347668e834906aa2fea68ecd17068e30f2396c70502ca)) (q (ReplayFast.packedGroup 6 0x3c9c77797df037101ee1378461006216fcbb283e70cf2162c2c488051b92290452285071b9e0f3c1ee861b0c3201ec2688f172d4e0f92268c5bf0cf20e74707840707cb18a441f83e480f700c42df976507ce0f7403d8e2287cf00c434186850b7e19e41f38407073a605203dc0310d061a1433c83cf07ba134478b8ed500f606142078e3c900b00c434186850cf211f41f38675079e0f7471184d11daa01ec0c244d18d0616fc1d1839d087a38440258e19096637c20c2c58b0b1a3c5c78d8e3d01a21264402818480f7162c2c682691c623c5c78d8ebd01a21264402807a87cf162c2c68f411dc63d3c0688499108a20f41f2807b030a39347ba426f8062163c2c5858d0b121344c10877f2ce619e434286833052135c9ef845503c207642d68dc9177e11f427d8f3d1e9a3b740688499108a20f403d83e7030a3b14037826f1c8959ce3bf8669006259cc70a85f30746005c96058218062161c2308463305e0ea470a953b871617cc1d1839d002e60827b8c38b0bde3dc2268c0310b0e54ec230846307160fbc1fb83a9306e0e742689839305e175cbc685a50a4a5afcad5582fafc21a0cc1e44d1aa7660dcc178031083e1342c17c463075211841fb83ef071600c42c38589307660c42eb982f307b19fc0f584d6b0770e2c34185250bae169450044d188c20fbc231839d0b0e378478f983b1e3613442988786b077161c6f097e109563c8c29587870d721a72c1ccf2d1ec612b425b8f550a4a3db2a9dd8372a755e2e20f86751e4d54ee018953b0d061dfcb5286690cd65e2c2eb5837806217cc2f498359eba3c7c1ec8f269ebb0f3c1e68f5cb06700c42f785f32d4e3d167a284091e5954ee3bf953b30515e2e3bf80173066101c9b8978b0b4a5c842d6856b2e3a0764b9b84d908aa4962bc5c5892f1560ce2c498312ba6534ac18ca0509162352c17d80f0f0e118435e83f70bad5a9e206841f1e2d126e24d86bd2d4d3856c178f1f07a23852c17c3db079a3812ae4c1e103d2572429e553b8ef61154a9d84d6b05b0fbcafc582b83c6115c29e582989aa134c0f4877f08c55afebdd86b92d7d609e5d1847f14f560960498e5c9aef122c6bb58238b165feac10c3f10bad607e22e845f0efe07a426d581d8e2214f2a69c8e90916293aa62c45d08be1deca6245378a6a14dc3bd94d2b03703e4a20547b82fe51eac0ccdad09162c7ac0bcba108fa2eea9f2c7a127c960567a084091e4d604e2c59808a7cb15acb9193e4b0232c742458da6b01f1c5438c85d6b01b4cdcc05c47d08fe2c82c03c6471ed93716bde847d1b89363e2c7858d1aab35542c6858f300d2c4e2c6858f1626122c6c758099b9e122c59a58038b1616242838b310b12600c2c5850709163722c01c58b0b1a36e42c5858d09162c9a6b6d8031ad9601e23e8d8e9e6f3cdc1dc8f26b00b11f46df580388fa36e2c00d6ad0c4a181c23157ff8b161624bfd57fd8efe115426d57fb9b92122c59857f987a23872a0fc013283d548e218839ca923101c211842726e2011c7244e7d879e39f27c0c7a30b493dee1aa94909ee318d42eb4f67884a39421f6c7a10ea501ee2c7858b00f618bc1f64f598f4216927a4c047015d3ce635c86f49e6300740804f0188ae5ba2765c7ef2cb93a763159450830b163c2c581849c9b39341398eca9cfb0f747024e5589164e4a714c01d27e5124e203839c87cb163c2c5862907c9061603b83e6806300c479883d11c5100c6bfc8e7d0b1e38a41ee83c507b600c47bd8f391ece17ac30383a30022011c1da8e55098e03047ac8185092612cc7528f71087a10c47c080731e910616bfc8e7d0bd60e8c0268e9d008e395442488450fde20f431286f32cba3c047528f812a4610f421985af1ee206147a444938b1616340648492aff338a41ee83d11ef6396479857f7a6de01e412d81690f4d5fd6575837d03fe01b233ec67d0539537e2bd94de907312c441c56598a165962bf9d59108c15fc634986952ba95fb61ba86bb0f0d02560468094afd7018cbf656a1841a169a99bcd6709162c0a8fed33704853f3e8fe920107963f3ab34d7eb2cd25a82bf7c1532d015fb630983b2afd73f047da83bd1f6d5fa636084d8a337466c56597e789f214145b4519bac960f248cd57e5a93e0ab228fc48f0a3d1a1e34586870f0d5f8e35e87870d16136a855c5f126e1104685590bd2136104485740e980da03a4a9f57e18d0219fc3c357df8dd64f4ab9dc2030f2e5cec1bf57dd8bea1a7abedc71306815f669d5871b0c820cfa9b4c0b926d15b8e1aa96e2afaf1e74103837f105e222435486d4af9708343d0938d0a124dfc2d4856b2e5921362f38624828303b42728141109a1312ba5c7d5105a0ddab9fc6b70d6a175aa57c20305fe530ca5757318ea25ca6329973090770c54a37407380e620ec76354f783fa53da9e2d3c52e2d5c7e3cf874eae2702443be8081036606c43aa56fb8d265692b2cc6b909b1589e1aa8e5c893f127c29e54d1808e50fa931c3af2df6390630787869c3f58443124dd1889621042234d41a5aa5c7c81e4d1bae52498a687c7a30a1a16a267cc4b1262d2cceb2c848b08e22afa04dc20b0aee026c2d3488f869a0d4c679488789f219c691e91b305764a8204dc50d015a15dc105809b0f4239041b2865d29be1d540df870f0e1a05c4131869d0462) (q (ReplayFast.packedGroup 6 0x57840188683094a1a7ca1785ef0bd236fc424871d2e690a060ba87112fe21a54a3085930ae60fdca5681c3037a06ec3c3874905024cbcb8944d180f60514af0858b0b1216346db803109a230cc65c80ef1012370c2c994ad1bb22012404c58d028a162403d8cb91012295e1a98d3e90131c842c681450b1201ec01895e1197203bc2688c330b1636dc520869f0d021a0c4048b852c1a5cdc6b78dbf0c8e39e40da8f0c948300c42c685890be617bc2f48dbf12223cb473c8f0d295a06d47aa84b11ed924462c585890b1a36dcbc586751ade3c2c2b893dc909316342c48d0d1972339c15682911dc619d477348098b0e1a0434197e12c1a37640da8dde89a316342c484d11a7d20162c68589146228cc2c58db70b0e1c44bf897ed0f0e339c36e82fb1cc113460768183025a16342c48a311466162c6db87650b0e07440e5875f09a2370c38897f11972040c1828dd91cc21b743c3419b860a066a268cb5506ae0d54648414580f600c42c681452ba620fc70a84d1100a14546e28d72900b01ec2c697bd302d134603d80312ba620fc70a812d0a2a0f9e37484d087cb0d545aa414580f6162c2c68b2700f6162c2c6848b1b7101ee2c5807b03b605141f297ff0b5a141cc0443e58b1616240a297fb0d9201ec0ed80310b560f941f385f3107e10c42ba8eab303d0f9e1f283e71c0a0ee470443e787a20f1478943e580f6076c2d685ab0d9207bc018858708b61334bf087870e6a1a5c2f985e909a1051603d81db028a16b428385ab0ad60f92137ca8d091630620bec37f1d0a1b3a0a2d5f900f607bc2c38031028a5f840f481e30b120fbcae9945708ba0e241d4817d07ca142c35c878709ae1c642938845088a17bca6985d682fb051403d81e328ae574c0f7858700625f840be951b0d2e14642f985e91eba3c7a0bec14507de11741d4838900f6078ca2b81ef0b0e00c4bf0876503a2072c3af85890d724e8c3c38719108a38541d48389108a574c1f784c70dd214dc2b889110bae17bc2248d1d04f65e120a2c07b03d200c43bf866b0cd2116c26c84db071a1a0c0be86e9028905f63bf807b03d2116c26d80310d060e34334866b2dfe0516422861880f72904424807b107a09bc01885870b12202426384cd028a11841f78a01107e05f437483e71bc23c9cbf08f711e5a19d46bd43e78b0e0f3c7a78de709621e1c2958f6a82fb1624018883f09ba35f434d8589274633fc2c381cb0e22164c3c38c1706ea37846918cdb079e4bb20a2c26f00f6212440484c700620514afc84550a6e15bc34d414580f61dec13788491482202426384550a7a05e40be947b0a6e3bcc33483ab071220f4018876503a2072c3af85890a161ba45df856f122200ac0a2884500960f9c40283dd178a59ec6f8491194ae244449e8b77139505161c4802b00621ba428586ed0b12051405584490bde4b043428805271a5d6c6a34bbf94025fc42c248098062117c23183ef107e20243748618948309bc0188bbf0dd2290422f8ce908c52efe203884900f620f41378031107e146408f8bbf1482117c23197fd0d0614947b88ba294832efc0188407107e01ec520871104de0e2426384cd0756334422a96a70a7a14dc0be81790e8e2f040154cd18e2200c42c3846119a21e1c3a381e50a712efe20388492f192e8e5d18dda9483101c03d826f006220fc5df83f714821b6c3748ce919a237762f7865e99a3161c5d18cd10f0e14ac6edcf23083e3db2674c031080e20fc22a86189483101c018883f177e21241378519101201ec2038bbf07f20e2c424826f0062161c23184c7099a0eac52085ef0d2e175434097e103ca378c6f08539096a1614a458dd894832e8c5208cd19bc2107c6f44bc19eaa3cb425a84211cf2010c7284bbf88c25a9cc1997371e892d562b28b5496ef15941a78b55a9965122424c03100f6574c137883f0a0e21245aa856b0b56075c08484c716ed2e8e20e84231e592dde404846296ab09bc522c50707c9290601885872fc21a5c3c385e90a563dac1e78f229093141c9f283e4907f17cc1ce43e58d3600c203dc83d04de00c403d83e508c2117c33483892ffe20fc422c5f30746005c2eb483f8062141cb7f84d19cfa13421f2c03100f620f4a9d83e4907b19ac1d4846287cb09bcc01880908c60ea41f2480980621154b7f86199e6e0f3c1e18f1289a35fe479343e59cfa09bcc01803109a20f9479344d184de600c01883d11c3a0f962f48624828b3be41e78eee80f709bc018858b0b0e1624342807b028a1bb428585070dd232f49c68bbf19d20bec6ee8ef92fc20f0c22a8ef0828b604c3af81d30396162c3b480310d061a1426e8587028a134428c86192fc21154bfe96ff1ca607642d583e52b5a2f0423e861d174610c479b43e587ca0c2c30dc30319a1186634186850cf2162c2c683751bea378c6ed8dd901a21264ab888491bba20245bb93c089a31a0c342858b0b0e1624284811f2ffa5f841ba8df51bb6376467482d102a637720a2c0310d0616fc2c38145023e5ff4bf08de3096a12cc6f095231bc905162c580310d0a16fc2e684dd0a320514c13858b28ca2d540788b6c87cb0bdc9c68b7f06022e4a0a2c0e70b1603b40a282f706160c0c9c68cd0828b00c43b4858b0396074c3af86d1111a1f440a294f707ba0f4454a820b28ca16ac1ce93ab2696) (ReplayFast.packedGroup 6 0x1a6a140c30b07ed05160be84dd00f6163c0a28b1082fb09c40188e1502fa0f942b4828087cb2ddc2f985a70b4a075c3d18eab164d0a0670a883f006105f60188e150be609c403d87650b1e162c0e881cb0ebe16346c5817d1d5e0f946ab943d16fe1e843a385ad050208345d64b7f9c2a00c42f9817d0ebe072c0e8858b0b1e1d9403d82710b1a362c1f2943d1aae3abc6968d950b062dfc42497bb175a569c14043e59b0a34b42ba85771b2a307c5bf83e50b5a5eec5d687710d2e2e4e34193de96ff08345d6820b183e0f946c2417d8b1e01ec2c582711a5a1d940e5875f2d42582c2d28bad183e1e8c3d08d931b2205f46ca4b5596aa30425bbc7a10ad616925aacd1f1abe2e741f28d52964f14e43b785a494af15ac08449118dd25f3a1fbc0ed09fa56b2140c28107ed212608f87d184120562140c281084e37b40998e4485033d8c0998e2284e301ec58a41859e123c1425e8e6480f70614c1b88492bf201ec14082710062535439f869e8e5b30ec2458a968b0f2f142458a7c830b2124140827100f61dcc3b780310ed216342c484dd0dca161ca6a83ef170a1cfc22e8461030a1a5c0ed80bb098e556c61985131b82370c9f980152b460bdcb668d3e8b0f2124afc417d86160d540be8fc92e190a0603d97ff0f420a042c3461b87b21b3a0bec76903961d7c33a817c8b0f09c403d97ff0b0e0bdc30d87710b161e8c6a2872d2d822f0a396c509023e0834af8815a8c37162c2c685891b6e1e8c6dd45878c3601ec3bb87730ede00c42c585870b12372c37293790dce3be41ec8ef48c3701ec3d1981284e301ec2c5891114ae1e8cc048a57164e00c403d868512221e8c3d084dd04e214242c5872d05ee4e3430d830b06022dfa30dc61b17251cb603d8a570f421e8c0188b270d0a244426e82710a121da42c581d30ebe1b4444687d116aa2e4ca7b8af684e31dc43b4858b03961d7c2c68dbd1a7a36ec5df82710b1a162c69e82f717821cb2593c07b14ae1e843d1891100621a143b887650b16072c3af858d164e36f469e8dbb16ee5a8429f8bbf176e0bdc5e0c30128f233925dfc58b0b1a0d0c1aa834918624cfc6854bb78e565234b864b778b1a162c6dd8d3d176e1cb42c6858b16aa13f46ce4b558ed2072c3af8ea2964f01ec52b87a300621a0c2df85c70ee61dc426b862503b207a42d38461306a10c441f4a578b12608c488c84900f61dbc3b980310d0660b40c2484980f600c4404c7a30f421a6a0c2c45d3056118203dc58900f60614c0c47c581d632c2221c2690fb506160c2807b08fe122c22195d31acd110e03d858b3021061603d858b163a574c03d8b0300f611f459041458ed2072c0e9875f08fe2e7c6908d6900d60c2c9ba407b8886061403d858b0b1a05142b585751ad9051603d8145030a1b242d285ab041a1452396c58b0b1a34f41858bb68d9b226c29bc8892c4914ce18096cc88870514140c0310d921a6a0c2c1450d9201ec018858b0b1a16246db8281030a110c61984d10d2e17cc2f78ba31ade0fbc22244d18d021a0cb0644438b1a16246e185650b1a16246e1858b1b6e1d940e881cb1b7e110c6b795a7300d110e6e183ef289a14dc6868683069e1a5c29985f30f89061603d858d0b120a046e1858b1b6e051436480310ed21d940e5875f0a7e134432295ab0e4e19e4341889b112a222440d88091866161420383ef087a110ca3d8d0d069e1cb4a968dbf030a12ec30e86cc90131a042c585890b1a36dc5c295a689a301ec2c685890502370c2c58db700621d940e881cb09a217cc6df8809109235ba404c53f07de15c42248c33012214cc1a1834f1a1a05fca3d84a514ad14cea6793e089a314fc0a286c900620a0403d858d0b12370c2c58db70eca1a5c34184d11ade0fbc2b8947b186634341a78dbf10124f82268c5890b1a01ecc0242818b1616242c6807b1b6e00c426882810ade24421fbc0311cf2109c20f8e2d1d5e39a2140c58b0b1216346db8711146228cc2c3828107de0fdc6b78b271866158c78485332a6a2d52299cf090b1616242c68db70e221294299833d16ab34341a38d3e964f1c443aa85ef02ea164c34194ad0bae57540de81db03ba390423144d18b1616242c68db70e2200c43a5874905020fbc6b78ba30be64cbca488f671ed90a06b3686830a6d051603d80310eca162c2c381d103961d7c2c68589028a36dc5198a312bc20a046198cb901e213441a1968d1b861c44bf886930d2a1d2c5aa966d295a0fdc6ec8b2696ab1c44bf886930d2a1d2c084966d03ca0fdc593c1c30f0d29061b3947b2a6a0fbc2c244d1828a163403d8589050230cc65c80f109a22ee4af0803114823994593942f01ae4ccc5948e01018238e2593c58b0b1216346db8ce70fea3b441488d0d151b05fc52bc71d067929061a88d3e9013227c41994691a7d201644f883306f90a060a2807b0b1a16242c380310b1636dc5198a312bc213445dc82090502370c0ba8cb9100a2904546869f14ae2022546c58d0b121a14340942f067a339c686834d05223b42520c07b028a16242c684d11772161c018858b1b6e28cc51895e104120a04402834310121a7c34085890b1a051403d858b1b6e2e14488cd6f1b7e16342c48849890a2ca2404c0310b1a16242f985ef0bd229046df89111eaa12d479648058b1616242c68db702ea))))) (q (q (q (ReplayFast.packedGroup 6 0x6c43f083671eb61c8411484291d3907ae28d8ec30c5617841c08df51c8610b401d807503d63a4c14981831d621eec3e1936f0fda55ecb0b823904590a4e28d8ec31c8607ac7498c111e0e01d401d842d0c5617841c08df506e630649b7957b2c2e08e47ea94528473085414a82930fc608e43d34c1986e621d47ea8618982355f415d936f0fca51020f5ce43007610b428d8ec303d60774608818304ea3c1c0c58e6f0206092c0af4c11ab862f0e13a8f068a37146c01d80411c8609b4749451b84ce3c1c1b995911e76104c7b285e1178609a472183eb04ca3a4a1f5c0770c520aeca2094530fca1fb49b987c307d6027428d834f2a9a0e647a54bc384ce3c1c1b995911e760e3c73780c71786024413680809787104c1c08df5042a390c03b818b013a1eec3d380511c252f0614892108b2b1654a504bbf8b7e197a5d6d335020a041c0a594389753346419e87170d3d2e8e314840d0c99212e0ee81eb02b112fe2ce84bf109621825cec79102ce154c72e4b7f8ec20caa5aac5bb0b8e1a7a07ac34d01e92c9e35d86fc8a4f149c250431f8bc60c7a589d79d220d2ba642790c1083e426a483d72d1ca5241648389050055291652296c117512916183830b16cd26560a1897b83fe530a4bbc407070e0a6c92c4973884a108c84c467d81a219f2462d6f32e6d213e210842725c1205e31a8402901f2e3466682fb19191ee631086230bad1d9662189db1412282c4d0890703fe1e2cb61467b843e086c1424673883e1d922eed22f057e44a22dac5dd23790da625690ae8643494c93384b521fd0c7e01c981a859b428c85a840f25fd0a762e885c30cbd0a6e2e785c10cbd0a0e2e285bd0c4908ae18383530599032e35d82f080ab1dec19e4053a96206e2004c8171d1637d410a8de106e60da41ba959b0012014c78182bb188e31bc63f897705a20b6416b82351dda093cad98e03157232241138033040602ccb8b866529fe1e6c3f2883110560754435862d2fed014e00488171d16099c13d827d1d7638ec795800daaf64dbc3f2965c8013566c40b8e8b06e6003471d803900120afc15d8e671e5e3c0c133827d1d763cac2f1965d0fda1fa43e1887700aa0d9c390874b00a6186202ac27d1e56099c75d88171d1600e40c181b51d62014e2178f20801b09a413d880e8013566c40b8e8b06e6002418e8ebb2b2209ac1348f151e5638ec314841b0bc65104ada94530fda0d3ca1a4009801a0dd41b48df51bc2205c745959b00123bb410a8f0304ce09ec13e8ebb1c763cac19295b528824f0c3f287ed05121ee402982d9046a1e9c4bd824f1e4a380c4ca86732a8e5fd2029c8171d1609ec71d95b51bea0dd44b9884e801b0dd41b48df51bc2205c745959b00123bb40298215001a0a5c14d8c4500aa3c0c133827b04fa3aec71d8f2b04ae178ca2087e50fc617f41278f2480ab566c0688f1906ea0a5c638877d06e61ddc1a1831d06920a0c75d8c7d2b2209aca30954d0ea100261688225188a31c43f287f110062adc63c8203016619943cd8055053a00240b480cb047607543d985ff1062228418f8aea80ab02cc10185b50e0e19ec11d876d10d6228402a832080a7566c40b8e8b1bea08546f0836906ea399c04080c72b6a3cbc1158eed05a254fc6228c7112e61f943d3880300aa014c55b8c79053a080c332879b0e0e19ec435876d11420c8641587ff0f662bac190828a8457566c73380c7102e02047458373118a291437586ed1e4a56cc78e822b26f612e40c1818b1e4206247814a45ab36399c063881701023a2c0f581dd06ea0c6496b95b326f6062c0c68f0327a63c82462c817010256d4acd8e67018e3a2c6fa8e032b1201ac462484fab12380a40bd5cb1da637d41258eed05a20dcc1ba8275102e3c0c15a8c6e902f09d4132880fab7e3c0a405c037031602723b4c5e3273e59723b2c421083a42ea3afc75f227e4b4c25a930c8ebf449c25d84af259519be0ff820314f91866315864c87ef52947584217842e01d43d343e781823ab2165c791060e217441796771059074e2f88ea0822b10d47a440f585fa0a4435587050f160f9c4058885112a576416596250d9e1cac39484b90bb6045440f952d065605a401e82290fda1f2c28280f4822b1c143c5829105fa0f9c44a87290e5614fc35588850d9e202caec962509721374574811510ba204cb37960f03a6205c33784ff1a6a5a845cb411585fa0a4408a43e7901e206ca7043e5aea6207a140c175041615b40de42718a96222a09fc06b027d072e2a694c682fb1ae4269407b90ae213a018c58f006201ec2c58d2d04e205f42c6858b00f6163c0188d8b0a0e364c2848bad09ba1da40e581d30ebe0f920a2c0ad089d00c6140803102890f96185937507ba5d8a0a2c271148a05f2018c27102fa0a04283814500621c44a5d81d72daa295c263869d297a17cc30c430f8916308a140c07b1625061630383ae828b0f9c1388031028a519c34d414587ca0f9c138807b00621da42c781cb03a61d7c1fb87a127ca16ac1068281020620fc5d18749061e020c0a281852eda158c738818b1c910a066088b9d1aa6347c1408d5c87ef0f941f3827102fa01ec01887650b1e07440e5875f107e0fdc28495a717462d521fbc07b1b1d0f9e0be827100f6163c2c685071aa90f960be8031107e0f9c01882710ad6) (ReplayFast.packedGroup 6 0x157c70a859d10be219443795491c051f764aa838907161984333845d13b91e3e4aa80b311a5130e26189ed03f61e3c1c5838d13c21f74a3d89b902ca0d3c3828e1312f91f764f084c313da157c0c1872100520e1c00c8389071a27a42c087dd13ca2f0c481810101da44ac1dc91228fbb157c0fd878f09be4ef4a5c859c8987399c4f88e0913ca27843ee89e90986234a3eec7a30ad2379a261c5530e06059c2c581f712aa02cc332878d1cce101c1b8838907160e349de84912d62216442b8e2b0fba1ffc1a784c3278e11e443f92e29ccf276c4f8848511a539862b586a49cbb144477484da9ca3043c1b7947529e939361c4838d0a121352724c9ab1ca628ca722ce531341390e7218a550f322972721c7930f2a294271ec7932a2538ee4928e53126d1a961c5838d0d4938e6241846d142538b671685650abe2882716c9350aae24fa715c855112a4f82711c11f09a9387635c96a49c330e241c686ab0d52267c72989e49c2b13cc4f04e1381e25a32708c56d1bc9383e1068d0e9c131ae428396a49c0b15c46f24e0393721c0ca3d89e89c0307840ec81bc9be34c4425a91429bdb0e3427984fb09f213844898a55178628ca6f4c20d0b55379eb9194dc9bcb05d4a6e4de38ac215245264de187964ac26efc8df090a289a6edc50309d6376c51586b91439376e26e84eb2d4a28726ecc8df144212345134dcb934a394c50e4dc593f612045134dc3a9564e926decf51114a037c0844dbb8e064ef43c588552d6536e634584a09b6f52146fb81ba9b3b0824a864c8b86aa08e2600c2391802322a6cac2092d39364e1a48c989b231c442534d8f802a004c0d281809b1716dc86d82bd22cd36163a187390f0d35b61af94369ad30d24aa04d5f8a8615742aa8c269abb3574830803b2309357601c8041211d18c631886330f0d355e03e96989aab17bc2f04d5385824a826a2c65b0caa175a69ed67b16b203c45b84d2d8d76347e3cf86fc9a1b06ccb054d0b81c64dfa623c7a32e412e0e5c18c4705fe0bec64b4cfd89ee36fa674c1231845339e34184a699cb1dfc3b986fc99a35e7cbd0918f0bb6463263ec6930d2a175a637cb9b069a2e1a623cb7105f22e5a622c35719f92e0e63c8b83060a3352618c369216d0ede30786b9076d308e35c84d6983f01dc04c4c19a1ae0af48b24c11841a16b25f9c7a10aea16925f2c0a1283d2f7e452938c80e301c41cf4bc3823e1ae428584d6951315ec227483b8d8a5a0a2eec5dd232120e63d085a89007184c123938d048514ae31e852b08051fde34384a68fc714b40d0857e8fc317cc34f46d58a4a129a2dbc5b7057e0b1c91345b7a2320aec87a451b8d7620ea1f5c6a909da1b521c0c34728890a5632687f727ad0a4e2a9964c84b75d1c9c641eb8b7a173434f40c5818a3c1c12d82931ec20a5474981eb00720e04761807507d61fb43e1842701390fae14a8e93052659747b04381818a099c7834293818a09f478341eb818a3c1c14980c51e0e07ac12dc27b1c8507ae14a8e930bc607ac1b980c51e0e060c1b3825b1eb61c84217829f8c9a3b2c43d4295818a2f0a12dc3730c5618a476195911e7507ae0c18373018a3c1c1b3874b1ec90316062800903ba07941a181eb1cde3d9414a825b0316063c7218eaf1eb50a560de8eaf0371096e14a825b06861df41b9877703ba0a7c2d4875517ce19745ee84812c550a7e14a825b1eca07ac7378343018a00241b98eaf0e8e390c7b08037053e3a4c14294412b221fb479d87c31dbd0a7e06280091eca096c14a85f306e61e140f781dd009a50041d294bb08c258ac5f3847517bd0a567b281eb1cde0af4ae78eda84b73d940f58e6f06860314004837303ba079412d8eaf1c8606e40c5823884b707ac737834306e607740f28f5b037a063c11cd5691802303c5f941eb818a00240f5945f1d2507ae1b9837529ca3b6c062800900963d942f9943d080e07ac7ad938b1d5e0e947b08e431e76178c01c83ea83d703140048f65287a17cc1b9837529ca3b6c15d83430efa1ddc0ee81e50a7e16a411c869f03d61a0c3928f4b0a723d849c784331c8606fc79d81910a3a2f9211cc0c500123d94a1e83430efa1ddc54441eb8a7e1a7c65a8cc50d06150429c8cc0818b07ac7b0827903d63d8413e8f651d2608e476d80410bca07ac7b08f070a360e0414a82bb045a1f94401936f00ea0c7412d839927ae16dc7a58f3b053e1a0c29280c5094d146e28d8e9304723b6c78381eb1ec23d942f780410bca390c1398ec3063a0e647a585e18d061a7a28dce9304723b6c78382bb1eca01042f281eb1ec20e3c39087470702390c0408273045a3b0c3f5831d104e0e641ad8f4b0306036499943819eb63a4c11c8edb05763d9402085e50efa0794215822d107258643f68f4b1cde1f0caa694950a76564c761429584d63b0a149c27d1ec108e6ae78f6483d70dcc1ba8f6503d63aa476d41eb83d60a54149936f0fca1784020823904590a4e0f58293052b09dc749429383d6024428d8ec30bc20e3c1118041010208e411687eb104e0a4c0c181b103663c1c7ad831d2e350a4e28d8ec30bc2010411c822d0fd221dc0f58091071e088c0408f651cd61c841498f07063a1c941cc93d71eb63d2c7158f3a85270dcc1b3423983d602441c782230102146c76180411eca17841b982bb1e0e)) (q (ReplayFast.packedGroup 6 0x121c5304ded86a60c1c41a4b9d8222579a4b2ca2f12ca04044bb861d1ce928be1c4838d0d521aac7244a2b8f1a1e2c52e4a0f8b1a162c51749e9869e508a4d1c389071a268c7298a0e90af0e241c68111021e215a47fc6ab10ad140e1c4838d0d521aac71d44e9945e394c4d4410189ba140c26e84e9020223fc4cf8b9d13d237b452c49e9973a1374274810111fe267c51089e9127e00a400c86a5147e15345154ded89ba13a408088ff133e2e7451089e9005200647168a2b820e28aa5cec4e71d4528eeb43881e945713a41c3838d2266448c50ec4af258d27a626e88ff09d254c46f684e109ba13a4a9884e7144123fe5ce97951475040627484dd0ba617042e785c91cd623fc4868a33020254c4515410191fe24dc2e785c90b82174c48684e900520e1c00c838d143a04040769133224626c6255911e89d339bc27484e713d226c26edc2f92a9527a673784e913d22e7627697c693d339bc73384e892170d545ce450387120e3426a81d92d4a1dc42d68ebc89d3045c28184e9143a39ac4f48a3289d313a451e8ddb146615d44854ddb8a0639aa274c50309d239ac51944e9926e0d543c885cf0b9217042e98503121a07fc274853f004a006450e80ed2d1e28bc2b480ae945728ec27e8a1c921713a426e80250032211c05745039bda13a426e80250032140c48588470aea02ba485c4e90122009400c8ea1147a24dc05783550ad22e745174503af7a37b2274c50309ba38742748e711c56242c27b8ec49217376c48544e989be13a45154e71943a13d451d4e1d8a06166426e8e1d09ce37b66f68a1c9cd716642e985c10b9e172474e8a1d09ee2432734c66108b9140e28189b09ccf5ef447f4a1987b24aca4b2c37112c926c66f68a2092ef19944b2491b841a3a12281c50311fe138427697bd1455244e1c5897691ff13bc270890a8a0713747518e1d1c5626c428188ff1cd6251a47fc8ff123639c4489491b89fa3b0a47fca551cf2246a281c38909ba5a943bf838b071a13540f4846503c21de429e88ff1c5638740c18e671cd23aec721850314aa286423a8a5c8a0707d41c4838b08ca0dbc2818a3f1426294452c858b02ce198c38196230172259275dc913121211d448b4e6789ba38ac014801f004a00647338575120a3b4c4fd4e6789ba38ac70e8ebb1cce3b0e6ed8a2093633a8c20389b11d8613741c4838d09aa07841c596a50ef214f47158e1d1d9526c626e89b11d453b4e26e8389071a13540f0838b2d4a1de429e8e670b053b2e2be8e6712263b1627a891a9d871374715890b1d86140c5104ec389ba38745154ebd89ba387475e85010a0a295275ec4dd1c56387475dc91309fe246a4f4c4dd108e28f42bb89fd070e0e3451b829b0c8e27a4bba4ea3943a174c2e085cf0b923a8c27d890c9d473a8c5198a1d09f25ef451d4ea389e62872750ca1d147a13742e985c1070e0e3451d869709ea28cc2bb8a37053627f432397749d3b3a7451084eb12153a7626f84e512253a4e24288ea9d17121446f4947928e15dc5044e858f4216b273ed57715d539be73784dd1c3a0e241c684d52d4a38ac48d81d90ee239e42d68a549cf313dc6ed4e6f89ba38ac73785031ce313d44854e6f9cd21374715891309fa2882735c4dd2d4a1dc47158e6b11f300a400f8025003223e42bb89049cd713f44fd9465126939a626e89b1ad4a1dc41c4838d2caa135247fc4dd07120e347158e1d1ca623fc4d884fd1349399e1c484dd071a13540f4838b2d4a1dfc23281e10ef214f47158e1d0052006427e84f71496286452a88470aea04044a38a0911e603b404983e320a5393638187910e5538ae1c4838d1c45079e0f38786986330c48494e198d760bba495c7f11255385613291fe9c0705cc19c4c8ba51a0ef494f4c019cc2379c2ba934093ef0d2408b47af8bca1eba4bec387071625f496a49f5858e45024f8d47b0b0527b66458c0093d3174c2e0869e8987147426189fe93cb101c4f0c025003202ba4eec0330bc63cd24edc38707124aba4dcc24304a1267e3d1947e92fb42dc20a930092b319944ac49558ef21dbc37c492b8c025d12481c387071a4b54469d141096a4c3a438c6f710b31de43a84857936a394c51e47dd8ade1a9208bc11713ee0e1c1c587dd1cce207632e84448fbb27c446987dd091a27b23eec11713ee27c44698575090a276a3d9c38b071a60723c7c4dd2c8d045e4f8811713da12344694117822e24ac1c3838b1cce163e2bb84c3815a111a08bc11703ee234a08bc9b9098627d43c588591cce1f744aa83711c32215c4f6858f10e22074a96828f114205943c7838b071a1ecc4be89e50222045c481899f13ba27a42b485350ef25f024eec95506e2130c4fa8e190f16216473387dd10ae27b42c788a1137205943c787b313ba25f418d81830e42154cb5a49dd90ae27b44be89e513720d3c26189f51cce574c4f485531b7627822c7c58b0b1e27a4ae989dc9373215c4f68e0303ea240c4dc89e51bcf047c72649b9898627d43c587dd12aa0dc470c838d071626e4a3d8de713d1380e42c838d071626e4a3d89e902ce130c4fa878b1c3225541b887dd0b16228442b89ed0f1e1ecc4be89e51bcf5ac44f0497d82160e241c68e531c9a267c087890290b30e2c1c687051c05215e3ee84c313ea1e2c70c895506e20e2c1c6858903f6) (q (ReplayFast.packedGroup 6 0x5f1407387648607040470889ff13421aac3e689fd1bce162c3c5870506da23e41819625110a21ac4ac8a068b1f173c2c787b38b3a14f449a85d30b82072c34b831b00520e1c00c838d020e248c1a688be8b9f173c29e88f30b3a24fc47b89348b9f23fc6f2885711fe37942ce88f30202225c2e78a1f0a8a1ecc43045cf9bca16742e985c103961a5c18d8029004a173c1c3838b071a155ca0887b30566098c91f920d063a4a9c0d88446912f37942ce88f307120e344fd89ff112e27f472989a101ea260247fc8ff11e616744fd88f7140523fe29f88f30b3a04042b887b311fe2884430c9a510c2045a47fc57111e6167442b88f7822e21be38282071b2521861a48301274d215e2ce88f30e0a28fc2c58a510f1625923eec8952d36045a3e6cdcb00f609c23d9cdd907120e347298a0f11e616743c5870506da1ecc5198a2f147e09c4414886f12ee29423d9c389071a394c3d9859d0e0a23cc3e68c99040a238a3e6c34d13111ece2ce88f3112e1ecc1a6898c8f67225c3828c99040a239a2cec53d039623cc1c4838d145a25243d98e53147a1674505858f14b2225c7028a4c8b1f0e1c1c5858e8b3b072c1c4838d0f66394c51e858d0a7a25242ce88f311fe28b41b6838b10be1f34526888b105229843c9885710de39a450d47cd839614f44a48e110f9a1f7452c485f8a7e37946f1485786da1e4c50447b3839614f44a487b31c22379452c857114161f343eec46914351f360e5853d12920e2c1c68ef30ef60e2422e47b3839626d429e8949145a23cc3d98a59149a28342c5859d11fe0db44b7890510d61f342c5859d11fe0db4080886f10a6372c51e8de7123a215c18194f711ed1ece0e58e1c8b3b0e2c1c687010e163bcc526453d822e23cc0e587dd0f6629640fd81010f2a28b44b4859d10be21a441989e10e020e2c1c6870b149a14f443087d5068e4ed441a9425123a0bdc073940493c31e542c488ff06da21ac4b789058cca29823d9c8f303961ecc3ee89e1120a28363c98a6093c30e2c1c687010e1629342b48534920b23cc1b681cb0f661f74516896911fe0e241c5838d13c2286cae9896f14c2607c5078a4d0cca241451e49e183961f742388a6092d30e2c1c6853f0a9a1564526896914b11f760c1838b071a1f7429f8e2d0aa6159450f8969a9ba14d4497c1d70ede16aa3eec34f11e61e2c38281010fba29744c2872b121b226c44486d1060e045a3eec5d30b82072c34b834f03060c6c1c3838d0fba22fe1b3940c8fbb1c14479878b069e1cac44e87d701ce509408b47b383961f7438287b314151f760e587dd113f227c2b385631459227e505856513f51f760e588f30f66282c3c5834f0e56227c4199469022d1ece3d981cb12251ece0c189e08397072c1c685930fba39843d9893f125e120c45f47b383961f747308101121a1ecc5258a028f67072c3d981e31cc20e241c5845f1c7223ac23488da921b072c3ee8e611b8a2882482d6af1115199e0ff9716839725a433387a107120e2ca33881d039616ac08b81db041a117c482890d126611b445f490d921a237c2368a0c921b045c1a3855111e604042e985c10b9e17246008a65121a39244844a658f2e2992482c8f30f2e0404014801f004a00644fd892f120a15341a38a65861658e20e5c667103a072c50381cb0cce519c4a181cb0a7e25a453288f29803045c1a381f911e61e5c0b68389071a394c6f38c4306f620c43eb8829032e5204076890894cb045c1a3879702da045cc1288ee8397199c40e81cb14c929764798389071a2972532ce8b13f5072e47987930a7e199c40e946712d21c2c2c5836d07120e2c1c681cb125e140c51b886f2d8e20a4499888b303e24da51bc38907161984331845d1265072e0e5811694571e4c1c4838d12b221bc35486ab1c8a27f20e5c8f30f2614fc333881d28ce25a40b6870b0ba600941c38019071607e41a380af039649643a695ab145620c4a104a2b868e0e1c1c68a2a839707e429f8029003e009400c88d715d639f441880ed1052241460081ca94571f5ca0594249413198cb6349698cce23cc50f8a470f26519c49d881d13fe158c0b2811711ce0d1cc12481d870e0e2c2ba881c91231dfc26d466791e60e241c5838d1c8628245138a51148e225c51b889112d2199cc0f8a1691230e241c68897146e394c4d786ab0e1616242a0836d10d6217c448820511dd28265048a2b147e12344734a2b9c860db4479858b0e1628ac5178a2112ee21bc4148a65142611e44754dcb892259fa532c38707120e2c1c6865d303e1114519853f111528ae2468a2a94bb1aa43558dca945723cc1c4838b071a237c44b88e308ea607c46d4a099412280c503848d11ad2826479838907160e345158a0914ba289c5288a47112e607c51b4a5d89023a4a52ac481147d28ae2358a2a949750ac08b4a2b88d22942274c389071a1aa435584e89413284c50b848113f1251e1c5838d0a7a3bf429a48f3928e295452e848d11e5251e5048e67080e251c2b48a4b0aea2994381853f070e0e2c47981f7145611243228f7b022d28ae7338407128e15a452581670aea2994515853f0122589c08b4e67870e0e2c504844504fe111a504ca5d141212144794e4987160e34aa24e3ba02a40841de903e9c5701ac465446f88de121c50b48ff87120e3435488fe9c3b) (ReplayFast.packedGroup 6 0xe5624588ea803f007c48b848b11710e4e2ba899e80af1564b5d401f80ae0bdc0128393049238642e9801f00520ac21c9c389070e408a1c5c77b0ea5045e1eb920480af045c17f88cb091626ba00fc11705fe0f8c465801f091226aa00fc11705fe0f8c0128e09134e38ac1c6838b28f626a400f85c904860e1c1c489a509223f1c80e901100ae18041de8395072638d481a824d1f750f8e08b8305118e0f8c08b830508e2265a1f1c3e3022e0c1417b894d13060e241c68e53131204441c5947b141e009420881e9073208cc1c6838b28f626340ff836b0712104c40081d502ce248c22e8773132e12344c89465090a2602209c28d0cca265a208c38b0712117a1f1c117060a231c059894c87331aec17941cb860e5cea012c0250202072c28789da839700941c4838b071a607c58a4025839620740128a070916235a1cbc10113b50db62488303898a073499641cb8396289c24588de8397174c2e0869703960e2414dc3b907a2409a0e5c02503960e2c1c6836d05360c0c14d836d0ba6170434b8025070e0e241c5838d27e24b341cc8491072e27e4c0f89fc872f174c2e08697070e0e34966836d05360e2c1c493f1073212442bb839708de284a1cbc38907160e34c0f88e3072e28ca1ccc02507120e2c1c689ff142215dcc0f8a3f11ce0e5e24697b885370db414d85d30b821a5c012838707160e346f292db09864b321b6c29b0ba6170434b836d072e0e641c3838d25b64b3428e893b0aca5b6a1ccc5d30b821a5c0e5838713ae27242a592da872f174c2e0869703960e1c1c4838b071a51eca6293f113810db601281cb07160e341b689f113790db62e985c10d2e0e1c1c692cd03960e2c1c6836d0b0251ec4e688cf091a27421b6c3870ba6170434b838b07124fc4479856906da0e64248839711cd0e66471839789165ee21b6c38907160e34260981f1bce268c50d89332dae242214dc5d30b821a5c1c3838b05364b0a181c57128f626f214dc5d30b821a5c1c4838b07724b92138c6ab06021b42012c1cb07160e3413889d128f60094528829b2f720e241c5838d303e11a450b429b9bbe09c40e589d1071a0e2ca3d8a470a920094203838705364b1c95c92cd0afa1d1c20692ca8537174c2e0869d07160e3420492fa804b00941c6838b039609c44e8947b080e174c2e0838706065ee4a33869705364c6420f92cc860709c42338303142d0096138802508ce285a012c271071a0e2c0e589d128f6250c2038025070e00641c5838d015e23bc04983032f72424420490a086070e241c5838d303d09c6138830303960e1c1c5925904d609f4235848507120e2c1b693ed03c6117c46d436d890a233a138c1cb04e20c0c2038025003202bc134857927de273424688ce8607101c2e985c1070e0e2c34b829b0606191c984840925c10c0e138840703960e241c5838d13ae51ec2c18913036e11ac50d845d0ef609a46cc42719bbe101c2e985c1070e0e2c13886970536220c181970f04d209ec1c4838d1bbe0c0c1cb81cb13ae5b6c2488a3d1ca6174c014836d02e60abc19c436d87160e1c4f288828607101c44f856110be2522138cddf04e20e6413e827f06da15241f1830286db1c4c352836d0ea61e8452a43e384e20e6413e826b27da075c0f181e11bbe12441f187a10b550f8e1c4838b071a120451984db0efe11942358a12873309c420383870716220c012801904d24fbc05742718d4a072c1c3838b139209c4441836d04f61d5a1cbc38707160e3497c92c708264c4a1b6c5c10ba61a72138cddf0a92072c2e9802907120e3413e827f04f20c0c2488271138a394c1594303870e0e2c1c692f9258e105485642719bbe15240e58387071612444e28271246a4af4949919d1aba0e5c1cc427187120e2c1c683e3303e27020e5c59d0606072c13883030b3a072c29e893506da384450f854f14ba23cc3c5870502022614486872686db1674479878b0606072c510855b04e2288408081171ad222b4a1642718c8e289a0e5c8f30b3a0c0c2b0836d0396045c4378a2f0f160404437969b1356226c1808536839723cc0e5853d0b3a0c0c1b684111c22174c2e0869704e215843c58705070e0e241c5838d0d521aac27489a702da173c9f8981f134509c608b85610f160404b4d889b1112589418096d31352379c13889a6882315843c581010a06249408b83010d9a5a6a1b6c3030b3a15842e985c103961a5c1c3836d07224b6a1b6c76508220e241c68e53060616742b088f30f161c1429e836d0f66384449b858d0b1e21ac51b89428f6710441c4838d1ca60c0c2ce856111e6101c3c585d30b82072c34b8101005216144a387b30a26047408b886f2d3628cc44d88892a260bdc9c047b3820225f40d989028ecb10442ce88f30a7a140c70888f7145d173e204945b10aa225420f872688230e34181859d0ac2101c2e985c103961a5c1c3838b0b9e4c1496d84150826104413f93288b9f0e342ce8303080e174c2e081cb0d2e0e1c2c18913036e06cc4fb940c8b1f1e2c3ee42718ac21c141c3838b071a124413892cd25f6215420988950e4d0c0e479859d0e0a0db41c4838d0b9e1ecc708858f13f627fc2c583031ca627f413888291456281a181c58f13f616742e787b31c2227fc2e981cb0a7a170434b88f302020e1c1c689a10d561f344fe8de70606)))) (q (q (ReplayFast.packedGroup 6 0x1c14b6f41c591ce071402b8221043a087c3c8832905ae230c4c3899304062bac2c68665106220ac3fe885d02c60b5419c82ef10aa25d242ec057118602cc1b88221043a23ac42e81d485af1754110821b0b86236a0e2c221043a087c41d88e311de0b5c0b18339038a26644d989d5068a22b20e2c221043a20ec47188ef05ae07142ea821b0b861e44194837d1056236c16ac7fd0442087c0b1833900ae0dc44618971132625d49e386650e0a0c8c435886705aa4842477c2210436087447383291da23a9c7758e8905a20adc4b848e78442086c4cc876526790b5e4718221043a20ec02b8371043e239c4cc8a5f11ea26cc332879b04060be4b8b88311056235c16b886b068a1c0419d89d491cf238c110821d1076175410d85c30652239c0fc9469106220ac3fe88db11d50b5e02b83710442087410f82f9242247248f582d7050e0752475c05706e208844618971132602cc33281d5051a0b5c169921091cf238c19487910442087441d805704361d9499e88c312e2264c4908aeb0cca19ec41588d72a9225d2194c3530651238e2ea82210436170c46fc97911b71a7c99e48d790561ff441883710166080c43382dd85ba0752469c48d13d5233e10585771181232e05688c7890a276242fc32b10be0cb2460c7a30b5522fe02b82210436084410e821f0522479c8b091c524460cac7ec8257046a0e6c01997f70fc922e60199588915b0be45e04329865219ec1a983551241227e110821d0626386244bd75d13d60804480486f890224b2430c221043a087c19d83390ef259c242fc2570f61217608582ec8ba3088410e883b0baa170c2e885cb28363864af14857823e596242ac6a32a91207619282d705b2229a3fdc4f52ce91f3649e834713951ece46888cd068e22ea3c7c221043e586a397c83b0a291b362bb93468c5b4fcc52b455188e6122c50a432992f226641a4897480f701ec44542c98d661f3212cd3f32c19015e36680570f66247a02bc94b00ae03c44ae405792a6252c1a881f912ce1e6c3c7837b1056206c41887d7105e203436685d312a20594a1280572de20cac16483290e0218b401c80750aa209644b187fb0aba1f0c24695988ba7088410f8361230d015e4a9894b06a207e44b3879b0f1e0dec41887d70d9a088410e9425052214fc4a7805712c61e842a8877905ea042c0ec811d0b5223ec26e96aa80af088410e883b12be14fc4a9835103f2259c3cd878f06f620bc3e786cd00ae15742e9895711f6197408e940f05e915464a9894b06a207e44b3879b0f1e0dec41887d7284a154429f86cd00ae1e8413e874e8aa314fc366805712ce1d5c32e8957090215444b189610f421c9e38887528d9b015c4b3895312da1cbc48f81f906aa252c39388310fae21544b0838d12a20d9c42b86cd103a258a42bc0e70de521564a981f90e4e20b443e873186aa1cc240ec953284a159c2a9895712c2574c4ad847911811cbe397894b0f1f254c10e8305060e0be447d896b0a36253a397c96d12ce1cbc13d878f105a21f44b6867b12a2259c460881d091a258a40ec70512a60d243cd8027002e082c4ae95110e524f844b086470a7e05d44ab81bb013604123c7c96d12a619ec4a883491dca259a397c9530cf625441a48ee50e5e19ec4a8870512a60d243cd8fc880af015c3b2c5d50b861a7a398c5531c991c9e4a983530442087442e950f05ee0be447d941b129d19ee110821f06be380a02bc95312ce1cc43d9891f03f219ec1b0874b0e8225444a5872712c60e0441887d700ae2572393c94b12a61e6c2d484dd0eca1c9c47d47658baa170c687869c8e4f254c182949d00d6230233dc7b312ce230448f878f12a61d943cd8aeb10621f5c110821f230e25440b281f90cba19ec04881930e4e23ec246952f12c51ece4b383650f661f7632e80ad0cf51ece460878f890a255a3b2c9530442087c1a1918712a20d144a5473192ce1cc44b1848d11811cc6110821f03ae5f6c4a881d912a6259c3cd821d041a082c47d891f068e0e04417880d0e4e252c18295d9129e20ec176831312be52dc4b5472f8436087c3228647050a02b44ab472781da2572170cb7f05c11bce110821b0b6f16dc8c0438d82fe0e32366c3550abe07ec4f496e32b1e25444b0816307191a96398875b0e5d180607680ef17b9174e2758b9c8b9f1b6c3728786810706cc04194768b9312f425a92688b8332c42468ac08b3b1dfc3b986f48b1f1adc30a453da8261e3c46945378f2238941bc450384f606f2274d2af082b0f3420a44c5a8ee54e2261c353183511be133834088d30f6c1e09020882b0f6c1e0900c882712dc25592cc872f15342b285591b990e561a78c9a872707ec0fc81f715f10e36110821f0e3a0d021c4c1f903ee23421c3c38706a60d446174387996a0d545f041018bce197a014c0291ffa0f2c9434029877e0ef4803402583fe4f14af3401f8a1a0e4a00cc397004a04044ed80190916007c28688b8803f0e5c24383948033006409680290202276c08283970916007c012838707120e3446f90230dd21bcc58943e38f3652ba1cbc39711de01ac1f14397872e009448b88ef0a1a122452843e38202276c00f8025070e0e2481186f31fd60ee47f6401f804a04044ed801f0a1a0f8c528848911dd0f8e24383e288231acc6e543e38202276c012801f0a1a) (q (ReplayFast.packedGroup 6 0x2332007c0570442087408991c50522003c3328992801f088410e8113238a0a4400783250646015c12b94d303a216241b880b700460a340cc88010ffe075416d876c8047534c03c80570166008c32e81c513b1008e10e8057001e02e410d914f00f21c84011821f050a474c2f181930c9a21d443d93730fde563462591cf022a47320c9c21b043e084414240b78442087408991c5052e0a6400783250646015c12a825729a616241b8821b043e1e7468a816b106220ac05980b70fae21ac35881fb050a474c0c98211880e5c720c9c21d0436453c2f194d303a2003c03c872104224e1c4588193116507ee10e821b229e01e4108865d04fe41a401c81c511663d5a0e2c48111d905ae68a93b70519044e007805704aa095ca6981d10b1201e439083710442086c1088289050e08dc0fd9161038a1e7468a882b022605ac0b28327080e1974458886b244a1abc2f193868227345441882210436458402b823503a2162403c837104220754087811305a64844145865d04fe41cc127803924463f642ef839b11261f9424188b30f4d0a2e110821b22c248942f1821f050a5c747ec8407112612344ee41fb80ae0a1c144858906e20c8c0cc881c83a3081c0fd892883331e743cc89ee816b02d447480b513d624f40cc8a01090a293a0ccc221043a20ec518858d03f2087c03c91871396059402b821b0cba0a1404888e9016605a44188aeb06ee1e5c17b8e1914a505a603c805706e2088410e87d703aa06640858168816b088410f8079230e02d40b1816b03a2249c45d816d08ee24e4a2b893083a3058c110821f00f2461c0b28167119a271c23b9457137d05ae110821f00f2461c0b589bb02ca24b20b5c48302d507264db8165125105ae0b58165117505ae110821f00f2461c46640b580ae05ac05988d100ae05ac05988bb00ae003c0b58d1510621f5c10e821b050e453c11091c5016a02dc05981c9032607442ae8481032e0afc4c941d180ae02cc46a4193843a086c8a78221238a01e43908211043e101c32e828523a6024431585e3032622bc32680c7007a21dc3d5416b80f205ac32e81d10516276424188d08517227c110821d1076502414585d106224c72145c89f0442087441d940909021744188964283a301e40b5865d03a221bc4a041d18aba5e3a0b5c89f0b12088410e883b00f2015c1b8821b043e0a14048816b0a7e529c17a82ef074e042c17b88970f5a20ac4428d1513c655fc4f9416b83a205ac2c48221043a20ec02b837103f606643d687d5021620b41768d150622278c088890083a31f4c41595831a2a24a20b4c2f50a7e529a007c169001e27ac49e805711d2293c9e393b70701003e0b4800f038b234424689ee801f003c0b5c8bb091a2502007c07900ae088410e821f068e05948e091e71a2a20ac3fe881b065a1d8c38587090e0e0a2c05980b7016a22bc47688e5001e12048f588d505a219742b788c9294e0bba0b4c221043e01e48c389cb119a12344e7400f843e086c8ab822123ce08748e08211049e47e47e685fd0bbe00cc3ef85b9001e4d8c14b94f8819b1ba4128407980f2297c24588f480f3071416a807903f2080c0ff88bb116e19ec1888317119a232446180f511e101e6110821f00f21c0438187050676271c4e788cd090a11e424689bb137e574c4e5407985aa1e440e282f706fe20ac127805706e217542e1807906220c5c1948699019a07440b5816911e1074602b821d043e47ec14491d482d720ac3c8805706e2122c52d81698d563c4443540cd905a21f43c889ad0e5219d4955407985aa1e440e282f706fe20ac03c81690916245406689ac82d3015c110821d11da2324332883b10c2227c47088cd2d7a23c203cc2d50f22071417b837f00f220c40b4816b116e22bc415881b10621f5c16a81c5049e0ca446188bf119a0e3433d88e51176073e2a994f482d70dfc415805706e200c446b886a82d3015c1b8876b0cca23b448a80b3021e075203cc82b103620bc40982d5038a093c17b80570442086c10f81cd02c60ce403c87670cca273c47688b5122a0d240b4816b019a26b417188bf0512455c45c8fcc819b088410e883b113e28d452d899309e25cf203cc221043e058c19c81d1039e20b443e882b0ffa0b543c881c5049e015c1b8828d051621ac2ff807905ae1acc35486ad0652033415083231fb253e471982d88543266c44f89d2819b088410d8fb322c253e43f98323019a0a8216cc7910066089411483530bc61ca216bc82b0ffa073c02b828b0442087c0b1833911c2270c16b8a3480f320ac3fe81cf00ae0a2c03c828d0442087c0b183391036086c10e883b05b222bc46688c9069205a419188bf22c222e47ec42d98442087441d882b0ffa073c02b828d06e21e440e8886b043e058c19c848b135a273c48a82d9069201ac7ec42d786920c8c7ec9223018219d4839827f24490b56110821f11a227bc16a8163067226dc0b2816d1252279c465948911a50b560e282d713de1e3402b866511a202cc16a8371044208741c4899d1076227c18889e313e624042c686a90222229a1c4c979038a0b5c4f7878d11a20b541c4892906ae384c4ef4389844219ec46589b7069a0a447ec80c120e50b5e468838903fa24a4480867b06220c5c4db899d12f203d44f941c58baa088410d85c3038a237a16ac7010e06) (ReplayFast.packedGroup 6 0x964367813911e20e3446682d709ba088410e88b707ca0c2446487b905de1a8c07bc00f06ca234407b88f485af0334110821d05ae22dc1f28309119220ec47084f124e10b5e0668221043a0966a0d88c905fa0a1a09cc6cf019a009c00b889f119204e41c688cd07ca0b5c4aa815d020e057400785d5004e08240da93b304b10f9614880cd044222dc17d921a85af1eb447641398d9e23b447282d702721eb445b86cf05ae227c46480cd0cf6233417d82df84420a1e148921a8273162c44f88c9019a003c1a1805706e2088410f89550f1e233414894e902da207c410885110260f9445b82fb021e0b7c7eb91e524260a1c09c81d487cb08249d988dd11c2138420842d791ca227c46486cf11da033416b87b90f5a25541f247b9917603340138017116e03fc075910687cb003c1a18221043e4f540ae834101ce0f9446642d7913e2324013801705f622dc16b87ad8a1a1eb2367c8ed001e0d0c17b88d11dca20bc41888890fae1b3c478889f062e232445b87b9119a0e342e9835f11ca23d445d81cf82ce073a3dcc8b7019a08840138017052223743b6c1052c891b3e468879b05ee1db418888c90d561874367476d8d9223440078221043a22dc18c883b11c21aa427881fb01ee1db445d476590760c622e1d13b2266448a066c00f043608742e187650e961d043dc85a50dda03322e1c5d50b861a723dcc7ad149e122447647b38f46118422e81db0b5a141c1da47ad8916121c47445518aa223b4245847111b11eae75a937326d51e662ba844a8edb0d9447a476b864a05623b3c5e90d3d1d6603095fc8e131e341838729291a3b92383c209280a06e20efc23327ee18240ef43e587ca53a2379c0bd00551ace26994e30d7a0aba358c7110ea1096e12d97eb1d991abe3bf87730ded1ab6077830509ca0444b3583768cdf0d940e0464d80965552316c60b1c8101ee03d84108bff0c1cb65954a8033006463e45ed803235122ebc0192e51174600c87b88b73006442245b580325cc22c4c019301d014e00c80528abb0064a58452780325cfa24fc01928f9126e00c97f0892f0064bbc4419803257521f5c0192bd50e2600c948a870300643ac436f80324efa0e1c01903850cb600c93b0865300649ab43258032335a191c01926b100ae00c802a85c700642eb42e18c3a54f216dc82f1056204c40d82e0816f088410e80b713390b66afa8fc085af041c0ae42d583fe5ec2011c0230891079e0f281e685a7080c1bf42d18686362a153c06310050a662e3849a83f71e5c0fd41c58baa07120b4c5d502d10a5e3458526851b17942da428b840e19ba144c5072d7d074e21981d282f305e424f42578d6a5bea12ac5df092d08de2598418846b1e4444c42118aa65a3a0fdc30b296d07460fa9448833707fc0cd41c9860e2b5a0e2c6bf2ded03de3c880f6833317b49b0419386de20520b4c6bf054d04562b197ac816b0d14607407983f253f2011c44f0ae21012007c115001e23b446a8023090223a2007c00f00f202d408a8a0528ce120c5274115801e1f7403c41138a12211a05ac00f043e01e410d8023091a121450080ad0cba0a12011c00f28ce01e2007c00f1176122c4a0400f801e088410f8079230e233447688d1070220ac02b879b0f6619940118165115e230c08980b5004e005c083411381e2237205ac81b00ae0dc4110821b043a087c8738e6521da437486591151f3e0c942ef805110be21aa011c00f1186008c2ea8221004e086c2e1801711ba041c07890ed21960adc37991690dd61a72011c00f0442087c03c91870f65003e02b80b5004607dc0598079001e1e84110821f230e0dc410e8113107604540c989cf148628d40b287110ad616343a981990f5a20ac0b44199844208742ea85c302160bd435d869c8327088410e883b00ae07dc0598079043e461c1b885d5004e19943cd9421105e20ac01888890ffa4f1c43381930f5a058c0b2862d138d064e02b86650442087441d82cf043e01e48c3837102160bb417a82f70d461aec43581990326274a0ccc22104360c948b0824f24463f6476b8e330735064e110821f00f2461c0c9411584420874089883b00ae02d401181f7016601e410f918706e2162c0b381150cca1e6ca10882f106220ac44481d502160bb417a82f70d461aec435870b13a6064e1f589c2822b015c0598221043a04540b4caeb06ee1e5c17b8e1914b50456110821d107628d42c5805706e220c40ea810b02220bb418889148227008c03c8221043e461c01380170916273c4d68a23020e264c14880f121d902e63d09496816b008c0fb8057016601e400787a10442087c8c381c913de02d4048827f2e3a15d43aa94a70e021c444f3858b0172267408989f3003e24044bc89df0a9a3942089c9e70b16015c33283710baa009c3c986ab2c46535c453890113c6042c284965e8173088410e883b02d2227c17783a713c622344f982f7120213c471e40b580f2086c10f82850cba231a011c221043e01e48c38023136e0d444ba4023868e0d2c4bc400f801e02d44f5400f816a27bc0078221043e01e48c38022816f506c48040b5801e088410f8079230e1f3405a8023128102d6110821f00f2461c00783470f9a273c011c48d0f65003e05a94d3001e26b424688c8801f534c0078221043e01e48c389cf0442087c03c9187091a))) (q (ReplayFast.packedGroup 6 0x45e7e78931022e3f42498c3bd077e3f4a496c931125a401a498c92d078a4a3a496c3c307ba3ffa495c5270ded24a60a5815103e100a60148d9724f9249e85996e12125249656e82ff15f5248e35d86f6826b3e7c09a9002924304c4888491f9fd243dc92343e5a4fe4a1488483e5250124763cf87509233078c0ed81bc922f1de43b786f6922b244c7da83dd2319244e1e783d11f8117062e08cb2921b0824439490b85520b8a484c52706dd241642382e29207133c1d8490188c22c5247fc55d03e123ee06b802a8bc317cc2f048f991f223ec53580f114cd23ee07680ef150d23e653b8ac101d62a42090cf51055a048447648f7865a1d3a47ac2fd19a516261808aca8a6b162429a48f3858a46ca478c6850ba25d52477d551044923b61cc82f30c0a1892475c5e3229923a601c8c1e91cf566410b87ba91cb200c15748e388e2308246fc8df08e25902470c2bb2471237e65684871955237631e840491b71c9432542958c560a5229dc5890a7508de01b823691b3450415f923c91af417c8b8818d219105ee0bd81770055235680183bf2519234e045840291a3076ca4148cd862e1434465c20d26992326060900a85330ebc14c902e90c713dc07783050f3a0d4443148c7a9e6516499648c38f4215ac2d448bf8f4215d42d448bb8aca4fa245cc05f00b607c245bd41b1d9a129245ac021020922ce40e819d03e1048e26b93df02460412458c6b90a161be2457d147227212c489448adab0a0c4c9c648a7811207c209ec1f9060a04f2450c31702b9227e44f88a1027604cc86448a19f6204d47cc489faefa3ef23acd55f0d2d16462c887588c5b164431645cf8b22173a44cc5912fc9225e2c8961c912716446ab46318b2218c23fbc5910fed22162c88d9c90ff16446c2486f8b222eb2433c59126a921862c88f0e90bf1644bb0485d8b225f8a42ac5912bd121462c88e1e80fb164403e46878b221a1a423c5912fc121162c89262904316448fe481f8b225fb240ec5912c2520562c8961090071644a4f48018b22543206ec59101b90e062c8838086df16441b747ff8b224de23f9c59126691e1e2c8878683e316440f847df83f20d44ba5807881332e5426f8b90801716443ac83b28007002c00180988fbb1e8c2838f388fa700e401b90c88f9b0c2cbeb47c989ee32e22cbc4e71b4516462c8859716291ee621f8e7e8f63171c34e47ad836a53323c7c0c100011db62738bae8e1729b417c8a708da324ac3f246cf85f6334a237c46f06cd1ace6e183768cf713b46cf42d783fe0b5a30dcb1d0aae2cda2e9c4791b0d162e6ac84791af515465228d27171a0c246464411882215446ba4567a7762e8427b8d608aa335fc2a58d64882310442ab85411af110466b585451ac50f9628e84b31ac50e361c685592ed10e3660a854118250db625386830e1a1d4a16fc2b105e90b761cf839d002216ec1d942a18aee54c2143c0ad038109c63e48b4b06922d3211ac89d1052226c428836c83ab194432b852682730c1c323823481ef1e442b3809303350336a8180d70fea146c08240b78d66048c26a4057a73251ea00bc0171186005c05b805701661544007834313320d941b08979124225d410189930cca1e6ca228485106220ac419897f0ffa1974433827b019a10444c540cd8e1603da05bc017118602dc00b8551080e015c0598451001e0d0c4c989790cca1e341019421106220ac41988290ffa4f1c43380cd06be25d438280f71316574c246898e81ef015c1b88221043a162c0b6886b03aa0b74351810b05ea25c2066c721001e0d9c490831b071a21fca2e898a816f005c4bf84851325009e1da9022802f03dc1f282df128207dc15089ad016e09c4066855108a2003c1a1822113de0ddc4188829002e04e414389cf071a174c5218a5f12165174049887e802f0884013821b002e0c5c48a80ff00d6592a16fc2a107ca26b405b8271019a003c1108027002e0d7c4e7829105be0c5c48a876d14450b7616e88a08bab1c44b1a458d894e0a22208c3ef0ade112a05bc0b714b60f9624580f6864f1eec75842a184e202dc02b80f701661544228800f06860dc4110821d1076227c1508a5b147227cc332858d04061e6c77294ff106220ac1f281d5064e21ac35183a712321ab451443e5843a088441d889f1472042c08882ed06222462150c2cf001e0d0c02b889f0542296c4f9838d0cf6174c77294ff1492251453188310aa6059c2428703105252ca138c0b70442087417b82711c32506c48c830513e509c607b848b13de0be44d642598d721be205bc25905ee0c1c17e8309016d096607b80cd001e0964127827d04f609c41f284110c3a030485f4411a09219d482343e5801e0d0c45a89ef0f2e2bac417888907ca186c110821d0d561aa44d6883b14690f96110821b043a087c905903d264a48f48ee91b30da2178c31580510f6109c600783430442087426e83e513de1e5c575973b105e28d4444883b04e226b21f2c61d217e030482342d78222540212cc0cd01ee003c13d908101823fea09cc21f23e503de110821d0d9e04e44788259119220ec177941b11c21a8c45b84f1061203dc3dc425984b22394476813911e21e4c02b8665001e0d0c17e86ab1ea6233400783430cf6174c46888bb11ea1c0c2a9853684b304e447886cf019a088410e838d119a) (q (ReplayFast.packedGroup 6 0x28aa278cb1b14ee13c4591497392e64b64213909496af5e648c84b4fa62e12bc8a54b4b8c62040208ac1151851261e07880ef169d130e2618c8d17ba0d54654425784ae182c4c34b45857648ba2dbc2d10b6d130e2618d2906ae300a261c3510985270621089c0964f287c8bf4ad795ae42540c7905096132ffc6064ad78322062c8914abfa79a18b250dc1e11435190e3bf864294cb0ac4b64885493df036c4f749678fe60412457d41112ce22ba531c7a3164d29868819173057e485a51bca37267113ae5638a6b09d62b0a36ad6150b9a1b524dbc0df01b626dc1564a5f8b16100a524d739149129763cf86f69487290c96f463d8d3e18e6b6488468b1718e431e447788ee162a46ec8dd2c0a207a52dc0eb02852966218935e88ef4ee458584771ab5295652a848508d62afa52acac908da32b2529d6d9194d29460f58ddc949f0c2cb604a4d8d2a0dba3e4c4e50f91208e22f845d03b607a44114a4b8c7e18ec4a04a4981d60842523c3750d7618c2522c5bb2b612176a23885c9487452c25e9326947f1e7c3a9425784ae175a51ed0b1031644ea51cc5730381279619a95bd0565159e2b389e5174928de51b9667178928de2728cfc8b17162c5844a358ef21dbc37a4a33812a2a34ac84a3189624c3a517c5df0001238ea8f88e3187528b66b28b03091a359a4c3c79f130d28ae5fb8c2f06923012514cc29184a13ac5a845d3891a174a513c1dd0371288e20c8462944317345df4a1f943e0b1c15d90f2943f488c15f9114943707640dc42998b8e0a6216fc11d05bd072e27181ca846b152c11a4a1983b6462a50bc70d1b21014e0078052828307d40a04a158bc61862170c79305c1277e34689de9427011cb1b40838872020a0bcc71502f1149629284310b7a100c01085bf094d284600b802a83bf08cc0ef4a0f83ee39f2506c3571c25282e0b98ba8828304440a04a0989fa2992503c54d1b751f3627887cc940b41ec207926492170b1c883417782ee242a500ca0121f212bc9284a01895a12ec87e452d8a5a11224ffc16529e926764ff8a0106a60d545f3498585e25adc19442ed933a0874176441d883a2612501d7031819259e25989672599280664a8357181127fe61e8d4b06a233124fec38713f734ec1ab8c0493f31e2c5db449fad6e127a4fbc3091a7127ce1838305176927c618382fd19991b3e36789f116de0be45c049f185fe0c1463b490b801e242c19f49ef81be07c233dc67b1b5d072635481c893d727ac4f78c95069633da4f7d5db06a2321a4f5cc092bb62fea24ec2ab093a0ab24f4d163222245ec15f921e93cf2d5c2778c3293cb13bc6b7490b84be242c19e4395872a31fa05ac0b51889271e19184d68b2f022413144ff89e613fc2cb4985938e31ec4c249e38d72347a2cac5950f0d0b2e1a982ca93c3599415549878a4e261c399878693bf0ccc15649db881a403a4ecc33310a9260e0ba898293af211ca5e49d58ef61d524c1c1e503ce05cc4c149d3a0060f7494f49d1883e109c84149a993520f6c1e2928c939f0f148c149cd879a0f0492741df9bea077a4e5c62d12e927260258dd08d5b07fc35649c798f642524e2c1e1011e0ca24e1c33f02ee239419d49c18812429a20ec4250816107484749bf871a35d46b2854d182d0e366af838c937b4d0c1e683c11431217642e97e905c526ee8f7818d21c91b063608614936f0dcc0f849b5808620724d9c541187126be4d783dd07a2495a4d7cfeb135b0f3c7fb46978b76171c34b452d880a14b422749ab87ba3eda1e1c3c3078a3f024d4cfff0782400a297c52f0b01269eae28186934b101c75249a38d8a144a481c591120607c2363c6050d8d26861388b5a933f5fa4121499d928a0bc24cdc94528f126664a282f4932f00440c34993ad222d140788b5c93231794bb791be8df31dfc3b986f8931f1c5c38d85d0931b342c9c6498b8e2e0d02321c7790c852626907958d260d261e29386f4930b102485246438c86251238ec71d2c61260e318871e93031adc121497f8cae19444a2497d908e53ea095c01b025525e6b3d8d3d176525de5ef937e92eb16441da4971804202fa4b7c77906660bd2355d59d055d14ce3558532929f1cec4a7496d8ef20ccc178496992d25e9c1eb909c928745d44a1910492d70ed49a14969a11a425c1e58f8a816f4e6405b4967897a22ba367cc950d9e2e524b2caf314ee0bfc56a49638c661c5c17145958b2a1b0417148f591ea352246cc8d92365258655d8a6b05fe2ada4afc3d92319026604c8b8f1a6613ac69a4099813213dc2728d3e92bb0f5c1e592b692b72c945608b2315aa03d4573461b80d62e522a2c61b0a821514592495980321aba4abd09f21360efc7cb4953962211d458f4951a0b23e0c1eb9050896b12d485740dd81ba4fca4a7c7450f0d25360d785a1041d252e93b84bd24b5252631683b2928f251c8928fab077e44b24a3c94707ae0ef47d149479f420f2c88d49458d861afc171463d8c7a1e1a4a1c2bf2431250636e86e70f0d24fe7de91af07ae462249ec5dd2c960f5caf7412b804204aa0c9c167032524ee37086f10f0d24864908fff07723ff2490c3c507a249f209ac1350276248249ccfe907a2491249bd24d25561b2c9504935841206e2499c933250e0f1c93e493387760f4c9474931a5ea4ad480c83bd2049) (ReplayFast.packedGroup 6 0x14ec470820b0b55238613e826b1c0609fc0e080e726a6137413c851111c228c4bcb84db170a09f413f865d285227f4516863f1ab123862888cbd1ace5e5c5bf88e12f0932f6701978515a226fc243848915912b4632e95f89463323c659879b15a11e260e0815301ce4d1c0c184dd05ee0c6428c851506ea082ca44883b27d61fccb968d6f020a00b4a3385ab14421e242038a3115a22e16447978495a32b046478ad116d128c65bf828d04521fb43e197591d6242f484d83d10e1127f600786590d170cb43a9453ba9ca1a841b6c68d1b3103660e0800f01b20db45ec91a502ea171c2df8a210d1606fc29d8b8503ba4ebc51843ed849e09f4a6683ed13fa09ac13c827d04fe22bc5f58d69138a16dcbc28c9b847227b42b28c9a99631234b1549fd994627f4bc24ca39582122c6594c1d9856304e548847918392716953878304712516123872f8e5e0c62194c32905e90fb6127824704fa09ac13c827f0cb2197432983ed2bf21e846f443eda99a013c00783ed06261bc43708a3f0ef61df419687130e22185444c85b710b622bc3e4485b898e30921f6d4cd001e14641f683190a2a1e844578e530ea60cb438883a910b6107464f8c131a420d44bc245318e2236e21f6cd69001e0c641ba894505ea20ec0ec81e9138a144c42f853107d92f86615848b15211e0ea0a878315ae0f5c8a18b9d831642e2497c33b125e0ce2146c28d0bbe4b7a5bfd1b917c246425a2c507076125460c7819112a128c634391a48f07401494283d7254512b667c92de8827104c25647098f06406a18ac2f71a6a36b465889bf1b6234146d28ee50e0a20ac384881b1b5e53a418a488f911e34ec1a28d08862b0c5466f4413882628c496a456384fa3614135827904fe2d142b18e03041206fc0ba8b7f0cba26fc2a0855719812dfe65e8ca30a8232925a2ca37096e2d148c849bf973a2dfc1a983451a2d04561c68115137d361e0f08c229b0b4a8425b928a998b08246b74c35823e135c2cac7710b292dd69bf951496c72d8c5ba834916c92e765ce8c9486db50a41b64beb8fb65cb461a44ada63e4b6c25693148ac7158c2aa85590aae2f7432e8bea8ac72f9c2b28563198a19746524c3586760ce43459660930726fc2a48563186923164628982987b30f42a58c348e1334d43848db09af31c4c44c45958ef21dfc2ca4cbd8aaa152465e4d758d420abc08c81589ad335a4b964d6f83824fac77d4d698fb622926b3cd67254d32be3ed94f091c30aec47084b1245d2f8625891aa870f323c5f08cb5195e07e41c387c09acf46e415d923e946f48f415d91b2936f1de43bf87810b29234e31a88d2912726dc157467b89fe19ea3e4ccb31582121464f42578bde1b74528863104ad13ae2e08a3709d61f242468b6e835b06b40d188929acb16ec2e285c71df6266a217d3d1203210bc7c54d0f9a1e1c1a6b0c1b5281d354e6b08d53060e0be467144b5896a41726b0cd53199e0bf469c44b5896a426a6afc41f081a49fa6aec1e303de272a6acc85b08392fee55f801b003a2fea6abc62b0c5247d263bc8f5159632541808c769aa72b2c647830118e9354688c82b9244d352604289289a8b0834bea4d3f865a1d42699c59103e2002c05d802a99db16440f88085005523d647a82f9060e33b2693c94528dd34564ce84891999343e05380a113e30c949fa49cf9a4e27c464648a7810a229a054c0a9139e3ed2054c3b907a23eda051c0a901460c92685c0d710a92ed635c965a961f2ed45c7830716d11c2e3858960924f249c5878f9307a63e2a587c3d507be425a1dbc3b1076e596a572ca91163a154c5924ad180d62652164cb0f16062b945688b0505922c1a680cffb07aa496a669c9cd1fe6334c9294cfd803a02fc4f74c218d6e308267dd3f316252a3639b85ce8c7f0ea42884337866e18fa093ca8d0af90196093806499ef3b342884c458c56311266bc42d2029334e1df925c80cb02f40324ccdae4a5d24545494b9296441a65cc087080532660f489c4990f021c0f84b95993232e46438b9499730c241828d48995736643ed81c699332b2c64a830b16dd321e1838bc696fb0be45be4c7dab8e5aa263dc0a70142127a625c07d015d31162f1939f0459309634384a097ff3f9c15b8fc49737097c17148d591aa4a0a4d0c01107691c7eac5818484e309c44d08b9b068e2e2a1a7cbff069d18fe31f871e97275fac612485d823e165442e877f17264b02621c04b10392ede5db92709877087c5e04c398c0e25d2619c66502d53036606925a985f20541714c259d9a0ebcb00860f05e5308635c83b4983f307c81c83cf2025307e1ee83d125a1306e76c8fbc982f5a2c8594c1580223cc2607c94505dd303625d9106980318ec31f87fe856727bc1594bfb830216425efc4e117612f0637186d906de211c3b34bbf81be0cfa5dbcd5323652eb64f782b09753106422e4ba5a0ca062c86c49b3872e155c4d94ba1ae9a34a25cecc87069233125c8c34506a63402584c42125110d3e5848cfb069e35424fdc38713f6323a5c6c3cf1ce526c64d8912097030afc90e4a1da1d2457415f91e89363462415f922a8b8744cc2e184b91361170e8998a1d0b852d761b3871d0b0128ae5ae8a2b1cda34ea55fcabf07691c7638e826715192dfe67b834d1a9525ce25992808ce719cc4b94b5d9d66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x546c6b4884b28e230d46424c8b84fa4a82047c171011d2326464908a990b118422f866b07690c3e239830e98ff2c842388b1098e357bc1ee964a98df12bc94d4be3990a2f8c648407b98fe324c638807b19212dd654c8afb06aa2d0258bd2ef20792b465ba83188aaf155c25f45458a8a2b42091c6bd024524ce4998c8b2505119e23e846708fe2c5a627ce95031a395a60fc6f308c527f64fe8aca958f2b1c564848919852b1e2458487158d30161b982aa88eb11d457d4c03a24a0afc91643bd877a3f725fdc00907720f447034beba5164a441df900a872b0e541e783d1208d260e4c181c0971b138c53c405780ae0ab2411d591104511d623a8af89717017405f4b538e661cf44284b3188c211da568cb1f167a152c5984a03a646477476b903c93db33fc07a8d7e92e3228c40e8971020d279e105857729d9165e10581bf27d6165a4c1c10501aa06fa01ac035007e3e621c6c72326fe561208ac38d130604524f0cc8f19e60d2c602447b898e129223bc47b08ed1d963b285129203398c4cc83188373078c0ed81b88f93313c5014395a0360f7496f423998de0d141a98b8a816b0e5411c89ed016911d623a848d15e1139e4f3850109ce2d4a1cac9ed072a08e23c4c4791a5d1bce05d86f28b83016c2314437991a300c1a58cf08717106421b42578ee60e2a016c02d0f92095c37686eb04d609f44408c1f0c4e4f642e097bd188e1e244fd45c1937e13cc44785c084af197401687c90dda1b9c375827d001e036412b84e88f9300b434d802d0e7a1f243a385a515a123160c590d68f9300b434d802d0bde540c32e87470e7a091c39786c19bd257e224ec4f909c2370221bc3a90d810fb60ef85d6805b00b41acc24f069f231460f428d89c213ec5b540d9801203141ea83d31c3502064db84d6805b09f413c824f005a054c06c83ed2f0a2454146826b0a1a14242cf815501020c546514081a0465e145f58d69052e24f46ae8acb069e0d64a32856917f608e4004808103162e321acca4514420ebc1ac95a908c10d3ea33856b2c56217c30e834e87db09fc0168153049e09f418b850f2f0a408c2638ad1062a27ec2e08c9b02e6223a146c2c72cf1060644c849d08b62782016c02d03020c64378824f01b209ac13c827d04fe408c48085a10a0e1f24203843728ca15a4a6693312f0a2454bac89fb051a08a43f287ed26de1f0c660831b17d64f5c25a83ed223a01d44054cc197f608e44f680092bbe2e323e4ca4514420ed4008801d020a4fcc15785b7062a1f22480c511098e57e420384372f0a2454bac8e37051a08a43f287ed26e61f0c48081831d622c54228958d07da423a480d4cd0b0233344fd979b0fb601ac13848e18a76380a0c0c65d049e09e413e8181001257e4a3394cd01025e1448a8b8d058e062c3e4839117b919b620189008303036439c802d063224ec3a186530dc2093c135827904fe408c336862d08aa116cb148ad10b42141ca33856b03e20ed4a66801b003a4cc448a975903020a3418d82290fca4dbc9eb83ed11c132f62bc81589937054c49a417982f20aaa5c2c14903e128c64fd84f3133900b6016827d04d6093c12383130622290c5de8c1e918b0f6c1e683d9202d15e60d581a103e100b6189802d06221452016c6c506ea03645c2859f0c6214242d08129049e0b3c135827904fa09fc123883b1ad2136c46283ab075215e4016804f2662014cbc2891513f60a341148e33193500b62d0800f299a22d406b85770ada068440b8d330cbe288401685d91df60c6c48a975904521f949b787f127ae0fb480792bf1dae475a2bcc6c5025209f41358b850a12091c41d8d6909b609fc13c80d9059e0dd412788c50752003c2bc887f0bae5334b5c93312f0a2454b15828d04521f943f88c9b0916249a462c59f0c621684518866d26625e1448a828d04521f943f88c9b13f615dc0dc8a211189326ebcd97ab1dae43825c2c31306221462336c73910fe18b43364a43907628fe6b4937e916b004c45a4a31a99a06ac06b81a1020a5bb40f84a2d818223e24e2c60510fd249e5798a91068e2b9a470d2bf07ba403a3c4c4fb04e1158e047832287db0f3c1e8902a869f00241e88e1a862b5e6c1ee97aa85a303046f94113a57e103c84b40d984d609e413e827f049e0fb416881c101b2044c1899531146a14ec6cc8a3f0b8219c4447970482270b441f6960b01b209fc13e82d1268e4d4c0e083ed04f21914089820901f60c4444281bf055605d41a783150b8219c42cd8d66869f1974329934b083a28b2089c3ed049e238206cc27d05a20fb4127826b08261e245f580d92a6228d451f89bf09e6307a06cc27f04fa091c16883ed082609ac6b480d90382003c18c820901fa06fc0ba855d17b24ffc0328b150226026c51040d9a6a620ec17a877101b10b4616883ed049e09f41a7865d1eb257e21a7c9fb11010b461f6824f04d609e413e827f08261e245f58d692c560d3c18b8a35020628fc1688c9b13890d3e13e826b082635a45f5878904f209fc1a7856314860b4430e8aca8ac709f413584131ad22fac081814f1072158a1a7c239069e249c27c861d03224c6a4fec4e309fa2daa2b1c27d0f1209e42b189eb1ace4c7c27a8aca91c3546c60f47899b0a4a9a1f6c24f048e09ac13c827d04fe0bdc1f681c102a61e2418986f10dc2) (ReplayFast.packedGroup 6 0x2cc6a338b309c9309341424d2399de329a648cc911a45391669b8d3506ff1234579428b85160dfa721d5610f3e38e41b285e9001e18841968e418eaa38f62bd8e349c73197471ad4672bf138ce32e946c90b31dc442c4a2783ca289a617c73f0e6a211c6174e2d815a029c9b84e2b8e26595a70fcaef09163492482c7b10bea2412582c4cd13952c0e55e8b03160a29cc3568aee9c3b09dc1284e098e9e38247084e13af860c62708c9170e9d3826387870d0ba130c601c95751ef9293637695028c333ac4a52861886d30da461846cba2ee1b2c8de488da73254d4a784853846637d410e8a4c86072234429882906052df6b5b82ef0d0a0b8a5b5cb7d16d5381e00487af1d0510a621492ce9b0b0bfc1828c728eb317a43ac49d58ee62752215d5571b0910a6214969525a510a62158429216919ee2b6952489ff1e1c1738898893b19ec27f849c9a9303f407d821f005615746a44e058af607022e0d5850b82090a02cd03300b23e421b4c36921352576384895d095906560fb80930329325660d8e051f812dbe805928b07ae4aaa100c20116de07fc64a4a3d9c0e546451e4e07a22242140c6929c9af31e7c3a88d7912391106220843f0ead1aae2dd85bf0d552d96305977a861b2d941ee830c96cb4bdc1e29046840308041038b649c0b0f248cc4803a36a0f2c8cb44cb8d72569206ec4cb01b90cde40183370f0d17f603b8075240d08ee2fe823a970b067c5c241279a32049a3a8c7730ef61d42500c24f02b90c8650083208a6713e42994de783c65c44bf9429f8bc60a7a6f2c7131bc71e843a84ddf8df6347c34f47678ece1cd43ff4ddd8c5a0ed26ecc3d507a63f023a2c7450f4937362dd93649b9702a468d8bff056e37261e8922e8da718743694907920e4e320f3c73f0e6a079a4c8d243237e0afc8a64161932205824b9c4bd12e5371610e80630055258e0078962983330641574dc3a4aa17248804dc186363ca26ddcecd0a36143a3d8c5bb0f6136e63ef8dc89b6326dc26d4daf9f8a0aec7f34d9d869e555c2744b81970245e26cbc2510e46408a677c2f9060e33ba6c9cd931fca0f3c7ed4d9387ba0f449164d91992e16262c48c789b174b741ee901898335b244724b27943e30645934b17831a440a1e3c3c7162d26e62e385bf0c4a26e26c2c72304a10f1e72d83c707be409a60dcc1b07be0f1c7db4d7f878e0f7c80e80591f1912a69cc871d131612a25d0c77d0ea12e460f889ef011127e63b089f896132e445d049d193a22c22602c41f1f29276e4ed901896132c2484440b7a9c602da3c4c6710d420e2a23ac4752c5a12343c448e5980a23926aecdb10a9e36926acc19f01fd3476af28b4c988312cc92843418ede041c06a834087db1cf439986530bde266c693868507d930de0ef8242976b2ed44474a958a962a523e3cc371856152c62040c384061f1c0614cf581f60e024e0cbe5273912b62569326822727040894caba4ee4a9c16091b8987b445486590e71f3e413c2ef83e6945728ac8894c07980e0d2c67a4a2ba2fa0afc910427184e228ac27b8d1c976b26fc27b823893cb2eac5d9847914ed156e08188a328f25b9a2a1c5430ab636aa2a4c5550a9215846e64925924a29fa4ecc2c124b526cea828b748c9f193c65545c389ba170a044c08913c920663b7881892a71e8c5da48fb844223ea090c685024123c611088f09167010c45945b5801e16d240cc77b13b11af640c89b31879174e35e93fe83db07b42e989529aa32dd49fc933c9a772dd4350933c8ac707840f4856291df00e44774d2f8aba06fa5dfc2af177e0ab268bd34524b5342664c82f0902f234c0958816990f0abc15680df27d91c9e3d0856b0e4d234e4698c87102d33fe18897d499f33bec350811d11090e061198df5070133ce3798476991b32a4646834919012dd66798b7523020b0c86d4cf3a49a242e4859176936f1dc44db4cf1ac7e120c2a84c91ae4e5cba102c2052d2d258e4b1833e96eb0b1416091188e131c248214b459aa249320bbc2af02ee0ab2521c2491d9928fe024881c93eb28fc9c649c9847e0942497cc9706162dc2425c9ef05550e2e95089f523650c3e016827f04fa0c3c6608433087a2724143430f909609ac13e8017005a17c46608433087a197418787a31f0216ac1d1824f0a0e076c0088015190a2d141c580b512590e2e3d185ab03ae24bc19f877b0d1a258c760858e861f330432e802d087a10cc425826b04fa17c4127838b1bd25a841d1876f0a12004464880b5199a0cfc0f18c85061d0e2e01685f104fa09ac4258cc1087a1974521824f0a2a0c641238c911076197400b80b5199a0a942f6838b061f2ccc2458473061e0d44698430f861e2a3c2388b7490235d3c4088aed068e2a72521c5a70b4a075c3b7833f063202d41238a43177a4a82661c02d198210f4219827f1391274e61a89d2998351b401647c98f922b2a5accbcd16b20d545cb4cafa35612bc86d4c9b83de1e142304c91a5560f748054c8b83b6357261ac3d907b6401a425c84b005a17c413e827904d60e7421e865d0746012c14383131a2a2b1c2db92a7195e1514245848929b1212e01685f104fe09f413c826b073a10cc21e865d0caa0e8c02582870022212c28c83111a2a2b1c2db92a7195e23242a2484b84d609e413e8017162a34545638c8b0b6e)) (q (ReplayFast.packedGroup 6 0x18c41718685115918de0a9809f0206519c72f44b7ab0a267a22ccd1724ed0aa6154833886b7529c4ea836e81b31dc43bc877f06b5020e04180d9083700241e88e2681b31ddc0ee80d908b2054c20d85ab036610fc63e441b81b2106c22c81530a3111663bb81dd0b5a031420d877d03ca1e0402183a32a360e7c24e85bf086a10fcb3e441b8086036418b8103015a0e7a06ccdf50466396470e408384ee020c06c86eb2ac1036604195712ae60362041c0832ae637d411982512aa617a437486250c0e2fea041d5731bea08cc3c281ef083606cc60a825101062fec23081868837106c20381dd0eee110e2d595f8883755cc00480911bea08cc703825117f617a430386250dd203141ea84b71c2d0cfeacb8262864b13ecb6242a986e6075c0f18173147d09ce11f8d26837b012479485f51eee4d74011950282b717bc5a94023841206f4011831702b6082400b835f1ada476c0538324837b0c5c0de425d88364e5403b8e9e837b06f4011934f06be23820dec209004603f412e8127802e125a011c17306e6005c286850b004606f407d80fd12521bcc13981b5024e193c252947b0afa1e7c9f78d4900b6146c60c4273802e06f407d817306e624a407e86f304120d7c9f583810a360aa4139877b2d921a8419e42a98ede09a419f427386be23941348e02837b008c285850d02e6082400b835f1ada476c0de8127014e129419288850552193ca3d857d0e264fbc139891d0dda2342154c01704120d7c8ed8d6d014e0c94442850b02e606f4011850d024e129437982a908b218dc221857c8c6f05cc3cf85730e265f643dd44598ee61dec33584591dee126c2da40238412005c01186371002028c6b6463780460d7ca75402382e60dcc10480170296054c07d80fd12521bcc3f581b30c6e3524453805b04be09ac01188079c16396412846378fd606cc0b983731252005c1af815304123664701853b0a3622e41c48087131e245cab9863708911fae10494ec8f9b2d54a1947bb991611723d3c0d51ab11e5633a91728eeb2dd4565417b82f64fb23afc6e10a2919f63b882e711c910de21b867d17ea0d145ee467d868e0d4464045958ba2245a269c59509a5190e0a8814b189518362f995168b67326432182f28a83181c268c5e92b75084e109924107ba3f9a240c27d2679084e7f38dc91cb243d426891c70902459c10992371fce01441e8922f0bd615049bb90750182103c07445418bd648dc2a0951720e9150620384d1238e01442409167018203a2109cfe70426101c87a848122ce0f4491785eb265e10cc2189075248648fc06085e32e0d084e7f383d11d4a48ba074c383007a084c03b88e90f761ef43e187a70f6a1fb407444d1849249047f383cb24660a9e1538722897f1aec52e44a18f6e01b2240c24d24823f9c1eb8e0b245d107eb2e87690fce16ccad7437586ea411c80d83d320790dd61ba83d507ae4c8a1bad2df07be4b521aec8a510750d6e3c385cf297e070a100c0cd1662390c4d741c5815a38d20b4d6f9220d033671c8e4306ca03345b0879f10e203345b08b830f3e519c3678e3906ca05a438787550af607144078d85091a29ca0e2c0cd1706519c24086ce82d305a439a8e3916620514a3380cd16c21a4c72183650d2a003c0e18d1f05c62e0c59890230d9e18fc9dc4169819a2d841b28e390f3e3902066d46702d214647218365001e1e7c35d86f70d2a033439a832d047e06b635d8c7b26a60e62066ce430f3e1aec37b86930d2a38e4ba8837506ca003c3aa87870af61064bdb80cd0c1a4fbc0e280cb1ea200740d682450509071617481c5014e02844c241c5801e342414280491435033635d8c7b0732386450d9487019905a67218d2d28ce2e54113816909ea1dd20b4d467172a05a40568cf082d307149bf820102d2089c5988e4306b604147bb94ef047e56844b5435b9c722cc41b28e05083e1542100cb311c8600441178251047e25aa0e2ce3916620d940e28013014e08bc142820106b65cb42b98429089e15421adcd19271a098c2e691a4840308bc0538b31009d07161138e3906ca55540e2835b040227a445280e31ad2129412e8ecd1b8a538a1adcb311c8650741ad93228403080456541c584620d7425f84a1094600840e244bf8ae64ea4268869c86bb0d944fa938d04da28e4b96435b8ae65cb49c697d08403187449741699c722cc4721836525a24b4c941835b02d2555489082c304010d6e5988365250638e49698e4325a208bc8c482c104032b2c33a892e82d34dfc2c98e43166238e4969978306ca4a0c1139467172a060c100816927fa15041608cbf192632dc5b687cd1595089e587822713e627da113cacb0616323a100d2c525062e54390816923120b04113820115961fb43f587950f96209c25f835d007a032418580f282d34a0c167872104620d6cad088b51eee05a44c2869d10b10d6e96291210a7a0b0c34e835b0d0a48aa1adc67d100e20941ad831d1c29107e20f875e966338cc5988e510be638b2728ce5b166217cc1b2800f1c0a07040dc940126e20a1400995d71cc20d947028e509cc317cc23084192e021a1468c4e5baae62cc6a6f8df716612e863ab857926922e82598c3650ea2396ca6f9401050a06e43ab95d71661396ea6f94849c87390ca6f8e349a7f003c3cf86210c4634fa728d46708ed) (q (ReplayFast.packedGroup 6 0x1b2c8d94019ab4e0c3a004cdf50466006403382511c160022033c24b030e019c0f295cf001255cc2f9801906e6545c41f8e1b2a1637bc6fd8deb080e177c15f822d0fda1f0c03a8df92b22099c0624075801255cc6f7837300ea3ac44058183031a37fc0c48e1680cf0794ae7806681e70a14a5f826280cf00242f99517107e0f7420380331bea0024ab98019042a0dcc7398ee11c960afc06382250fca1fb43e587c303de3da40c68eb101e6019c76495911e7d07be00c8009087a10c47b9831f1e7d0796713801907ba3de20eec97b2bcd061e00c8e9707ba37ca00ccb6d0012061c22980190eee07946f58e2103ba10c47068911063d079600c800905a207945b680090bd61e140f78461078a269c71f41e5830e07942f1801916da088c2299331001217ac3c281ef2cba077407c8431078a0e8c23089971e6507963bb8b6d0012393c4d281e48eef0064aae800883cb37d40c380510032114c00480c103ba10f42188e7701d23d0a0eecea5001100660048ea516da077422981e503761ddc2d581870446005c00485eb0efa0dcc3c281ef162a118c230980107e2181cac8843300320d9c14244539cb20022168c4311d49061e0048e0b030e2db4004837303ba07947178e9905a209f47438e331022289c9c581be830f2db400485eb1bea08543c281ef1cb2382c1d188bd1cae4cc47178df3002211847478e9100a2061c1c184531d190e0e1c1807726a122f61b9959116da00242f58df503ba079470593651d4a38bc1688df31d02395c99884070862014474881bb189e22f44734b6da9a20022488cdef058a093c6fe41f583ea5ce468e46d5831a18622f2c4310da900ee2f2803b045210b43f4887716da3ab2004c0091726565470d441b8c560a7a062cdf31bfe37bc706818b1861002620d85e900120f345fd891101892e4e1e8800896db10b472a47178e2e1c4c3f04b378d0a1f824dbc9b7138d064659b911720b606448a24b63831a41025a9d289087e4a9259bcb37031e062c85d4b37a11206349524b0f961e063c0c69086961f2e74951451d8a3a5e94259930e961307e474d440baf120f742054ad1884e192a18ec31d052928ce2188a3294932b9454e854d166d28061ee971493ef2b2c4fad7bd158d24ee18989df127527cea0795a493bb0b8c19686310ea922ce21388b28dab14949b88013002a1b52459c407107e42fa200c0870de610022b9c5732e59131608f807d0989020e04188b282f7003c0bd467d8c765eca2a1c5550a8518a63d0862881bf1dfc33e40cd85ee0332044c0df011120663be8818840b081c1024901aaca24024e2c3571491270e26e8ad0936717a45e041218bd204824d5d6b71a110ede0c383b6933f087c676498186e6270a4b7d7772079172e2e58d648e3f181c38f48e98bd230ea3f3cb0919191ea62ba930280330064b8f466b9726538a314c7112e55187e3d186fd14c626022fdc00f041234ba2d7c04b26b50f0ebf783c683eb07d40fb81f914e10b6616c83c31355159e85e80cf096642ba273d1b921b612cc8d5440f89ae135430783b288173eac1e78fa087d319d44ee40978cd611840ed896f2f7607a40ac81e308ba0ea41d686071b3a025c1ed83d920563f047d583e91c623e4c2078567087a06ec81f818d09cd0fa601e866b08ba181c1ed83d920560eb41d48d9d08c2076cbdd85bb08a24114afc85e307b20f6c0398f93270602b413d903f09ce063c4e940738c521034763807326e6122c9c840978cd61174303962f075a0ea46ce896f08a2267c01e89b30bf616bcbbf85df2f0240e4aae8e312636305c205818d00ee030404b83e88bf719ac22e8607136658bc01e83ad0752367436484510bf616ec11487e50fda1fa43f393730f8621dc3d4861f182e4ddc71884072f02563476782692411187e20788e90916030430f903892df19ac23081db03d2056422e83a9075a181c2e285bb177a36744b785ad0b4e1e84b8597812efe4e0c998962f0452305c07c89b3a0520f7497e499f9f4e0f7489e496f8cd611741d683a908c2076c0f48159133e184c3078c9b136609ec13e95f90896253c3a28787063225bc1b38571157d26ce335845d075211840ed81e902b22ef43d8838b158d267e335845d0c0e184c128496b9a6e122c57948eb93662b1a456c8ad0f361e446c148ad9a4a1e346944827889257e23d5cd231a491616653848b15791476bd2931e819f033c2c29128819f3ebc06783db2281033e067824d1f5e1eac28e843520ba030421891470866101c86d88eb1d5a0004874819104ce446228ec0cf0bd625ac89789a708a2181cb1488ad220e209c7d79131133e23b44e2905d005e03044f9851d04fa2dd44b049f3849a033a4e2d4d1019d267e12480ce92d70f147d748ad849e033a413c0cf049e033c4138faf1cf62344a0288ad041a142461c83c5225d22b60678faf104e50fc023905d01821eac00885eb162a60042858c852aae10cc21883ef08c6451cadb8544904f280406747ab9d4a033a28ec0732299105e28e84170f552096a5293928b0b0f447d74179856e084a02bc5850b0210c49cc805728f605e23f5d2e720620f2c985405980b24c441e592e88f77179cb7a8625138a29123c0c23916c51bae0f1934b1909190e041939d008606cc3218be48c9f17bc0318613076a1334ac3821d0dca) (ReplayFast.packedGroup 6 0x19743a795b711ee1c4c42a94bb03b208fca9343e39f5a2d8c7ca4377831231fa14fc069002e15d43d0865d0f5209d43a788f713be0a7c30383771cb25b421bbc7a9053e093c2ba87a100d2005c32e88f70c0e1d3c4ef940f04ea519c1bb810323360f8a1bbc5d92a650a7e2ba87a10cba1d3c38787a904f6099ca07827500d2519c2038721053e0ddc20d83190dea176626e83e28837005c4958b611596176446b841b209a41bc83e907f007a1874622441b883649d40c691048bb32a1c2458be88837235ca2a862b13750dde0349364853f15d43d0865d0e9e1ea44ef827528ce040c6384069a8ce15d43d084070b7e17ac32b85f30bee1d3ca078713118a0a7c15680692a5e0ddc18c86f509ba31c41f1cc8f158232cc5b483e318e90dde3a78713055a1d5c13d82670e4238445b08ca3143a239c5f040698be6195c14f85eb118a17dc2ec83772a5e15d43ab827b04ce1e84adb85d528ce101c20d82f706321f749988a2709ce159c5688229019e1f944c988f92bba34f415f80c700d201aca7f88fd042d106e3908e1116c249ec8f990810fa6186420d88d686ef15d42f986570b7e1e843a78713053e0ab43ab827b04ce17ac46295b70baa17dc2ec84070e420ddc708952f16c2457c8f29219242a43ac83880390da90dde13d826728ce15d43d0952f080e0c643ee8a2709ce159c56880c111f23ab4871429f8cae15d42f9875704f6099c2f587a10e9e23143898343281e17542fb85d928ce101c14f82f70626091c188872f051e22941bb84e70ace2b441ee80c11d5a483a1bbc1f50e261c0435997cd06ee20ac40d832b0916341a195d3a50656059461346b38e262b6457986b315cd1cbe17a872f2e812b469e780ce853f195c2ba85f30eae09ec13385eb118a17dc3d086570aea38443a78713281e1764a3384070e423514a5d81d905e22294568829f162e3e1c1ee907c962f2f8458b8ff5031a3e7258bc3dd17c22c5c939429f89ce49ec7fd856707ba0a7c31591f095a34cc4113963f09ce159c24580c1045234f43f48fad10ee2b4228ec51d019d2316a33952f0205131683188c522fd002600484c49277002449d49dd80122772159c0090565036600480d892cf00244b348978012225a1adc00906b5056e004815a8f7700243dd48a78012229a482c00912092d2e0048c2e960b002458244d38012134a58ec0091af113fe00484fe963700246ee4b0180123522577c00917092afe0048c4281bb002406e49b5801226d251fc009147d0cde0048336951b002465e476780121d9a425c009109529960048b9091a7002446948178012205a42dc00910b5060600481808af300242bc4971801225c252fc0091a15292e0048a8c944f0024612499f8012267a4f7c0091a6527b60048abe93af00245a5485d801221724d9c0091365272e0048bac934f002461c48e9801223a24d2c0091801265e0048a5e930f00244f7497d8012292a2c5c0090b1518e6004863892f700244e549038012240a4a7c009129d25d6004897492d700244be4929801224a24a4c009129125060048940921b002448649098012242245cc0091171002e004800a8b2300242c8462d801218b22e7c0090b9d226600488988c63002431847f780121fda43fc00910fd21be004886e90cf002443348618012218242fc00910bd2156004885490a30024428407d801201f2423c009108d2116004884490430024410481d80122072439c00910e52056004881486df00241b747ff80121ffa3f9c0090fe51e1e004878683e300240f847098e1213ec2778d9e8e132f7c5dc44ad895a0f743844943a48a491c1ea8fe88d7b45ec941956725310e5e35e9521072e523c6d54911acd225a408b841b12611a1e00496c90d0d23fe15b82c521e5239e4a188d70c560a7c84048d5801229940108cfc917b002445382629087321c8c348118492146a3e5c0092b4202fc4b347859b261df615e80ce8eef054c1a746cb9afa336c4f68ca48cf307dc0fc8aee8c7b2d9c17c8b788a3f361440744c18012082447f44bb891611c45804499830612645cf898716cd126607580ed193d0c9e10b8326892b005415189848927002431e4453844e51e46a9421d8bde0874342975505c61ccc39e81de87772f3c62443738976033a1b8c2bb272d08b69ae8cc51eed085646a821507920eec7fe4215a4fa0f547ff400386e64454116910929a2413c7cf83712196085488b965d0fda1f0c10a91172736439c1b890cb0bc600e407c910d084e0304001812f0fca210c116910906e644542f583db22220f148858607280e19e4ae28373222a08b488495572ab21304887849509321534752843122250dce1ee8f9e86e308b4705910885a300244eb4215842a445413c826b04fe0b442f8849318790b461e79108845b0f447cf42159f3e085406742259c66074a10ac21500121ba40ad8758842b0f6c88841ef80964fe20f2c2c1056a0b0c863418988e6122c6c44187830e2c842388188830f5ef4a97809b091611cc5f08d891b6a36ccae9878b1b4e154c381896b030e0d547124189aa5e026c5488b11164a574c5728b1d02ce1c0c0c48b1b0a12047c60881870ee220c426b88290a3d06265908aa90cca0dc4a978b252f7a2c8c3c5809b152200c4354886b105651a45794187a8d225aa062c3eb0d5d01d61b08de480cf)))) (q (q (ReplayFast.packedGroup 6 0x5c042d8878680bb071400786930d2a1e7c43581b3033a529c4ea8e43040202846ef8cf512520e2402e83e290d707140078d0f040107161258317001e519c0e2828512fa098c45a81c11c0a1cd4424c941093611da018c03110d92006018886a8fcf1d0439b87868fa323ec4c2476b8f3e382231ccd6110b1130607e84c0837b01243e88107004218e4ab9821b037a076c0f1824d04ca0ce44b8876b0a1614343f38b55016a25d401447e78936173c39a87110e1e510c22595f88ed7086c34d94bf0fce1dac48247e78f421cfc3e9c44f2bf11f4631c821b009203ec3b6c6f300de2c5231cc6370bea040c1f582010dd21b9434f88472ae618e43b5c45b20450fae34d94670a31020e0a4814f01050a7618988e482b717a442382e2815f02bc3a4815b001e0faa057c29d148a02ba0adc15b0e661ffa057c3eb0bd2213405782e28dd7142c08146c7921a03f43794363914601bcad0422d9e521a149ae822d1eee0d8c011869a8c672c6c26687868a0715b40ba841d841606ea200c2c71ebd02be31987fe80fb02bc0a4814f00f90ffe28387a304b10f26280876c875f20044e5405f80be08f453241c79ff2109c7c341b7ac4246420ccc00318de4a8206ec3b508ae21ca04dc88f191e320c1a48cb480df06dc1e4850d075e57440cc820919fe026ca338ea50eb203740c18017038e093c96b824d2c06013c4f8806f12ae02a46e588ee838f06dc1e4850d075e026ca33828302023a943ac8ae8836f0ebc0cc8209036e078496b41b781360ffc1e4850d075e0a0c9d5946701ba066410481c7036e1434ae8850919fe1b1c7528759049e09344688b7508be29543e843ff83320ffa1d7c199075e0ffe2b6828104f636521d7c0dd0792142404d82c885bf143434d42c9a046068c0d2d37d073d068e81180712c0d03761e4809b0412142406e89750b760e744d3850d28ce1a5c1ca40dd8332078410483c901ba167c28494670ada05cc4f68157013600441cf82c91bce068c0d2802d05bb092c14242c98fa60ebc4228173279903761e485090136082406e82c905ba36dc1cf839d03c605c40ba80110b7a100c64242c983320f24284850d28ce026c104814d059206ec6ca841d03c6217c99b869b115d0b261e482090b561dcc3b885090e460664286946701360b2400e859100ba05cc0ba885f07fe11849a585cd1cc60b7c457895b08fe4cda1ffc3c90592017428482090b2205d442f8173003a16ac3b8872303321434a3383af0b8e1a5c16f88af0312256a164c3c90a12026c1d883b50b8a1bac0e3c2090332140a06ec2090b561dbc0cc83c90a12026c0ab88d1280a046cb148b392c0217142e38c8501ba14e49d541998792142428684dd28ce026c104814b02a603f46fb869b033206840ce817302e2067c0ba81c70e4616ac20e87710fce127c46482c8838f0f240cc819f02ea05cc0ce81a1013637dc0a59467041210743b5419981360f246fb80fd01f6054c284850d28ce082400b89290de610042b681b50366167c3e981c703320e2458080871b321dac424925883331f4c34d801b11720ffc4629259072a2fac68d885103320b0452948c58f761fae13c8250838f0f240a98401036603ec07e801712521bcc04d8df728ce143428482090ef215b40e387eb10931eec81147eba4b21f423b5c7e71241100610483c90a1210042e28975013614346fb82832045107633988d30839100600b809b0792142407d80fd12521bcca33850d0d3637dc0a9820908021dac2d587710fa210740d8827719ea31ec69d8a548fa31a6c1ca89a70492346ca3784bb0f551dae1e482090a12171c4ba809b079237dc28695d12045174e82183cb25e51056104801723b61daa207c0cf042612bc15f91aa87930f2410485a6879315b41e4811f081e174a1e4c7eb01360f246fb87d1109210523e8c09b079237dc10488c502bd1f1618b869a87931fac104856d0f8a026c3e893db02363674a42839f073a20fc75280710b7625d46bf92eb079240d23f5c09b04121fac0d08df711ae269c1a748d781361fac6fb84e88fd708242b687c501364f6c3f588c50fa11fae1ce8ea500e216ec4ba87ea918b046c6ce48498412005c0a480fb01fa06842bc86f30fa716441d847c597b251c442f45d389b2388c2e98848881f047c00b82090fa22a3407d80fd0342017437989ef081e171c9ff47a98ac25c3a3ccc65d19811cbe2e893e28caf31742458aa88c2b2ec43e28c2889b7136c5bd82f916d1136e18282ff18e90a7e1a589fe80d32fcc14f956300d10426695847915e501a614f8069002e15d43d084db0d26545c70583a30026005430a89532b822fcc06c86570b1616ac0eb81db0212101424d8a230b9e243c12846578cba1e6230ac29f09b61bb45f945fd8bc6514411445b18e1e1cdca5143e3a94e18544ee4237a66217f411b82290fca1fb43f887c3013a0f8c76b865721bd08de2d885df22b6468486c91a9046e46da26dc29f00d21b5c32e80170aea1e842d28de90b5603640ec869d108e1834a4985150896004426d97fd2bfd1b5643b8ece853f0a7c03483a3002a545ca33952f0aea1e8436a865d0baa56dc3fb46d58206159c56880c10d6723e4067429faa5e0a7a32bd1df031a41aa30cc011190917668bb80cf057e084a20dc5e322ed0a7e03480170aea1e8414f83a3002a) (q (ReplayFast.packedGroup 6 0x203c28f863c95b3282c0814aa9af7a0a840814a9581fa0d9a275d7bd09d5248e3d18922951f3bec0bc4a8d8a0e25da52fc5072a6125b63bc896d14be0bc2532cc0d01d1294e0a4814f03e12926623810289d7519408141d58f3e07543c34447888e112432e8580833b06742754a1d8b76171c35b8dde936718844d948e98932000a029c013003622d4029489191d249da402c2c7057e3fa44ff8fd6811754dc04581f0825756e44cb8cb9025607c2088c11100491a1e34384a6897712ec6ad847316150c8e3c888051c9900ae191802b0de60eac4488464942b0594a73493796ea2b1a20fc5e3083d1b5e2f986d68eeb24dc37d8774901320245f988470fc128160019169058a0ae48b049ff8d0a088434f44d18dd23a9426886070c0a1a5c034979093e3181cb14473d8e661cf24f7c1c1282a09ba408c11d2c051d360a989568cc309e433081250e9a1d1c4088b751706122c4b048118cc20334081412590220494330865d0aa2273623f963e824b1d1c25f86bb04920494aae89bb9d9a268eaab829a90231d1c4d18811097d268e32e86590f7609cc3a6800f0ca6349c11e89a3271657e4be5802693473514afc49959706264e24386ce9213040caee88e68e8708141c98c088cc31d0c39c86611326179c42846618cc2264a33bc48b090e29f458f80ed152d198632e89091c86198430b86452bf25ef408181f511ce577433b8978921355743a18739102a179c3a6800f10fe219c48486b901d218d438f89cc932755744d748e982f246e237fc7710ef21dfc6cc885485330b0c06740e981d23fca112d7bd1629087e05795d10d262882074c0e9274249b4a6883d124a503a610f93a124da09248e580e907a20894929421f932645bc83d802f274249b437f926f0bc6597421383e701f20f148f6926524ba087c320860705c6189414c845511d249c2074d07b132645bc1e89253018201449328a0501d2239cab9927093274e84126926c8b93370c2e48c4092fb11640bc8b7e92e70c1c659403f8a0e0a8201ac041006900f601f803d2c3d257e5b0831911cd256e3cb87911bad255e06b94c8926b3a94486883f06190386070969e86db0aac1b682ae885b10b498b492b858e033a48cc03d058e4db2486c39f00220e742dd83b5098e3a94038883f262e0f7481b48fd8f421d1c2d248f795ca29242b28a9488d712142358a8e8a4b17acb7e94630c490b26164902303460e7c1ce85250a5200542df969291df112492c826e87ef0fdc9c948e79f3a0f7488183db078a43fc87d860709a2033a39ec73d0f0d09ce00b85bb0b8a09ca317c62f081a0fa246ed4cd0b6d235e36c858b02b511de23b83b71ff511de7d896091f310a6e14d847691a716ac288476b802e1daa464ce39294d231639a873f0f0d229e3cf805d04b1225e4c793e28f67118405e87b2911f13ec7d3486d8f2e14144ca486b894a3b349cc48499252225a3a4c7a128fd14bea1e804b0d0a4d742bd87e083cf079c29746c5876e46e2360ccf70a7519b661b82508b273adc6b545739bb2257a27fc7790d722c6a03ec04300fa31f2259c0332ee111de95b83c5203510b625980ce87f72b7c2448c76876f0b14067405f80b6017a175c42d0f5d08de07583510005088611082370d2a15cc34286bb06c20ac406d8313073209246ef42378ae61d241fd823704421a143a087372a0617a41b082b1003a0b9658d89bc846f1b143f3822129c64dfc452874b0d0a038c253944b08aa1cdc3a0894900364bc43a4869d0be64f22110c57304420c443a083610e6e088427f86610e9636f43a48685056211dc010857305ce265c17283fb04f6099c13a801d114a3ca41ad82cf06861c8412790230ce62524228933719a24cc486882290fd221dc3f2937303ea19ccbac840b1c3e2854ac68d3d215208dcb8a42218e9209ec1fd8361114a1a14158847704ea1d2c339866d0b26261c1ad820f003a15cc3a082212ac6094417587e7135e154424d83b7034519b63a4874b08ee1d04360459386c23ca42b981db2faa1d043a581db0b561a141b082b1003a00841108593017e126c28c45938e821d2c0ed85ab0ae61cdc40f89a30fcd15ce1b08ea888ef0fec13d874b089d0fee13d874b0d0a08842f9836105620ab46de801500421a749af844b0e821cdc40f849b11b90d6e1b2835b07f61a141588021114a164c79485bd28ce38f44ea81c1123202b433643fba7de05cc23b857306221fd41fd45738ae60d6c2f985e928ce0174289834e8ae721241ad857328ce4fbc2f982690fa5212623b805d0632519c28c937e8e0f25cc001447782e64fbc1ad85f50bd2080434283fb19f203f404288fb00b609421fdc26912690d6e02e950284c3102c48a82c72f09017671c836500b90716008801b024e56820cec0990d9e0c1426d84df16d5023e00995ec80bb1e7c02e8e2b0af61c4c007946710920174011820080bb071402e808f0e0e0802047c05d038a1e7c9d6800f0d261a54a33819d049a01245988201048a023c4ea875506b617ec1f1870f0036510c1d6844d08ed023e0e2819d040208241328049049a0174007869528ce15ec0d082611a3e125c50c8527011e0fec23b4261837a24a20cec05d038a003c34a8201050a082407e819d0db6149c1308126833b0714100820900ba0a14721879f0d261a546ef814b114e) (ReplayFast.packedGroup 6 0x20a070c2f727d64d1c0df82dd02e203845d0824b01e503860ba809502e21a6c13185bd0b9a0e84070888308261b2c64f8d210b26358a093c11f0046082409394ed015a112cac882dc824f330c011411f804603ec07e8833002e1db2050c58905e5017e2e993268047082405081270046287467280fb01fa01bc9ea93b312ea017a011c0a1036a008c9b387eb023e09f413c81c48047008c104801701f603f43b6886e80bf005c60f8b14804702840da802300be382c1ca405f81424cf4128805f04b50716014966905824982011c127004608240a580a1038a07ac45e80fb0a165704ab986e501fa01bc12d82772fba06f44238681125215e4b0681712bee3744afc425b8142094467a8284838b005c02e8a5d15e618e20dac9f5024d057e64b83491911017e104805f1601049e050806f024e047c1288e0b02be06c6287834e82bf0284093811f04a2382c4d78127023e3b3403783fa823f1c8c08f815e824f049c34d80a100de06c428783c6836306d49b285bd0b7637dc07e8841014206c4128820919ea0714410819f02e205cca5141c5823e03ec00b823d120e0e249c0857107e906d6050902283630284705902282bf03ec07e801700c65fac37984c0824f049c9a780fb01fa01bc00b8dbb0a1e08f42ae8b010d8e4fbc12d412781f603f40378017024e143c0af81b10d8e2c520d8c50f002e15740328b1482bf01bc287958502be06840cf817511925e44aa684970ead057eac2814b0412005c49488b910420e242dd85c50b8e021c6d8946127fd049e050806f041207149d9849d024e10ac80f41279c160d3a050c0fb01fa01bc00b80a10de62c52050c1b11c86057c07e806f041224a45298873024e07144d380a10bf62c541f9845f07f215f20d8c27d036206d407e943f00de1f4a0afc1e102e6067c0378209049e0924126815f1b76558c47544978412005c07e8171092e05d49b380fb01c2128c2e3850b098e2134811451d88264d9c28e495b82f249c240ac5bf102918f6467863c92230d2c50a41cf86ae073a485c11b02ad21a63bc886882d30a640b449058532242a259c79b12b50d6e71c835a80830104259449580421252139c31104e5156e3bf855a91d3060c4e2421b8436241243fc5e9169521a63b88b0490a71e7c708484389ba32523b3c767297915ce2b9893e9067053c57745d9819e084c15c85d88b1f09f45ba44bd8b1e142c1d844b1897a450c89284b1226912f696484bd1be120562e686851335203e0ec81e913951f36840817920cd1ee689b867522690a2e3ce941910d220cc2cc828a8f5751a41aa94b503a1159e2b3826e8deb2e9c2458a728acf040c474442dac9e51a2099c13311cd0166afc86f5107e24342838ea5122e0b2437a8507073e00541ce85bf27e63a9441f87a30dee1aec48b86af00e21434a4294011bee2434a36971f0f5601643dc8b67193e32a42b38ad10aca10b40358a2e8f732394b4047aba326469c1e58fba8deb3a9441f86fa89ff13fc37a46ef9c021ee450d46d58be6293234bc6d50fd10cfe4298a5c83972b6c2438adc819b072c07e833f019a122c46786970dde1c9e2438af88ddf0c1435fc48714f903360668afb119e19f62448d46819b033433e83050d2f233c563467d94fe2f345b88bb303fa1e441a98aeb106221944678bc509e659d219fc0fd067e160eb1d8a4f16e20c1c5e5433f81fa0cde245963e860312345ca41cb85ee0cdc19f8249060203f4b1f8b610aa2089c76684852c76293c5b88bcb03962eea0fec20303fa2e5a180c583067e092417b8103060251bc2c4d41b0d7e3bea180c33715be0c0433e82fd8b120bf233ec67d060e0be42428cdc86032b7c5658d91060219f624289ce86030c042428c728b6b1214b154583867e092419b804b0086004c2da827d06c219f414195d10d421c742c1840311061a5a33ec69b05ee00444dd45b5867e0cdc17b804b008608bc33e81030b6a1bbc13589d08ddf0a143938a452ba209cc42145b58cfa0cfc124833705ee1bbca3782730ee21de43bf86bf05a216d423f8ccc8e4f213414246ef95be1bbc24282fd99aa325c17e8d4c8ddf12142c4ccef0b1119f619b833f04920bdc02580112ac219f434b8ecd2aae2faa34bc7ab09162b7a33ec4c30cfa1e84afc467daba255842618713102a16d219fc2f7009608bc0088251067e08fcafc867d198e009a33ec67d066e154233ed5f90d2e08bc33e4697866e273233ec2f70096004466386118856408a19fd5f905ee08bc1288011048618442e295852dce0cdc0258043002a004c34b833f0dde528c33e873d10fe1e8439387f712ba354a377c5c50096010c009827d0f621bbc3148721129e100c44189108ddf2a545b046978486561433e87a10e2630da33ec6972be50cde17b822f00220cdc33e825104861bbcafc87a30f991bbe008822f04a2090c35b85c52dce010c009879f14ba1cf43f38c370e26528a33ed5f9101e143436f86ef066e012c02180130206147c06694c113ae265c92c4337901e0bdc021822f0026004435d8b170492188c37788ed1d9a146c70c81d903d214442d5943b02060334a6089d7132e0a14642867d066d2c5e40782f7045e094411f95f90a0e012c00880268b2f099c2cb4b0b83f2080c5434af38ca619642934ae5af7a57e2407d5f9188e18f6bde81028a3f))) (q (ReplayFast.packedGroup 6 0x5c127956305061894ae896ad0eb2181c50c887f0e92005c5118b148693228c2154347aae613a219ec699016a1a0419e433f8e7e1a6a193c5c911cd0b5e10181f9153100f601e90cc85ab3e8415f8fda831b063441f82d6831b0b5c19382d5031a003c225418d85ae55cc47383271f0e0b547fa818d067e03a42cd84b907823fb42238f8130310cfe2f486e92926134400a8eab19ce2cc403483ef11c50c9ea6882d6861f3f2c1328fb085b737047eb42d79fd60f341dc80e90a823fb216acf870bd60b54aae95731ff23a9470588e708623ec47f78805063d0b562f58f871d4a10f42188ff91fde4d947058fb108ee0c7a169c01d114633ea115ca8f076d07ee08181510fe5073e81689da832b2e3c5c4834716a100261068509001105ae13a8fc4824f27449d58126827b126c3f340f79146242a048cd3701220b545908cb305f205ac6704091812236cc09e97a9012236cc169882f11121e5c09e95131b410246115813d1b4202446158b21176606546d9830f064e32cc4fd89791b6a0b6ca8780f70f2236b4418933705ae1e8c3eb84dd039e0fd46d34195976604f46d08091185607ec659413d827a36cc169882f0f9e06545d98b21012225e4ba1413d832a024409e8db501a20c9e5d9809118560c4c659810312f233841a8823d00060d84683413d812230acb28882f0f9e2ecc590806b061e0c4c6598ce1021e04f2187c09101a106560ca822b85b65ef46d64195832a08341934195864e0c3c0738db305a620c43eb809118562c84284822b1b6a1d2446188bf0a7e369c0ca9336845732cc18780e71b660b4c417880d04560a3c073809118562c840fb87d91b4e14249d9831119c203d438e8d06861f0b6c0be8dac85a702445848c2a81871444074409196420c3c69b806f17660cfc6da879103062c840c4847f00d64cdc46785771b660c2c32b80b305a621b4061882f106220ac07387cf1052206c143827d01210cfea33832682db15ec0b643279b5a0b6e2448b2085ab25cc6d9416d8032050e056866e821b13343af40d1820625e447340919856519c6da820b0122289420389e70aee574c6838d110b4e112c6d3834909ba0f840b6852328e654ac16a814301a2043401b8326852319843a9423d82ca0c140fc8351021e0a4416d837b0eb61d7451d891082d7124c17b811d0a36195c1198245049202cc4668dad0f3a08f46da83ed185651a41aa882d02d621f43b1833e87db00649fa433f8abe1caa11ec51b047e08f4a1786bb002e0cfc25f838712b20fb41108695076a4fec31d82852706408a249cbb3060a32ca187c4891b5906560b3819484e300649ae409f8c9a00642d7402d861e00b418b87990d3500b618785ef005a1e640e98493013e382c41f955d2ae6005c3138b551aaa1a1429a8ac704d609f49ec828713d209c41cb8a2a89273304016830f2aba19742f78e5f1f025a842d385a52aca0c640ec87712f8511964238ebe888f17acbe741b7876e06da219c70f0e1a1652209c79f1a7e21c21dfd46700ba537cafc43bd820623e447343878f3e0c5c28588571786229c45889e30d061a544d984192bfe228c0ae428daf7a07b210fc5071f0105f610685092a710216042808d08c903762c880dc81cb0464072415baba2096c5d44135a7aa25d204dc09b077a3f9204dc3bf07ae48c2011c68f0825003e13e824d09aa1d6437186d90c62003c2e886830dd2093c2f488f1043e191413593d90926008cb9097bd1552574c14485a5016a14fcaae8003140a04d41c3828d0d79008e26a87590dc61ba431086d90c62093c2f4800f0926174413593d904fe1a0c0ad88f1043e008c0be8bc301022d94ae48563013655cc37780b5140a2b1a04dc447009e03344a180e90f02026c27b89be804713543ac86e30dd2188436c8631049e17a400785d104d64f641248b7d0d0610cc29080230a9e555cad0855d132a250a2aec09b132a0c822a7c99519a5148605a8943042a555c451815d000619dc5c144338eb21b8c37485e9001e087c21995732aba50fc29a8287002227b405a89a889ab197410f44c18bea3dba24bc53d044d117e0b387aa85e35f0c178444380de1bd219bc3370b0510be245847115e229d417f8ad2882b17bc2494413898e38a4aac4409a6ba00647bb42638b9a0a9413143fb87f212242458bc487f31afc53f43f58ad216921f9c7150e321cba1c4c5e32f4504d609a891e85bb003c345425b8c0e21320dfc605109906d658f956b1521069e06b94c90032041a0d0cc051f1505c610588c082d3142448d415f849e290a0acc54f1c9905260b48b44824f357c94b84092511047e00c8d0e8063222401840fd86220aaa041c42f010503ceb99815e81c3038468680ad2bf1038607081b3034e006428a86f111a5038600c80f301c2141c4a240fb8ee216aa070c0190a3202b407040f380321482070c1a703661bc422140a792de406a041cf9119ae4102011c0190412056420a80a71435006600b80fb01fa008c0a480190af21bcc0d0956f023e0c440a9831700de082404182dd133e03842bd85712ade0b74817869b04961e9434384d508924d9424e85bf0f12237a070c01901fa03ec011814900de15e400b8cf2810755b4187401980460c5c09380830f320062041c127023e008c0a4831102a60c5c07d80fd00de082400b80e119e6) (q (ReplayFast.packedGroup 6 0x20600b80808c9b005c42e464b802e288a324c017138d17b600b897e8baf005c4cd45d1802e17b2293c0170bad126e00b85d08833005c293432d802e126a171c0170831070e00b81c28593005c1964297802e0b8a0d1c2c9052e068a31fc49b0ea118c633a88b28bbf128401c4587911a0e5a061c3c1018513c62c3933687db18c41ff434789e20d1c1f64549a0aa109c89f45439f1e109c81d43ed87da29da28bc69b0dda016220fc5490a8635721cdcecd0732145a0c3c18730190a1e024840881f30f3c09840398c7e04c4bc380391c163eca01cc63f0c9209a409886492f0a025c80486750bbe3e2401c842713a624d41cd841f0fd203e436488772002192cac884310e42401480585f32ae63aac14394152a6a1f1a324d7850c92025c80446499f9a18ac326900b0262177c33a864910f61fbcb249573000519362038427290a3e221cdc5df07363df47c4463f8242402a041c08313dd18ee08f82008137026c916922907963f6a31cc4e5115118c609089528c4f059c3d580908c4b5b740484619824209422abc4db171e333c17d8c8e8a53040c205413b827645ec1ed8fb289430f74098413b8276072e09883dd1f6504eeab19180826f131c5ec85110a5224a2098c1312552025cbc24131826245fc80380330c8a178cbc2813b210e22cc30a80c12cba000407c89d3026e24d209dd7850c1a4aaa09bc003161e10c494a4131af0a401c13b90870182025c95488b3071e092c92484a1025a04ec09881372c7e000ca6481a70206034c06589651662072c492878d0aae016431e86ce89435e148038277210e030401780972552091413291d123f20144250939a8c2b45fc95485e3210e109c30a91f907ce401a30ac61922fe4aa42f190870072597407c9295011a1854025892d054e035c6e24619a10e45fc954965d0fda1f0c2f191d1200e03040979793030604b40814615a50e0f4480341438af6050a1e4c2210d350f0638483c10791086ea5f821a834f012c0d345c9916a1f2a0f2cdbb1aa501fe71d807f07ae37820e9c5c7047e1a820e5cae115fe0bfc54140979c66025a0e0c1cb0912122c675409783a6005c2f8802d28da382c9b381e503822c5432a809704fa24da04bce0b0d0a16e420c8ba9012e0ea42e4863e838317c49b38e0b03ca3dbc9b38e0b2aba00b413e8b7503810a4e71981e5aaba0794563827d03ca070671881c10c8a2ccc1498ac915762a1c6668a9f161650543328a0085270704322848b28da332464b8be905ae574c3c88355282a32fc0608292857b00b412841e5805a4d9c0f2827d14090ace50281e583ca239c16382bd22bd0456051814f02a255cc72c86fa81470c5c05181150022012c02682b3285e057446886150a16089421584628c2b1dec3b9866c8567045402585d302ba01340518e0f2ac617645634115a87e028ca1783a31c16524c2dd86af044a170412840a384e20c5c2e9801702ae501408a81bb014636da08ac8d12faa174c450850b094a501415981150c2a382c7078ac70bf71b1493b4115930e18542e98e0f022a0e5c32e85fa856714e4a9a868d05651856450850b1c16005c36a94930be61a1400888d1044a10ac51145fb8eae2064b8f45dd8dba1b9c2f988c5108e07ac5aa82e28ba70c5c2e985dd0df655cc0ae45dd8ba617ac9b2815c8ba7142c2e98e5911a250fc0088ea50862321411245d38a1608942e988d10bba1724231843112191776357883f292610c430c45d3a6ca37dcab985bb08621abcbe945c988c25f4c6e688d08b5f12bc06745a7995e46ca2cdcb57076e2c4c12783148b33166480d4373a6460dcc96f459986e640f22cacecd094a38622c9c5c70c1236322c5c367016a000a1ddcbd50775162608188e707730ee430a45878c021bd22bec9bd27c621122b8ca630d760484a9945639836210c8d7455d977a03a22a7cb550ded15062f5862484e3012c13845358be627fa131c26317360ac2291c24905dd1486a2c8e4c89e70f5407444d581d2239c257926a89a34cf456344b98bba0dcc46c4493a5161df4109442f819e0fd61638fc487e70fcc5ed8b4705fe2f5a1f9c3f3169a0be45a443f3860a0bec5f743ed971a2a02090c1212ac10d1e27284fd165904ce2d285a70ee25c62090c121068e558c52483f3024255cc126800f068e57e409980ad020504ce142943b089d04861f68133049e0934ab1889f0c42092436c86e3068e0fd42c58121085e2e0a090c249049e17a470c89ff024110be4c9842f0cd21eca1fac0170c421b6412795630bd217445be86851706264c2458c4712ca258447c84fb056e43c21f9c017049a003c1a385e9134a099c13485d1116a528c3428ad88267093cab1813287db0fb42cc834707f50dbe24d836e87db0fcc1f64121934a093c2f488ed1c320784a4c812087e70fcc1248347049e558c2f497bb03b223b45c18f810a7e311c0fa848b14ce10bc23e86f52ba629c453d8bf315060d5419143f3849e558c07483db03190fb61a3858687c319a423043c189e61c221dcd6e501da03bc5f34133831a04cc074437b87b603a21a3c24f2ac605741bd86e3002e093cab18621068e0ee43ff88d707e655345e197be87730d1c1bd8621049e558c9ea8a1916ca0ee4005820d16290ee63bd86e30032005cab185e90cd221744518c84868f558c1a3437b8bd2) (ReplayFast.packedGroup 6 0x7f60fc807905962cd20dcc0f7001e18fc09281b913ee14240c381fd09162b345618ccd150e2af450395d3158907f607b800f09ba19146538cc919762fa4ae986a90aca0d5465f82350d4906e6092863f01ee00b432281f5037207f40818ca305d2239c2c582ff0522122c6538cc917d2574c2b283550f8232fa148c00f0a0e1e8c07b802d156e2af452386bb1246574c24a849b0cde128c34841fd837204940168a4f01a2122c10a41259576122c64b40c581ee003c01688cf0f46141c286820b148a2884a608125018a248c40b97d281ef003c016809705222c5419c81fd00de1424106869b01ee0ec414d41fd86760ce458c8b330522025c00784dd005a07f4b1f8377a4b60f447fd41fd8c8a122c23981fd1b360b2c698433b86720a4434d433984fe2c541488225119e1e8c31e841505e70ddc06782e99a7a0ac624588f88527252c8d284588523197413fc46709750856b1f83bc841f05440d4820e83d300b44d741bf805a1982092c6df13ad003e09280af005a07a4007827d09a1049609285e7015e06fc0169533083218d41ff86f90e3e003c09285e703d202bc0df802d2a661adc35a85d109d20e8414941bf824a0924007802d109a096c0df82ef042a2914a3687bb19a61d245b04215801e00b40928249037e0bbc12d826b04fa197413f85ad0ede0cec04b8cd3042a2d8408f80b484ff02bc092865d001e00b412481bf05de09f413581d7041a082c19c8b61016a49320f4c24d024b04945638279005a025c0f488cb04a256144de41e9815e00b437d812515960cdcbf380e8837329ac2458b70824b09e401680af001e1202061c1791a02256a057c0af0cba23f4afc40af824200b405782790c32561404b9022815f00b406195f91442569c0578a628187003c016938d0bde195433682ed0e4607640f4869b005a5eec0908ce50a5900863618015004208fc24f400f84f2003c9cc8125055e0aac34480c3049206e40f0809709ae1c8c4de41b98b7e171c0dc40c3801e09fc1488995005a003c09282af0b8e16fc148826b055609f413f93990d12258c0f084d701850a460078125055e1a242e39709005a54cc426825084ff003c09282af055616fc2e3802d27aa06e6135827d12c5049606b802d01b6003c09281b902ba00749cc82432b3e5b9c25b85c70c1209ac32e827d177e1dbc345896b16c21bec26a855c8373049412481b92bf2049400e800f005a187c06b802d02ba0054855801d27322d84190959701ae00b40ae8021002a19dc2ae41b9824a003c3554125802a210401680db003a003c9cc8251024a334c007939901ae00b412881210a7a04ce0ae8556824b096c6119556820323cc1db90d2801f0e44016800f14c60404092820d041604cc0dc826b04fa00b4a368d6926fe125a0dcc68529f608742e28526824b0e44016800f14c604942f79502824b00b41c881b90f4204920dcc291072204cc1748101001e28840dc802d04fa163c3ba863f098506e61d7827d04fe06e2148c02d0722232c0998101001e09f41588a210e1a1e8414842b184fa09ac9c480d705621f6c4de93ff071904ce0168391001e0942092c1250b5104061c8802d001e298c09987a1117e19442f6810103b208741794133872200b40078a632eaa04ca21ec23f0ba104cebe4802d001e298c0998569087a5cb49bf88cb092d04ce080802d001e298cb5081330cd626344bb937f29aa0a942534133805a129428e855c820300b40078a630b4a5c846088569087a040cb96853d26fe1572007c02d0ae200b442681bf0506182417981d9001e04043dd8838801f21340168609037e0bcc0ec95d103d2272c139825b016e003c4f38133087a21ac24bcbbd0206125c074455d844e15721c8c58d2bf200b432d8595049223b476681e103b207a44d383910df214b21c8d5f90cb60e422cad5f90cb6195415e823f2d460e3404b89bc8b1b57e401681210d0a27242e8452d88c62c5224ed51b0c9a1272210c48d30310f8e2448a988723600458a42fb92c21c2c18282fb159d0a5e340871b052d0d6e76688b70b2a145218ac67d15f50b9692c95a90ce5068617281a1084e4062045c449011614b2172c4210341073eab1840a824f073c2ba827b28ce5214ae393330ad61e8403a87511bc61fdc42a870f2756378c387807528ce049ca0684370722124c31f41cf8aea519ca4295810f4201f439a824f06b60b920cac315024f4cdc09381cf032a01ac49340178d261a543a5801706de1d9c61089bc86b71cfc39a857528ce560458d8eaf2ac6408a020c203152d00f64ea83e2806b00d4020803c82f713341a7407d8496163413d86c506b609a403e958102f6011cae38685055e037c1278247074e1b1c137849908151b1e03e827b04c218fa362c71304d20cea2c6ce352bf2002413d802d0172571c7a8824710760c64349858c8d7f57744f080028d7b093caa7834e8d1f0aec877463f88fe11f45644017802e18fa31dc0170c7504f600b813c8bbb005c2ee4263802e098a1b7c01706dd056e00b815a870f005c1c34433802e10ca346c0171029075600b81d48057005c015468b802e225a1f1c01707c5047e00b811e818b005c0624687802e2772341c017133119de00b89b681b3005c06c466f802e263a194c017065116ce00b85b289a7005c269466d802e303a334c0171201))))) (q (q (q (ReplayFast.packedGroup 6 0x207c00f805d17c601ec00b89eb09be03a465882fa802f01ec39a879f0f0e1ae4084805d17c6005c34a85cf1282207c00f85750ad610dcbe881330b6a0bea099c0e90642239c1de84e526ee12bc5a3809320f101eebde87350f3e1e1c35c810900ba2f8c40f853f003e27ac26f813300f615bcaa1401780ba005c0814133803e017415e848d17f9042634a87350f3e1e1c35c85cf1282207c3a5801f00ba04241a2835104be2fe45f682f909c203a2084c7350f3e1e1c35c86b70b9e250440f874b003e1a4c34a805d04be05dc603810902ba1cd44a085cf00ba007c3cf881f0d2a1d2c12f87870d6e1a4c0bb86b9180e042400bc5d311461cd43cf87870d721adc3ff85cf12821d1c00b857c8213040c48495dd056a0fcc878834b09ca2e1a00fc69500ba1e7c15c8ca3003e04243a581330312097c4f0413382121d2c15c879f003e1e1c2e780af0ffe250440f805d0d7204cc92580908267155c2e981330337228c58d89328213042415c879f003e207c651819b1c8a0be456a833b19bd066e15c801f1282173c3cf878700ba328c40f86b9021202bc3aa80e9033607b434991a5114608f43ff81b524e63fd41e58c2124bd08f69ea8538836b017408481b503eb108404841ed80ba328c15c879f003e207c4a087870d7204242e780af0eaa03a40ae819b8686040c48485891452239c41a80eb069220bc5d7881329b60d8418a41098572007c2e78f5902120ae400f879f1282207c02e8575266e5ef426d83bd032f1214048418984be0b82084c2b90f3e007c4a0881f00ba5ef42ab8908803f1a4c34a82e30122042402e801f0a7e065c70781f50d2a1a4c17180f705721e7c3aa82210686024432b877f19461e6c1be882b0ffa06245488b1114ee4da47a383050466094c1de86ed0b52075c0ec97db05ea2b9c11e8ad483131a5434982e30311065e34a869305c607b200fc6930d2a0b8c0f686930d2a0244171810905ae0b2c34986950122195c171805d03f25114418882b0fae1ff400f8b111e8e094cbde810311f2000c0cb94250442058cbed8ae6803f0b5c16586930d2a0244a2288310fae1e6c1718ca308f2007c0cd828d13c9007e04993372a52007c681829f17550b5e349869505c6017460e42cb8d261a5404882e300ba304c349869501220b8c65183510211097e40f87871302097c20c42b999461c4c02e82b905c2278215cc05d0596010415c881b10560244c0c942106fd0b2e15c881b10561c4c39b873500ba383c0fa833901220b84a1042b98d2a0b2438787110e261cdc39a87010ef201743cf82cb05fe383c081833905c2000c18a82d706560a3c15c8349067e093c291433f867e1bb42d481d9047e1a0a1a4cbf116f50cfe0988e0f02060acc705803907ae491219dc48d01210ce608186be862b2e240758bf685ff34d46d28d0513d630a4a7493a519be0a3ca178103046e2ec2170c34506a22fda16bc91129d2309a165c48701210af6543942b15710816096820483cf1dec0f342a98c362be2148c69506dd0a2e71c8a888507107c20841bb8ede06ea135c3650c75096e372833e801301bc004418d849e063211ac15b115506f613b81bc84131ccc2d8420589ee0a2a0fec2690b2d07de46e933c83cf1de40f341bb8ef625b206ecbff1ff5002e06e800a82e70a1c15440fd849e092c0b9806f2bf20c5c1048019015a35b40dd80fd0032050c34d95ee81fb082400c80ad1ada050c0dd869b01fa006446c83df2c9506ee07e8209003251c4188884a81fb03f4037816d82da57e20b9c06f158d05be509860d0ead03f60fe80ad03ee0c5c34d824f00de2b1c1258019041206ec0b9816f01fa31c20fec06f2bf107de18b8e5f03d201bc563806f0a1e382c50987a51cbe082400c8b152bf210c4188852518e20c346b6818083d3093c1ca40f98f0a03e424941c98e5a121c1f1415babf219740624041872608140208742823b09e415e40c5812e003c01680c52ac6056c56389af023a061e18a848b0e4d0476afc85ef005a0c1417c83fb03821a3408e8699087a0e620adc0c50d36056c00780c52ac6025c81185ef005a1e8c286864f0db629440f58b5509d62df44d7840b05d2155a0adc0c502b6233c528415b8d36031607b81870392031403781e904fa056a0f4c337012e07a20adc5e73002056c141865f08761b320e4c187012e003c0168ac703920d0c1ca824d049209ac08f89050d824cea0e4c187158e025c007802d04f209ac13e933d0b1e5e14490811f0a7609244f8839a830f025c0c38ac71a2a09f40e4978504b624820e4c097001e00b413c827d0b1e24843758348830f003c0c3850d0206072424586b28393040c4bc80ce837312945ab4187837200b40e481f7030e160c0684187adde0b5c25980f7001e13743228509030e08d416581fd167e574c23f8d80846b371c6eb86a9060e20da0fec2d70c8a0b2c61f8dcf01e208420fbc1c901ee353457d8c0b1a9e11fc0fb878b1c3e574c6a1870311d2059c5cb8a0d030d072607b800f0c8a11f42458ccd0392387c57e8a8b15fe574c3c98af70aa623a40b38a71118e14240c3849115e90726245802d042a122c666847d01ee003c26e86450a12061c0e481fd2ba609bc5868679059507f60e488f703f907265a18a9d165e18740e441fd8d4a226c44e88890fae07f454982e11535) (ReplayFast.packedGroup 6 0x19d446d887510f64dbc3f78ffb045a3f5cabe8371061d04ae0728e591fd502360728feb287a3fea01bc0371fee01de0c68ffa806f00e402c8ff5031e03947f580971ff21c9407c85db0cea01dc21a8f87006e236c1fb887b1f961fbc13284011f6101de1378b311b05016607c80e51fd6025c7fc8ffb1d5e06347c38ff70bb619d403b88e7006e04ac01c818b07ee09747e58fef011a1904218840300b209bc51c869a825701dc47380e51fd63fec07c874b02563fbc21885e50a2e4cdc7f884af01d104ae0728feb1ff617cc4ff8fd700ee239c7578f87012e3fe413a8fb1057e0c7a03bcffb01ca3fac03b80392876174c9e9407781ca3fac7fd85f300960e947f7852f1fae06347fb8eaf1f0e025c7fc80771f620aec18f40dd88120372084c0e51c163faa07cc0e51fd6025c7fc8423038e3fd47578ffa81cb3fec0c689ac80ef17dc213940108623fbc03b8ecf10f21f0c405936511cd02be07280af00f6054c6fb869b049e0dd2072c07b02a6246a057c31700f502163cd8a0e81070adc04d407f802e1bea03dc3631bee5ef4663805d809e55843d88026809f268c1ca404d8e460472024c1350c0e183c37e404589f604fa01ec48d1815008601083170092007c01e804d009d00f602483fa8043017400b80450a1a056c03d88530ba614fc3cf86f70d6a12fc01e8ac70a160efc0fa802105f20b4c6109260804314345638021003e0d0c26e803d03ea03c4a138ceb0f36283c0b28361199501ee022805d0a1a00f456383bf02b6142c00f80170f3e07d403d807f0e76020c17c86df0a160214057850b0a1a1c8ca3781c0815f09340db408591462c6c14d4083803e011402e850b0a1a056c563834309ba00f40fa802100f601fc29f80170f3e4e9c2458ae50baa36e203fc01f002e1e7c3a787130e1a14c413a829304562dfa03dc50d02b6005c2e9876a80bb0124027804500920efc00b83fb091615d403480d100ba040c0488b83115e09241ad405d802e214c48b86af03a9011600b800f0f3e25543a780450ba609641df815d11463672022c01712aa1be4024804f008a0fea027c47f0de901261df812d020601ac027805d009211fc99b8499111d0176024848900d62fcc09683bf07726064081888e809f01241df804f17e60722027c3bf08fe09ba024c04909ba01ac1df9739003e0d0c0108ac7007a0c14bd78a5a8093007c2838049009b15d403493dc8093007c1a1847f0916387c99b8d710d5a329a022c0170f3e15d40ea874e807b12242458d4680430efc0e4401f8042005c01688591a7e56941df94cd06262c7400f81f71c1603e200fc021002e00b400f87570aea2b1a00fd5f90042005c016875710b234fcad283bf299a247438787130f3e1ac418b83130fba007c2d0853102560652010c0170f3e104c219815b0ea65ef40df401f802e01ec03485f1073e243448e87570ea2004c295845d04fd005e0908017008a3d6434a804d05921cdc00b80451c1e00f4010801f00ba1bb4283807b0a620c9c30c8241047e10ac024404d809a02bc07b832d0b9d013600b80451c1e00f401086950f3e1d54110804d0db61bb428385cf027a211413d82670c32077c9d7807b009e113493092591356147a03dc0690739013600b8f59008b2c540108695065a011437685cf0e26013403d8085293501ee4878618809b0cb40228a4b02b6008437686db05220a142e7803d002e1a4c34a805d0c32243c11f864b11a2545c93080498052251c03f818f07e5011619680210f3e01144a08a1d103e170430c404580421a5438980450092545c10440498026524a022c03d11424f8c18986bc807b008402e8103022a228c18b83870c21008670580170f3e09d401080af0eaa092c9f1402184ea1a5400b86930f3e1b6c34380210eaa077c08e402184ea1e7c00b86950d261b6c34386ed0092007c02e877b0e261ccc388803d009a0084022853110b6141c93086cf07e6156403f40458ef61e7c38986ed0d2a09d400b86930db61a1c02e801f00921ccc388803d009a008419383f304ee0112026c6ed0db621542538327096209dc12282ef17060fcc33a8190808b1e0c4a88706807b1ccc389877b04ea1e7c00b86950d261b6c34386ed00920114a02838704e614c444c8277048a099401e80e5009a0eb4112404d897a2844a278ae48093011400b805d0f3e040c08380d51c1e0c5c0ad875527c605440de8848808b09d40228049009a0054349869500f61b6c041873d05c603da041c79f002e1a4c0098015009a0124022807b0db6007c02e87550e22129c25881090106265c44183d704de2b5c1f24109802e0134022844e80f7005c00f805d0f3e02bc3aa8a170b8610a451e844f04dd005e00b87350e96007c02e879f00f61e1c2e787ff0d7204242e9819b114101ee00b874b003e017403d810982060ba4001407b8d261a541718224802f1a4c34a801700f615d4171827e80f701ec3498695002e0b8c08488df0aea295455e41098d261a5400b82e3021215d40998a55193904ce34a8693002e0b8c2ba8479195a11b465341098d261a5400b82e311bd01ee03d83510d261a5400b82e308e901ee02e86930d2a005c17188e300ba1a54349801705c615d4137976b00ba15d413786930d2a005c171846a802f1a5439a879f0e96097c08487350f3e1e1c35c85cf1282)) (q (ReplayFast.packedGroup 6 0x519c02e810300ea3a94048804d090a18c447c8fad07ba452203dcea500fd0176026805d00f62ba403a9467009a013c7ac891b00ba01ec5748103024e08540cb89cd14c901ee02e804f28ce246c0818b77266e14f42cc972d07ba0dcc12684b90b090176027946712363d64026874b0036017492c88ef1c3e159c1a8858480bb013c7ac82770155013e027807d28ce040c49a82e9039e033a027c7a11bd215ac057816900fa0174026946708fa013c0d1890d081611fc31f80f11531013e752956300f65604027407db016017203dc67324b2168403d82e510be173465c407b909e12d202ec07b00ba01d613d801e80bb519c03d9581008e013403a816900b901d6a33826f0cf2387cae39333266e1bd424c855111ce02e413d882f0ace08dc3e784370c7201d403e8ca081733a6cb8b8d8080f701ec2d0820d28ce02e410f813d00422c0a05cc07b041a519c081826f09324cdc70f86f50b4207640eb81f309ba01342a888e701a2044452b80b90c52123c1108e130d4613240a08eff1ae504466bb8b0681a31f7c2a68abd20ae03047d4407b8f42519c2d5856b01a2044cbde8169015e046c03d8ea500b901ee088807a81a30344089411d84ca0642089d46702061e842d5808d0226558c0674113a8ce040c3d085ab011a24d4205411180e20442068c7a10b5615aca338169015e055c06880711d4a044648681a52c0d0346127807ba66e09bc20580f10b090136026827d003d013632c80f70f4200b403d81bf0b56076c08881d928ce09f40268653023a0874176821509160342026c2dd04ae20f402684628223179cc00407b805a38cc3d097bd041a05a46f4807b0e721eec811940512f5021699b86f504de03b470f8437141236045868d13010902ae002827e814b006ca53404784f6011ca1f8e0b290a029405680ab0bbe01a40ca40ab9c62521421f8047292602ac21a82692926101c08883dd20861c9482440ab81564c9a088c13b007204c49568d5707d102ae098872526550296023949304ee09ec0528e59049e24da052d48504f602b4718816f015609a413b8d15014902ae0e480590abe1594c0c40a5886a10fc718838f027600e409891f7252618bc5a9408d8aea13c202cc0590912122c6ea407381de0c14272811080cb140c13d828080b32d042438b3c80570dec01b400991f212344bc4005803600142ba883f0056005c39f8735027e002408990230c5a519c3a58059076a228c130858480b30d3c2ba933728ce142437a86010a51002600b873f0e6a04fc2ba883f204618b4a339581076a002403e8337135d00ae39a873f000a15d441f8017027e408c316946700361d1c1e783dd005656041da8009138200d46c5891500b2403a015c3dd079e1d1c00b873f0e6a04fc0028575107e334400d84510e42362c8078e471f15001600b80050a1e01940bd80170e7e1cd409f874b026201cc00d87472bf22b1c2bd82c105760b1c015808d2ae652a434290f2811b023492b402b871e0f448118449098e116c05580a5005607ec7d5417b802e1d2c0028065079e57e456383dd0af607240bd861d033b122c2438b3a82f70244078803905820aec01b86371f421b547cd40738036117426688c480cb019400b873f0e6a04fc228874b027657e42bd81c9122a0f7400d87472ae63abc5d293311f0a3ee42ed807280cb005c39f8735027e1d2cafc857b12264634ab98eaf098a0722002c017000a0194757873f0e6a04fc00d874707b21c8466884512bf2101c1e692bf25ba2e8c43a93732b1a09a4900400580ca3abc00b873f0e6a04fc00d87470e4224fc0bd83cf25fa0014990417ba5760014969413f8bd22142002c4510bc62e8c43a887b26e61fbc002822880cb006c39a873f0e961d1c00b95f9089217ccab980652a361274a3883e080cb57e422485f32ae6005c563950313d1018e2fe962e804f0f747de401b8242067400b94bf0f6210c42b7817b036a2314013873f0e6a06742b78017297e05ec00d8431027e018c03281b08037101400d8948836b11547bf95fe81a358f4068417b833a10c4811402782f6009a0ced5f9027f1cfc3a58747002e15ac2ba8095033a52fc201801314b20a1409f8b651c92408a0cec5750ad6005ca5f93aa83371f140814195999a122c6a796ef199106462fa93d90d39063e44881a70bf5063615d8212824750f404f82f700fe339408a81eb0d3e202445a81c3024626140ce418b84ce43120c4c3b7237d05de00b89f282cb40dc06090ae827f211c10d801f2fb904f61a1801f098504d64018fbe826736bc01c412b87ea3e62084c10907a20f3481e4109a5aa0f6c80d40f980720f6c1e8928281cb0d749bf40e3884e20949cd408d8c6e4492043c30501d101de0438b8a80b3176c34b8228806f0164133803680b301647c3827b006d016603b81091f6203947f580971ff23f2c31580f91fee19d43b440379ff603947f580971ff200dc7f780591fea00e407c808d0256239c48c8fb101c609b47e540e381ca3fac04b8ff900b23fd401c80371fde06347fb85db0e4a03e418e8295082e3f5c18d8ff101c63d42095c0e51fd6025c07c8059006e02347fc818d1fee176c7f78ff500721c941348fcb063a0b6c14a408d889650f44f74037807201647fa80f901ca3fac04b8ff9006e239c025808d086a3e1c0958ff70bb6) (q (ReplayFast.packedGroup 6 0x8d207bc075017a046c08395f902b6024c22482852b2222141f7818703d2072404780f72f6a24a407c811d86a201ea083c01d002201bc08c810700f101d603a8b14823301d4106806f0126093408c80af04ee09e4811844908ae28fa08cc24b198e0934106806f0036024c67f940502ae0464bc280b50496099408e84a900f627ec14c8b1280eb0834049816f049a092c03a815d11a25014481894724c200a4161807a80eb05bc126806f0036024cbc28075016905be049807902de093c3bb416f998e365c0908185053501e6037801b012604fc03c8b6f00f61f240b3861d2dde302c1ab8d4e8177559419e409382de02ec09f81730be6382c049807b0d3a1a14593409381261834705869b003638141ee8b1503920014a0b417382de02ec09f8e0b00f604ae495816707ba04aa09fc24f049a04fa049ce0b107e0e741cf808f0b7e005418882af012505be70580bb02de26a4496824f2ac6023a0b7c039088e128205dce590bbe382c02595730176054c0b440bb9c1602ec00d804b2ae6006403d84090f92221c4fd40bb82b6012cab993651c1637dc2de816f0eae11043a88431162a11840f180bb017a528c47d90d482df39647058019009655cc0b78153081201ec3388a3113a505be705804b2ae605a620480f682cf24ac8de416582b6113a0a4c48d1a9d050615f8fe0827f0484047404f806e013c074413d876e46f2094ce0b2f09049e09883d71c164912063c051018e08641c14125829201ea089c3d707be26c2088d64b2bde0f7c46c40f7a67a01ea07ac19d1ba6122459f40f3858a000a068c18924f502fe00d82de81730acc03d40ab8bb201ea02dc05b048501de22b8076812716dc03d408f96ea01ea03cc01b0d3500c603c83fb00362a0c53880310126023c53d8a6702ce10b4996407987f629dc03c808f14f6123c248828914f101e653f8a710f3600c4533808f14f601ecb1f96cf10621f5c03c8a768127023c53d803114ce151c2a98a7d00362a0a047c3fb0062299c0478a8300f60d5c53f878d14ee024c53886f528d2191c416887d2d11024e53f95d308e229d2047c01b07f100c61fc8a7700362a0c03d8a7106a6024c0798031011e29ec2a5853705ee58fc54682fa811f15b400d8a830062297c047409380362a0c38280f314dd023e540803101e629bc53f807b01ea29b404795d301a1023e390869b0ada03dc04787a90de9023e056808582ea082c09481f10ada140c0478363017d00c60798a6f0e0a024c538836b14fe1e3453c80ab0c8e1bd40888a810d5202e453d95d314ea58fc3318031010904460558a7f0c8e233c37a40b98a96148444540ab94f202e40798a6f0e0a024c538836b14fe1e3454086a90e52225405588008173233c05c86f481e729fc1fd89e701a311f437a40b988fa29fa055c66514d1024e538808d86a601ee03d8124810b1aa4271962480f701ec0468acb01262ccc5b88505125e02ac5f480f3158e006c66480850406034405c809081e72b1c00d8cc9010a03cc4f3847f194d03464fc883681732b1c00d8cc90a96158465f95d3194d02ae5b88ac7003618946644093811a2b2c563801b199201bc5f48355012602ac65d80d101722cca068c63f194d02e6563806f17d2006c66495d3197e281c04840ab8622331a049cac7003633240378be9159631e42998090811b2b1cbde8ac7003633240558be906aa02145b8806b0f223134059946b0126329c59995d3011902ae56387a3158e18fca328ca6811b2b1c00d8cc916e22fa43138cbe810b01ec564408385ee047c128963f05f609dc041407d815a01f2041c3991c3209441438a1a80f7122c03d8acb166627dc563863f14d6006c3d18abd159a519409295d3150e2b0422f8ac480f71e4c2458ac700362b3403d8ac301062ccc30e95d3158a2b0427686a90a961244181953c8107122c041407b891601ec041c63f157901ee2458ac70d92020c2848a6b0c3a0494b1f81ff00f5020e2458ac700362b3456097c9150e3334092856516165b7453596a10ad20c8c562407d96620a2a03dcacb09ba5d8a03ac26502e5014e92c8053132d01a6057810280bb020cb34404f87aa495a00dc01b00d215d49ee801f003654bc2ba80690f42519c027865d13aa1d5c1688528809f006ca979467009b0ac44bc401b8f42519c026804f16ee3d6448d85ad0a7e040c0eb81d900ba01d400b94bf2af217cc36b874b00361a740e180810d0a435404282cd068e01ec242897880f70bc44af4075809e519c48d81031eb201d404680ce80eb602c03a804f00ba1e842d681d928ce246c0818f5916ee013403d877f0ea201f426b827b015616bc0b283468157040c85b8543145a152203ed401034a5cb42f284d9088e02ac03e82cd2b8e4e1425340ab82062644af7827b081a109c33a897920a501f656584fd16e21214535407b809e01743d08b7700f61fdc00a839e80f701d402794671236040c03d937f16c20c6426a407b809e0174a0094671236040c2d380751eb2273426a831900f627f44958199129e0b9c207407b809e246c03a831900ba5004a3381031eb218fc1c588d905ce253a03ac05d009e01ec03e946700ea013c48d810316ee01343d0824f0996167451380ab12f215242d78b4f07ba3e92055c1030156121447c85488157040c2d787b9090a23e203ec04f1236) (ReplayFast.packedGroup 6 0x4e6c06083c50f7a433c3da802500da04b417d4061880e011c034405b849e041c03d8e592ac609340688477008e023c03085eb0b8e180c02d832f06c20ccc43388510f4a168c2cf818f01aa01d419b806880eb204496b4069a2ee106c8f983e72101018605582750249016e302880f0b25010e07581c8808313a4afc94d1049e0484310862300822c5437c846307e22864b5184d307810106020853f02b6112a020c24f02421be4234843108ba2c52014c24f0242057c2b8807b07f600a42438041060a0264154903c808303a401b84ef00d62ca2014c0291b7e351c277808680531404074830509122bea012c24d0492057c1cc80610855004e08a80928003010c014804106c6000400982752876142421540138086010400d800100a61a6c06280290b3e009403a807928ca040c02d8069002501e6057855106ed01d6020801b0002014c34d80c500520094203864315d1010e020801b0002014c34d802503d1010601480410206000428884cf0af200940d9804308ae2c52021c15b104d01060008153008209dc021809b081204841538250808357e402080191146056c012800101f2182c309860700ea02b425e40758a1e0ea458a406980ee1122020c1510032056c014853f004a01ec49489b502c601a42bf87e302fe01044779259266e324421b93cb2bf61f546bd882d284101a60a88019136a24a4451814b02b60094000806907661714045406982a200644da815b004a0004bb98029000204dc494801902a22074451815b00d2004c12d81e70c6501a603c8a410b01004e0a88019136a24a440e8a3f03f6052c0a9807b050a07dc19a808901423bec2e585bf002500a6034810302a200a40ad8025000257e458a844f088a115c4da40698052056c01281452bf100a600d80c5004a00a402d844f00d1016e00d800100a61a6c13b94cd013500a600d800100a61a6c0628025005219cc13b80e1013500a600c8025003603140a2800100a6154434d8515266e131c22c824f095900960008047121a025c9b285bb004a00a41b183b50a12040ca64844b04163c043f94029804a00049b285bb1c16243404b81a70096524c023807b162a112c1f78f0100ea259c08183fb041e537c0998d6700d61512012c001034e012ca49890d09ba039c29f82a700520bdc0a9810d299a22d4194857707f60704a6f810f004900a600081a7054e201a000c07b00b60004125824d28be00a406b87be8003016c000810280ab08a48ec86d1256d000602a80010352016ca1d8095034e027ca6480d3019a230472e40d5884a108c86040cd848e1d9407d8e12812b01541b280011cbe05ba000c05506be067c0d4836500b6000430c81210d362d5479488b9116a1b6c06a8242800301540c1805b04fa50ec13d807b012a012c72c81a7031e03743e6842501820b641c4800081970e2411440959a36015402d943b019a555403d8409020a25f406985570196089a02ac05500f603dc99e81a701ae016c073810902e2092408b8173116a102406680952ba214547668d3a812b01ec99e80c5049205d4435853f04d21374311862104c641dc0858577012a0fb42218cd9115a0772085c4dd1cba042c012c18707f6478401281dd0f2237520b9c05500f603dc99e80d700b6042406281710492045c0ba8269034e32ac0b9817b111a113c141417b81ae0314124817502e6016c0af81ad0a2505d6724836d0dfe31ea0b9c20b04d207f42e68d6e82e3015403d80f7267a09440e981a701ae016c06285f902e23544b548013050905c602a807b01ee4cf40d380c50bf209440e980d707020a1420480138022004c131824281ef015402d807b0242040c45a95a104021a6c5aa86db0c32090c06a81a701ed03564c280cd0096498202ac637005a045c070828500b605bc025809f2992034c02a89830416397202ac05b299203540d3804b035628cc2e4882300aa11720b7c24f2be50256a448577012a496470f416998d60d4c62a411d956a0d4c551411780b6040a084c26b0205041e0ad801b018903de0e286a700b901e61b0856f1b1d016e0a9807b00f2012ca2f93651cb2524c0d3811500ea16ec99e825103c6052c0a9801900b64e340dd846f0036143a04dc27b008605a203cc07b02a601e4124802901ae00641439333038a59a4af9896904ce500c7a8811712620c6c006407982a601ec03c8029024209346e54029a4c2026c02e8275056a00a203cc15301ee01e2050c0a129c903e6b7480ad88ae112202ec05d24c101e6143825080eb00640a88abe80a7143428380530f46006c1b19557076a30842a7405380f202b4370802d05ee13743d1801b01ce01d42d081030c7a52246fb80530dea387c45681dd06263362056c0e1020501e63d6807582e2040a002c093000a01d40568079198e365c21580f782420a6a03cc0ad00ea01e4037801b033603e2056c093030e02b412780fd2f0a01ec07ac351039102b60c380f50126047c0e4807b060e0d4449c4075812609341258119135e03d403a8186800b024c08380f5030e0014126824b135e01d6183807a800b041cafc818702b601d405e8093000a02b40e480f701f2023c08e805902120d54494892107565d9a08ec7570ea210e423040f9812607a207bc121023a5e12002c1072bf2056c03a80bd0236024c2278449050a564444280f7000a)))) (q (q (ReplayFast.packedGroup 6 0x1c1888317001e00fc020814d2dd605540f89399002a5e443b8877f01be2264b42836106be015c520839700bd01060a696eb02aa07c44ef802d121a21a42c8807700821d1422540419292116c3c34007807e099c123804100de0c640038050809f0b3c007801506360a8c152804e80a3003c3a685151ca62294b96835f126a574c1794007859e00b4007874d001e2434203801504464cc406587ed0f861f943f880cf009a060c02a8007013a014485f406f805a003c00a893b06261bc43ee96eb061a01b63bd890d16ca25ec4a6844a80ab088c99880cb0fda1f0c3f287f100aa411c85f812f26550156111933100a208ec75891c2809f013c85f932b001a483a027c0cf009e014400682551dae470a020c03f00821464016800f002a24ec18995b7111a01541af8061855650c41564055872e410c1ee932680a33e5c76b906c809f412476b91e2808300fc4a68519001e1d3449d83130de24e6402780571ada0102027d39906c2010615588d51096036c22d8e5c807f01ec00781a7002a088c23b83b707ba49e201dc091090e6062011d503003e3dba007c03b0002008c127807b001e088c130403b86b2008a01ac4dd2ac6016a011c00f0046048403d80350446016c01d82c11a0100ee1ea80388047008c000807b01ce003c44082c1008100d64ec928a8047003c111808f024201ec01f803711ce0b1c92283d70261003e011803b0d42171c9cc94e50002003c12780d701be0d7c08188a327be00d201dc00f0622091c12780230002040cad0835f1df603942e38035876a26f2007c023009e00d400795d10d41003e02782491d9a0b3c0118409002209ec71b886b0002003c111812102c200d4ae880512aae3becbba8369014e0cbc02a803b07aa482a028c04f006a008cae88efb065e0c6c0908001001e09ec0288ae90f5d0146970909b001a480a027c0350792008c0008374808300dc04383df009d00d60118001006a0144a7286a10d124e6402093df06be040a020c023006a000402880d702421be447287a308120044aab80411a810146124851b005100d601180010df63ca43fa857104f60d7c000807f020657e411a82248047008c01a8121069d00d601182211cbe008cab1807b135e0b14205402384f6008c01a824f005a0dd4af983d103421ebc23d979a806b008c127802325be088c01a802d02c208a43f287f12036091c067909b23b2014411d82cf27324b3413383850192085c9014023844601ec23b83b7020e034492d908100460f54034402385d6346c1eb8b13004649e2022c6d7002e1782001c223000500fe16080f28057088c47f8a608007000c1638b8080071a3c0014021804231542458aa280430184010802b149e0114333882f11122acc28286d2805700fc015804509162a12015c06d0056006c03a402b808a00fc036801b077601ec015813900de122c552406f808a1e6c1838379105a21f4398806f00c211c4553406f808a574c2458aac8057006c010804515662f4c6368203090a316423c8c5b2ba600ac631406d808a121c03c403f807e0084037806d02da022c633406d80de0084022806d00f3122c557403f808a122c0184021808a121c030807b00fa2a94557807900420474042803103fe0c14a87882f0f9e0234542803f0cae2aac0778638811b0c141928656810b1e8c022879b00de1434a3f8657150a15a407881f904222ab203ec47d008901e603a8021803600845574075956a0186245804580f6195c0228c6b00363194558806117a201d40108c6880c301845af804518d6006c6328ab10032050c2418c5680c30114635801b18ca04b44318079077e2f42022cab10406025c5af804517a20234030834306be01f403d8705060a543c41787cf101a195c07786392bb20ff462f8c510ac2152c62b8c6104f6574c0424061812e2d7c39080610cae31a427e807b0d3605a407780cf00024a82030c657011a01145e8809716be1c8455882030f4602541898c5100f6376c0b480ef105a018443e82a10cf6315c0ac8c60812b195c046809716be01ec0778305010e13941f68c5e811b025c5af8c65011a195a022cab1013651a441887d7105e1f3c1aa8ab1040602540228c68812f1c8404c808b18ca01bc04b8bd0813302646288ab1119a026a04cc0a118d2026432b40a1af7a2ac404dc48918c9026639086c90a66022c5e8806f18c9025e63480958cae51a4416887d06aa2ac410188bb09f21d842ff807a808b006c6358ab12f7a2d7c32b80ed03a20734022408d811a542203ecc5309162a82015c02b0cad01e603c8483091a31a45af8c5718aa0c2c03e8bd1040a195a045c07900da1234635408980f603ac184808781d200044734079956601b455a865700f613d4551830700ea2a148f0855500fa2a9203ac4f52cc501b62448ab300f62a8c0368ded106221943fd865680db081c55140618dda0004067405b80f62edc000808e80570d542b28322802b048402d8e59049e057400a807b00560fec1828186802b018402d824f0df2255472c8e0b01561e8ca1f881f002a2392030ce0b049e396402d807b00c201a608080e880c3382c72c80ab00b6111c05b815d1779016e02d8541049e558c72c824d011e099c083807b01a211dc023933104923a9403083b700d2454c833915d01824e6c3db95cc80d3430c0c5904b00a2) (q (ReplayFast.packedGroup 6 0x641ee8022801b000c12585730006091c18c824b06be03945de97c91bee019403881a52345002607e80078496000c004800d003e001c03d81cb001e34543d180130dda04aa009c0030ae6003c00585f3008a158c00f81cb016a1c5c1d1828900222c6a006c009000e01ec125800d00361464001800f0ae6002c02289c30086434a006c07b000e00241258247001a003e00181cb000215ccab981ef237a28dc1ef8dae801b000c0e587c9001a397c666842f02ce01ac30e8b58801b000c0e58573001617cc05d81e10cd1002e00181cb085e059c1ef838a8013001c08180030496001c00580091f320f7486b400b800601ec003824b0016006c13d836704ce003448a80030a0e1bb43d18c71066224ec03682d8801b000c3d1801b0ae6158c006949316aa07ac2dc80450be6004414b86851316361c58d400d8f460032005c0030496001c005801b0a32546c02690d28017000c0038319059e091c125827b06ce0c6c0268f9921b2435c861904b0016062a006c0030ac60074088400b9dae18ac3fc93e6800f001c005800100260d3a005c00700f6002c125826080170c5c04940078006092c007800104f6053c2b9856300aa55cc0258abf1bee4d9420481e3080e16ec003800b1ba2099c006906716ba45641ed802f0e42018a003c00100360d9c1338006801f0c5c001824b122a0c44125807b00be0174023804106c2018463880450be61d0423280d9001d01060238311049601d402b8041111a0e5c02840758d36092c638405d8006158c02e80750be6524c3a087370f6252fc32689a080eb04441b0806080bb1a6c08880570b0e017202fc311049601ec00d869b00be5bac638405f800605f4106801b0d36017c1b382f710c202c46388333273201dc273807480ef000c2cf897b05b101d6048828f0d36223400c861d1a722c8c6d48da3185a338c101819280bf000c9ed856300be0442037c20d0146024a02ec003235a3efc1ef91b480ab000c7e191bb07be46c2028c0030269013e0018f6f027627a45058bb4807f0d4c1a28aec801300241dc403386362dca003c04b000d00ae00190631f82435c8a89165018e467a011c0031f89006600191bc801b000c0b54007841a0d042d6400380f6000c01980070002003411180190242008c30c4007800e088c2ec8121005500ce11180030c2e0944006807b0047001c11182a700b9006600380c2801b000c03d8007002a0064006813105820aec90b400d80f6001c00a8003003200ac01185f3009600041118003002a00341284023800e05e493c40198446000c00a82510046088c003807b267a17cc05c804b00020054019801f003100ce111800700f64cf42f980b90d361ec4a5f826b0206228c2eb824280470054001807b000e088c1ee803717fe0adc16285f3008a3f7c7cd800100963f8409193d3297e3f8c0e184ab08a50036006807f0033045450e81eb2b4222d40e187d104850036003869b29521d04135855b108d000e006824f00f6001c0118019006601ec003822300062c9c098800100a9000e03d800707ae013c31b8002803309ec011824f00f6001c00c803f006700e401982bb00023f6c7f083d31fc900fe03d8007007e0004028813100ab0aec91683d52475014601f800100f6013e003888107ae0f7c15d922a807f01ec003800307ae287a00cc023001a093c00c805500f601bc028803f07a6013a037c00705a9015601f805500f6001c1ea83df1805015603d80070446044cb29403f9d7200fc00d8e5e807f0594afc4023808e01ec0069573007e008c027824f07b201460038146809f001c0a08fa6807f0034ab98023049e01ec003822307ba0f6cb294023801a091c00386ed1cbe006c3b28023012500ce0038039058e0aec7cd4023801a011400b867f1cbe006c3f3800f9d721bb4016883f2f222d94225400d80f6093c006800f003300041a7400f800e088c49e400d808e01ec00c802d049e001c111800d001e000430a813307be19c200cc0070319003e1278247001a012c003800f287600640118033001a50ec000960b2bf100ce00684070306012c04f8001005a0e24be480331386041467483c0806740f43c790b680471e9c000824f01fe11bc0698779146a384a00cc001005a0d940bb940f283e0ca418c400f849e099c0068019029e012c007897108a237dc0068001005a101c2188023208e00cc06587e526e62622011c3dd07b240f2007c00d1bee00340a78019157e01ec01680070446112c03b83c2801b01ec003822318e1001e003800f00460034003c27b000e1a1400b800e804717cc01140178fc2005ca544007800e00360078015007e00340d3807b044624ac61a838a801b01ec00780150e9a24ac2ef4007801e069c01f800d06260b3c016800f002a088c99880cb0fca1fc4028800704ce091c03d804f01ca2ef4501400d807e00b40288319000e003c00a826700c20f1c00e87a3001900762ce829d003a13fa021c04307f50146007827100a200fc18896eb000e0154106817d00bf35d42c885c70769015601f802d001e0c441338061001b003c18d836106be015c4468397241a4ca400690bc80a3001c0078015078d001e01f802d001e1d340038311029a0554b7589df03e201440be8055017a017c58d890d00ee167c225405f802a0c3202ad6852dda2cac1574051807e) (ReplayFast.packedGroup 5 0x11404740118022003c02f4011806a003c008400b8002008400280070686009400a825104661464001802d071a541c04f80550096002a012c5190081004600e802307ae009a000c001000e004402e801784a25614001401180020014003802904a21bec001804f008a0e32000c0070022000405c84dd00b61a1400b803500850046002800704f6099c0088995003a009400a803387a2009a012c15b0019004603d8001000e00cc00a8121004a0042019c00704ce09ec03d8001000a14449c680430a6a056c032402f804a00aa002c005000e00cc3d1820d0a1a0fb402480a3005d00ce00280070066142c000803b00a20054090800880a3142c128804d8e460142019c00500c2228200cc8f505fa123456f4005800a000402e80050002001c0278003013e0e34128400580f6041c003815d00c6001400a813f02425744124826704f602ac068847710d6166c6dd81e5055a42040198018802306dc0264005800a001c03d826704f6010c03394932952004434689b880cf041c032c477001a0f7409e4063800e057446880bf041a351405581571126046c4dc4061822a010202fc03709e6009a02ec015008100b612882a70005001e016824f000d015ea8e835306a22d6a001c0030ac50156001806680a3000c16c404f800615ca026c00322d9012e001889e8087000c48a4041800658ca017c003232900ae00180a8804f000c8b54023800645ca00ec0031f61006600191548027000426e807b00b6541c159400f8b060c04b1f400d800600dc8b9917522aa417c3ca85db01c5002e01880b3178e2f2c6198b988013000c0dc80aa800f01ec004800d000e092c000800f0a321bb4005400f8002006c72f800b800604ac0e540078496000c0068009000e01ec2b98563001e0efc6238019001617cc027400f800615cc0068009000e01ec0078b310d36546c00589570ce1003e00185730036082c34d800b01c237dc02586cd12cd0036001824b122a000c006800f0de21bb403d8001000e092c00480130a2200ec1af801d09ce06bc16c8c710626060200ec001114a131cb4040138006011c3768001049631c40098577121a0b62009c41d06265baa007c007001a092c004807b00aa000c12585730ac600641df827b06be4cc4009800f0bba2cdc41f8045048e5d7c218845100560f64013400f8006092c2b98563001e006645a95a126ca012c04f8c210b7619241da401380060d7c13d824b0ac615cc1df8b3900261b9c2f9949316aa07ac022801101020ed2009c24b001f000c189857300c20442006c24b0012001c18c8247001a0d7c28c800301ca5454b17400d800e0024006824b07d6))) (q (ReplayFast.packedGroup 4 0x9dc13a8007000a006c0018037001200340358057001608e2006c01b199a002c01f8aff069a2b8a005c20b1c060a1ca1b400380060cda002c0030002093403d8275000e002c01b8009000a08041fd806b01ea5d5c57e808915150016002800b801e000e000824d00f6099413b8275000e007c00183ed0016003401b8009002201ac0098aff16822cbc0398b248023015c008823880270d341a98ccd15c6004610588e1286d003617d848b1705002e12682451246130470c4003800209d400f8003000b0164003800104ea0934004800500f50026093803680070fec004800104ea01ec122824d000601ac0414009800209d403d801f0012002c01884891791002e1828d4b02922bfa004c00100f609d401c800586a6061a001c01f00b2007c0018005199a01ac02b4005803e1284001c03906a633344ce8357007900060008005000e002400a807b001600440018251071a027c022806908ee0f7c19b802280170024003800b0026002400a8007000a002c023810704ce0cdc0064011802a15c400b400b80120054003825100020fb40264009808200240028007066e002a004c0070012002e019801c80130004004805300550026003800107da365c090800500120244017848b12c900060008005000e002c008801500260944001838d013e) (q (ReplayFast.packedGroup 2 0x2e1068119198e01bc28687a300924982004c00104ea001c12680050012000c08f8d14800b000413a8007000608bc118824500f6099413b8279000a006c00f8019074e16cc0528858800b000413a80070006047c12680051a2a083408c8cc700de14343d1804913790016126812880070004126807b04ca) (ReplayFast.packedGroup 0 0x8275000e000c12680050016002400f8093135d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36142 : (runProg 6 (evenMask 217) (s36142,get4 s36142 0) p36142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h58 h68 h84 h86 h88 h90 h104 h106
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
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
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36142 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,(R Z6831 u68 68),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),Z4606,Z7450,(R u15 Z765 15)⟩,⟨Z1920,Z5137,Z1920,Z1920⟩,⟨(R u49 Z2610 49),(R Z5987 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3832,(R Z6981 u58 58),(R u65 Z226 65)⟩,⟨(R u86 Z1119 86),(R Z4749 u72 72),Z7691,(R u86 Z1119 86)⟩,⟨(R u40 Z2044 40),(R Z5523 u90 90),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2943 113),Z6174,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4078 u96 96),Z7114,(R Z507 u106 106)⟩,⟨Z1401,(R Z4868 u72 72),(R Z7811 u58 58),Z1401⟩,⟨(R u36 Z2260 36),Z5679,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3124,(R Z6491 u58 58),Z3124,Z3124⟩⟩,⟨⟨Z669,(R Z4388 u90 90),(R Z7247 u58 58),Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4987,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2397 u106 106),(R Z5814 u120 120),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3259 127),(R Z6711 u58 58),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R Z6852 u68 68),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4660 u106 106),Z7584,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1937 40),Z5168,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u84 Z2682 84),(R Z6022 u68 68),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u86 Z281 86),Z3880,Z7010,(R u86 Z281 86)⟩,⟨Z1261,(R (R Z4801 u72 72) u87 87),(R Z7726 u58 58),Z1261⟩,⟨(R Z2130 u106 106),(R Z5553 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6242,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4134 u90 90),Z7132,(R u79 Z550 79)⟩,⟨Z1455,(R (R (R Z4886 u72 72) u106 106) u120 120),Z7846,Z1455⟩,⟨Z2319,(R (R Z5718 u96 96) u106 106),Z2319,Z2319⟩,⟨Z3177,Z6554,Z3177,Z3177⟩⟩,⟨⟨Z704,Z4436,Z7270,Z704⟩,⟨(R Z1761 u100 100),Z5023,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2493,(R (R Z5840 u106 106) u120 120),Z2493,Z2493⟩,⟨(R u127 Z3293 127),(R Z6738 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R Z6879 u68 68),(R u1 Z45 1)⟩,⟨(R u84 Z953 84),(R Z4697 u120 120),(R Z7631 u58 58),(R u84 Z953 84)⟩,⟨Z1969,(R Z5191 u120 120),Z1969,Z1969⟩,⟨(R u113 Z2745 113),Z6070,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z3990 u72 72) u87 87),(R Z7036 u58 58),(R u40 Z366 40)⟩,⟨Z1299,(R (R (R Z4819 u72 72) u90 90) u106 106),Z7746,Z1299⟩,⟨Z2189,(R Z5580 u90 90),Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6326,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z588,(R Z4178 u120 120),(R Z7166 u58 58),Z588⟩,⟨Z1499,(R (R Z4902 u72 72) u120 120),Z1499,Z1499⟩,⟨Z2349,(R (R Z5740 u96 96) u120 120),Z2349,Z2349⟩,⟨Z3216,Z6619,Z3216,Z3216⟩⟩,⟨⟨Z722,Z4484,Z7296,Z722⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5048 u120 120),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u113 Z2528 113),Z5858,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3376,(R Z6761 u68 68),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,Z6909,(R u65 Z129 65)⟩,⟨(R u86 Z1059 86),(R Z4728 u120 120),Z7657,(R u86 Z1059 86)⟩,⟨(R Z2027 u104 104),(R (R Z5500 u87 87) u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2806,Z6123,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),(R Z4026 u72 72),(R Z7067 u58 58),(R u65 Z450 65)⟩,⟨Z1364,(R Z4837 u72 72),(R Z7768 u58 58),Z1364⟩,⟨(R u36 Z2244 36),(R (R Z5635 u106 106) u120 120),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3107,Z6438,Z3107,Z3107⟩⟩,⟨⟨(R Z617 u68 68),(R Z4350 u87 87),Z7216,(R Z617 u68 68)⟩,⟨(R u86 Z1535 86),(R Z4966 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2365,(R Z5796 u106 106),Z2365,Z2365⟩,⟨(R u63 Z3237 63),Z6682,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4528 u96 96) u106 106),(R Z7396 u58 58),(R u79 Z747 79)⟩,⟨Z1871,(R (R Z5108 u90 90) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2547 49),Z5915,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R Z6813 u68 68),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,(R Z6837 u68 68),(R u1 Z9 1)⟩,⟨(R u79 Z785 79),Z4616,Z7480,(R u79 Z785 79)⟩,⟨(R u40 Z1925 40),(R Z5144 u96 96),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2624 113),(R Z5995 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,Z6990,(R u65 Z237 65)⟩,⟨Z1142,(R Z4756 u72 72),Z7695,Z1142⟩,⟨(R u40 (R u36 Z2048 36) 40),(R (R Z5529 u90 90) u120 120),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u113 Z2953 113),Z6191,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4092,Z7118,(R (R Z511 u90 90) u106 106)⟩,⟨Z1410,(R Z4872 u72 72),(R Z7817 u58 58),Z1410⟩,⟨Z2275,(R Z5692 u106 106),Z2275,Z2275⟩,⟨(R u63 Z3139 63),Z6519,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z683,(R Z4400 u90 90),Z7252,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4995 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5820 u106 106) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z6720 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z6858 u68 68),(R u65 Z32 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4666 u106 106),Z7588,(R (R Z887 u20 20) u22 22)⟩,⟨Z1941,(R Z5174 u106 106),Z1941,Z1941⟩,⟨(R u49 Z2706 49),(R (R Z6027 u58 58) u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z291,Z3884,Z7014,Z291⟩,⟨Z1280,(R (R (R Z4806 u72 72) u87 87) u106 106),Z7730,Z1280⟩,⟨Z2135,(R Z5558 u90 90),Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6254,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4146 u96 96),(R Z7136 u58 58),(R u79 Z557 79)⟩,⟨Z1468,(R Z4890 u72 72),(R Z7851 u58 58),Z1468⟩,⟨Z2328,(R Z5724 u96 96),Z2328,Z2328⟩,⟨(R Z3199 u58 58),Z6560,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z709,Z4452,Z7281,Z709⟩,⟨Z1808,Z5027,Z1808,Z1808⟩,⟨Z2503,(R Z5845 u106 106),Z2503,Z2503⟩,⟨Z3320,(R Z6744 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R (R Z6883 u58 58) u68 68),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4702,Z7640,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1973 u104 104),(R (R (R Z5420 u87 87) u90 90) u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2776 u22 22),Z6087,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3998 u72 72),Z7041,(R u1 Z415 1)⟩,⟨Z1309,(R (R (R Z4823 u72 72) u90 90) u120 120),Z7756,Z1309⟩,⟨Z2218,(R (R Z5585 u90 90) u120 120),Z2218,Z2218⟩,⟨Z3071,Z6338,Z3071,Z3071⟩⟩,⟨⟨Z594,Z4188,Z7170,Z594⟩,⟨Z1504,Z4908,Z1504,Z1504⟩,⟨Z2353,(R Z5748 u96 96),Z2353,Z2353⟩,⟨Z3221,(R Z6627 u58 58),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z728 15),Z4496,Z7332,(R u15 Z728 15)⟩,⟨(R u36 Z1827 36),Z5053,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2532 113),(R Z5863 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R (R Z6778 u58 58) u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3764,Z6921,(R u36 Z148 36)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4736 u72 72) u87 87),Z7674,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2032 40),(R (R Z5506 u87 87) u120 120),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 Z2846 127),Z6131,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z462,(R Z4034 u72 72),(R Z7081 u58 58),Z462⟩,⟨Z1381,(R Z4844 u72 72),Z7783,Z1381⟩,⟨Z2248,Z5643,Z2248,Z2248⟩,⟨Z3111,(R Z6446 u58 58),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4360 u87 87) u120 120),Z7227,(R u15 Z630 15)⟩,⟨Z1553,(R (R Z4972 u90 90) u106 106),Z1553,Z1553⟩,⟨Z2376,(R Z5800 u106 106),Z2376,Z2376⟩,⟨(R u63 Z3242 63),Z6690,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4536 u96 96),(R Z7422 u58 58),(R u79 Z751 79)⟩,⟨Z1894,(R (R Z5112 u90 90) u120 120),Z1894,Z1894⟩,⟨(R u113 Z2569 113),Z5947,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3491,(R Z6818 u68 68),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z6842 u68 68),(R u65 Z19 65)⟩,⟨Z811,Z4632,Z7567,Z811⟩,⟨Z1929,Z5157,Z1929,Z1929⟩,⟨(R u113 Z2635 113),(R Z6007 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3866,Z6995,Z247⟩,⟨Z1236,(R (R Z4761 u72 72) u106 106),(R Z7704 u58 58),Z1236⟩,⟨Z2084,(R (R Z5536 u90 90) u96 96),Z2084,Z2084⟩,⟨Z2961,Z6210,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),Z4106,Z7123,(R u15 Z519 15)⟩,⟨(R u84 Z1428 84),(R (R Z4876 u72 72) u106 106),Z7837,(R u84 Z1428 84)⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5699 u120 120),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u127 Z3153 127),(R Z6531 u58 58),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,(R Z4408 u90 90),(R Z7256 u58 58),Z691⟩,⟨(R u36 Z1723 36),(R Z5006 u96 96),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5829 u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6727 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z6869 u68 68),(R u1 Z37 1)⟩,⟨(R u86 (R u84 Z903 84) 86),Z4678,Z7602,(R u86 (R u84 Z903 84) 86)⟩,⟨Z1955,Z5178,Z1955,Z1955⟩,⟨(R u113 Z2727 113),Z6038,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z300,Z3903,Z7027,Z300⟩,⟨(R Z1286 u90 90),(R (R (R Z4810 u72 72) u87 87) u120 120),Z7737,(R Z1286 u90 90)⟩,⟨Z2141,(R (R Z5568 u90 90) u106 106),Z2141,Z2141⟩,⟨(R u63 Z3036 63),Z6282,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z579,Z4158,(R Z7151 u58 58),Z579⟩,⟨Z1479,(R Z4894 u72 72),Z1479,Z1479⟩,⟨Z2338,(R (R Z5729 u96 96) u120 120),Z2338,Z2338⟩,⟨(R Z3203 u58 58),(R Z6567 u58 58),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z714,Z4464,Z7285,Z714⟩,⟨(R Z1813 u100 100),(R Z5038 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2511 49),(R Z5849 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,(R Z6752 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z6891,(R u1 Z91 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z4712 u120 120),Z7646,(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1977,(R (R Z5440 u87 87) u120 120),Z1977,Z1977⟩,⟨Z2787,Z6095,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4006 u72 72) u96 96),Z7047,(R u1 Z426 1)⟩,⟨Z1343,(R Z4829 u72 72),Z7760,Z1343⟩,⟨Z2229,(R Z5603 u96 96),Z2229,Z2229⟩,⟨(R Z3094 u58 58),Z6407,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z604,(R Z4322 u87 87),Z7185,Z604⟩,⟨Z1512,(R Z4914 u106 106),Z1512,Z1512⟩,⟨Z2357,(R Z5752 u96 96),Z2357,Z2357⟩,⟨Z3225,Z6664,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z734 15),(R Z4504 u120 120),Z7350,(R u15 Z734 15)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z5099 u87 87) u120 120),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2536 113),(R Z5867 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,(R Z6784 u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3774,Z6959,(R u1 Z195 1)⟩,⟨(R u86 Z1111 86),(R (R Z4740 u72 72) u96 96),(R Z7681 u58 58),(R u86 Z1111 86)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R (R Z5510 u90 90) u96 96),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u40 Z2862 40),Z6155,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z478,(R Z4042 u72 72),Z7102,Z478⟩,⟨Z1390,(R (R Z4851 u72 72) u96 96),Z7791,Z1390⟩,⟨Z2252,(R Z5654 u96 96),Z2252,Z2252⟩,⟨Z3116,Z6459,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z646 79),(R Z4370 u90 90),Z7234,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4976 u90 90) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2383,(R Z5804 u120 120),Z2383,Z2383⟩,⟨(R u127 Z3249 127),(R Z6699 u58 58),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4544 u96 96) u120 120),Z7431,(R u79 Z757 79)⟩,⟨Z1900,(R Z5120 u106 106),Z1900,Z1900⟩,⟨(R u113 Z2573 113),(R Z5959 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R Z6823 u68 68),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z6846 u68 68),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4644,Z7576,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1933,(R Z5162 u120 120),Z1933,Z1933⟩,⟨(R u36 Z2655 36),(R Z6015 u68 68),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R Z270 u22 22),Z3875,Z6999,(R Z270 u22 22)⟩,⟨Z1248,(R (R Z4765 u72 72) u120 120),Z7718,Z1248⟩,⟨Z2109,(R (R Z5540 u90 90) u96 96),Z2109,Z2109⟩,⟨(R Z3013 u90 90),Z6226,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4114,(R Z7127 u58 58),(R u79 Z539 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z4881 u72 72),(R Z7842 u58 58),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5705 u120 120),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u127 Z3164 127),Z6546,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R Z4418 u90 90),Z7262,Z695⟩,⟨Z1737,(R Z5010 u96 96),Z1737,Z1737⟩,⟨Z2454,(R Z5835 u120 120),Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R Z6731 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z6875 u68 68),(R u1 Z41 1)⟩,⟨Z936,Z4686,(R Z7622 u58 58),Z936⟩,⟨Z1959,Z5186,Z1959,Z1959⟩,⟨(R u113 Z2738 113),Z6059,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3976 u72 72),Z7031,(R u15 Z320 15)⟩,⟨Z1291,(R (R Z4814 u72 72) u90 90),Z7742,Z1291⟩,⟨Z2149,(R Z5573 u90 90),Z2149,Z2149⟩,⟨(R u127 Z3050 127),Z6302,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z583,Z4170,(R Z7162 u58 58),Z583⟩,⟨Z1494,(R (R Z4898 u72 72) u120 120),Z1494,Z1494⟩,⟨Z2344,(R (R Z5736 u96 96) u106 106),Z2344,Z2344⟩,⟨Z3211,(R Z6599 u58 58),Z3211,Z3211⟩⟩,⟨⟨Z718,(R Z4472 u96 96),(R Z7289 u58 58),Z718⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5043,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u49 Z2524 49),(R Z5854 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z6756 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z113,Z3738,Z6898,Z113⟩,⟨(R Z1046 u22 22),Z4720,Z7650,(R Z1046 u22 22)⟩,⟨Z2019,(R Z5479 u87 87),Z2019,Z2019⟩,⟨(R u86 Z2797 86),Z6106,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4018 u72 72),Z7051,(R u65 Z441 65)⟩,⟨Z1356,(R Z4833 u72 72),Z7764,Z1356⟩,⟨Z2240,Z5619,Z2240,Z2240⟩,⟨Z3099,Z6426,Z3099,Z3099⟩⟩,⟨⟨(R Z613 u68 68),(R Z4336 u87 87),Z7194,(R Z613 u68 68)⟩,⟨(R Z1521 u22 22),(R Z4918 u120 120),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2361,Z5792,Z2361,Z2361⟩,⟨Z3229,(R Z6671 u58 58),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z743 79),(R Z4518 u96 96),(R Z7361 u58 58),(R u79 Z743 79)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z5103 u90 90),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨Z2541,Z5883,Z2541,Z2541⟩,⟨Z3458,(R Z6807 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3816,Z6976,(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4745 u72 72),(R Z7686 u58 58),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u40 Z2040 40),(R (R Z5518 u90 90) u120 120),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2912,Z6163,Z2912,Z2912⟩⟩,⟨⟨Z484,Z4052,Z7108,Z484⟩,⟨Z1395,(R (R Z4855 u72 72) u96 96),Z7804,Z1395⟩,⟨(R u36 Z2256 36),(R (R Z5660 u96 96) u120 120),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3120,Z6483,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4378 u90 90) u96 96),Z7238,(R u79 Z657 79)⟩,⟨(R Z1628 u24 24),Z4982,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2390,Z5810,Z2390,Z2390⟩,⟨(R u127 Z3253 127),(R Z6706 u58 58),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4592,Z7441,(R u15 Z761 15)⟩,⟨Z1912,Z5132,Z1912,Z1912⟩,⟨Z2593,(R Z5970 u68 68),Z2593,Z2593⟩,⟨Z3519,(R Z6827 u68 68),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,(R Z6834 u68 68),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4608,(R Z7452 u58 58),(R u15 Z766 15)⟩,⟨Z1922,(R Z5139 u96 96),Z1922,Z1922⟩,⟨(R u113 Z2621 113),(R Z5990 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,Z6982,(R u65 Z227 65)⟩,⟨(R u86 Z1122 86),(R Z4750 u72 72),Z7692,(R u86 Z1122 86)⟩,⟨(R u40 Z2045 40),(R (R Z5525 u90 90) u106 106),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2946 113),Z6182,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4080 u96 96),Z7115,(R (R Z508 u90 90) u106 106)⟩,⟨Z1404,(R (R Z4869 u72 72) u106 106),Z7813,Z1404⟩,⟨Z2261,(R Z5680 u106 106),Z2261,Z2261⟩,⟨(R u63 Z3127 63),Z6494,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,(R Z4392 u90 90),Z7248,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4988 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2399 u106 106),(R Z5815 u120 120),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3260 127),(R Z6713 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z6853 u68 68),(R u65 Z29 65)⟩,⟨Z864,(R (R Z4662 u106 106) u120 120),Z7585,Z864⟩,⟨(R u40 Z1938 40),(R Z5169 u120 120),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u84 Z2688 84),(R Z6023 u68 68),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z282,Z3881,Z7011,Z282⟩,⟨Z1273,(R (R (R Z4802 u72 72) u87 87) u96 96),Z7727,Z1273⟩,⟨(R Z2131 u106 106),(R Z5554 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,Z6246,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),(R Z4136 u90 90),Z7133,(R u79 Z551 79)⟩,⟨Z1464,(R (R Z4887 u72 72) u106 106),(R Z7847 u58 58),Z1464⟩,⟨Z2321,(R Z5721 u96 96),Z2321,Z2321⟩,⟨Z3192,Z6555,Z3192,Z3192⟩⟩,⟨⟨Z706,Z4440,Z7278,Z706⟩,⟨(R (R Z1762 u100 100) u106 106),Z5024,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2499,(R Z5841 u106 106),Z2499,Z2499⟩,⟨(R u127 Z3296 127),(R Z6739 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,(R (R Z6880 u58 58) u68 68),(R u65 Z66 65)⟩,⟨(R Z969 u87 87),(R Z4698 u120 120),(R Z7632 u58 58),(R Z969 u87 87)⟩,⟨Z1970,Z5192,Z1970,Z1970⟩,⟨Z2750,Z6082,Z2750,Z2750⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z3994 u72 72) u90 90),Z7037,(R Z374 u24 24)⟩,⟨Z1300,(R (R Z4820 u72 72) u90 90),(R Z7747 u58 58),Z1300⟩,⟨Z2209,(R (R Z5581 u90 90) u120 120),Z2209,Z2209⟩,⟨(R u127 Z3062 127),Z6330,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z589,(R Z4180 u120 120),Z7167,Z589⟩,⟨Z1500,(R Z4903 u72 72),Z1500,Z1500⟩,⟨Z2350,(R (R Z5744 u96 96) u120 120),Z2350,Z2350⟩,⟨Z3217,Z6622,Z3217,Z3217⟩⟩,⟨⟨Z723,Z4490,(R Z7306 u58 58),Z723⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5049,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u113 Z2529 113),Z5859,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z6762 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,Z6914,(R u65 Z130 65)⟩,⟨(R Z1075 u87 87),Z4730,(R Z7659 u58 58),(R Z1075 u87 87)⟩,⟨(R Z2028 u104 104),(R Z5501 u87 87),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2814 63),Z6126,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4028 u72 72),Z7069,(R u65 Z452 65)⟩,⟨Z1366,(R (R Z4838 u72 72) u96 96),Z7770,Z1366⟩,⟨Z2245,(R Z5636 u106 106),Z2245,Z2245⟩,⟨Z3108,Z6439,Z3108,Z3108⟩⟩,⟨⟨Z618,(R Z4354 u87 87),Z7222,Z618⟩,⟨Z1536,(R Z4967 u90 90),Z1536,Z1536⟩,⟨Z2366,(R Z5797 u106 106),Z2366,Z2366⟩,⟨(R u63 Z3238 63),Z6683,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4530 u96 96),(R Z7397 u58 58),(R u79 Z748 79)⟩,⟨Z1873,(R Z5109 u90 90),Z1873,Z1873⟩,⟨(R u49 Z2548 49),Z5931,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R Z6814 u68 68),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R (R Z6838 u58 58) u68 68),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z4620,(R Z7482 u58 58),(R u79 Z788 79)⟩,⟨(R u40 Z1926 40),(R (R Z5145 u96 96) u120 120),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2632 113),(R Z5996 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R Z6991 u58 58),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R (R Z4757 u72 72) u96 96),(R Z7696 u58 58),(R Z1153 u24 24)⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z5531 u90 90),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u113 Z2955 113),Z6194,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R Z4096 u106 106),Z7119,Z512⟩,⟨Z1413,(R (R Z4873 u72 72) u120 120),Z7834,Z1413⟩,⟨Z2278,Z5693,Z2278,Z2278⟩,⟨(R u63 Z3140 63),Z6523,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,(R Z4402 u90 90),Z7253,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5001,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5823,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6721 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z6860 u68 68),(R u65 Z34 65)⟩,⟨(R Z888 u20 20),(R Z4668 u106 106),Z7592,(R Z888 u20 20)⟩,⟨Z1942,(R (R Z5175 u106 106) u120 120),Z1942,Z1942⟩,⟨(R u49 Z2707 49),Z6030,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3885,(R Z7015 u58 58),(R u86 Z292 86)⟩,⟨(R Z1282 u90 90),(R (R Z4807 u72 72) u87 87),(R Z7731 u58 58),(R Z1282 u90 90)⟩,⟨Z2137,(R Z5562 u90 90),Z2137,Z2137⟩,⟨(R u63 Z3025 63),Z6262,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z562,(R Z4148 u96 96),Z7141,Z562⟩,⟨Z1470,(R (R Z4891 u72 72) u120 120),(R Z7852 u58 58),Z1470⟩,⟨Z2329,(R (R Z5725 u96 96) u106 106),Z2329,Z2329⟩,⟨(R Z3200 u58 58),Z6562,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z710,Z4456,(R Z7282 u58 58),Z710⟩,⟨Z1809,(R Z5029 u106 106),Z1809,Z1809⟩,⟨(R Z2504 u104 104),(R Z5846 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3321,(R Z6745 u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,Z6884,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4704,Z7641,(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z1974 u104 104),(R (R (R Z5424 u87 87) u90 90) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2777 u22 22),Z6090,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4000 u72 72),Z7042,(R u1 Z420 1)⟩,⟨(R Z1310 u58 58),(R (R Z4824 u72 72) u90 90),Z7757,(R Z1310 u58 58)⟩,⟨Z2219,Z5594,Z2219,Z2219⟩,⟨Z3091,Z6339,Z3091,Z3091⟩⟩,⟨⟨Z595,(R (R Z4314 u87 87) u90 90),(R Z7171 u58 58),Z595⟩,⟨Z1506,Z4909,Z1506,Z1506⟩,⟨Z2354,(R Z5749 u96 96),Z2354,Z2354⟩,⟨Z3222,Z6654,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z730 15),Z4498,Z7338,(R u15 Z730 15)⟩,⟨(R u36 Z1828 36),(R Z5054 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2533 113),Z5864,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z6781 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3765,Z6930,(R u36 Z159 36)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4737 u72 72) u90 90),(R Z7677 u58 58),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 Z2033 40),(R (R Z5507 u87 87) u120 120),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z2849 127),Z6138,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z471,(R Z4036 u72 72),Z7095,Z471⟩,⟨Z1382,(R Z4847 u72 72),Z7784,Z1382⟩,⟨Z2249,(R Z5647 u120 120),Z2249,Z2249⟩,⟨Z3112,Z6451,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z632 15),(R Z4362 u87 87),Z7228,(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4973 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2377,(R Z5801 u106 106),Z2377,Z2377⟩,⟨(R u63 Z3244 63),Z6691,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4538 u96 96),Z7423,(R u79 Z752 79)⟩,⟨Z1896,(R Z5114 u90 90),Z1896,Z1896⟩,⟨(R u113 Z2570 113),(R Z5954 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3493,(R Z6819 u68 68),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z6843 u68 68),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4636,Z7573,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1930,(R Z5158 u106 106),Z1930,Z1930⟩,⟨(R u113 Z2636 113),(R Z6010 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z262,Z3868,Z6996,Z262⟩,⟨Z1241,(R Z4762 u72 72),Z7708,Z1241⟩,⟨Z2105,(R (R Z5537 u90 90) u96 96),Z2105,Z2105⟩,⟨Z2992,Z6214,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z524 15),Z4108,Z7124,(R u15 Z524 15)⟩,⟨(R u84 Z1429 84),(R Z4877 u72 72),Z7838,(R u84 Z1429 84)⟩,⟨(R Z2291 u106 106),Z5700,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3154 127),Z6535,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,(R (R Z4410 u90 90) u120 120),Z7259,Z692⟩,⟨(R u36 Z1726 36),(R Z5007 u96 96),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5830,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6728 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z6870 u68 68),(R u1 Z38 1)⟩,⟨Z917,Z4680,(R Z7604 u58 58),Z917⟩,⟨Z1956,Z5179,Z1956,Z1956⟩,⟨(R u113 Z2731 113),Z6042,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3939,Z7028,(R u15 Z308 15)⟩,⟨Z1287,(R (R Z4811 u72 72) u87 87),Z7738,Z1287⟩,⟨Z2143,(R (R (R Z5569 u90 90) u106 106) u120 120),Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z6286,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z580,Z4160,Z7159,Z580⟩,⟨Z1480,(R (R Z4895 u72 72) u120 120),Z1480,Z1480⟩,⟨Z2339,(R (R Z5732 u96 96) u106 106),Z2339,Z2339⟩,⟨Z3208,Z6570,Z3208,Z3208⟩⟩,⟨⟨Z715,Z4466,(R Z7286 u58 58),Z715⟩,⟨(R Z1814 u100 100),(R (R Z5039 u106 106) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2514 49),(R (R Z5850 u106 106) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3345,(R Z6753 u68 68),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,Z6893,(R u1 Z100 1)⟩,⟨Z1023,Z4714,Z7647,Z1023⟩,⟨(R u40 Z1978 40),(R (R Z5451 u87 87) u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u86 Z2788 86),(R Z6098 u58 58),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4008 u72 72) u96 96),Z7048,(R u65 Z434 65)⟩,⟨Z1349,(R Z4830 u72 72),Z7761,Z1349⟩,⟨Z2236,(R Z5604 u96 96),Z2236,Z2236⟩,⟨(R Z3095 u58 58),Z6410,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z607,(R (R Z4326 u87 87) u96 96),(R Z7187 u58 58),Z607⟩,⟨Z1513,Z4915,Z1513,Z1513⟩,⟨Z2358,(R Z5789 u106 106),Z2358,Z2358⟩,⟨Z3226,Z6666,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z737 15),Z4506,Z7351,(R u15 Z737 15)⟩,⟨(R u36 Z1832 36),(R Z5100 u87 87),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2537 113),(R Z5869 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z6790 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3794,Z6960,(R u1 Z199 1)⟩,⟨(R u86 Z1112 86),(R Z4742 u72 72),Z7682,(R u86 Z1112 86)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z5512 u90 90),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨Z2870,Z6158,Z2870,Z2870⟩⟩,⟨⟨Z480,(R Z4044 u72 72),Z7104,Z480⟩,⟨Z1392,(R (R (R Z4852 u72 72) u96 96) u106 106),(R Z7793 u58 58),Z1392⟩,⟨(R u36 Z2253 36),(R (R Z5656 u96 96) u106 106),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3117,Z6462,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z647 79),(R Z4371 u90 90),Z7235,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4977 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2384,Z5805,Z2384,Z2384⟩,⟨(R u127 Z3250 127),Z6702,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z758,(R Z4546 u96 96),(R Z7433 u58 58),Z758⟩,⟨Z1901,(R Z5127 u96 96),Z1901,Z1901⟩,⟨(R u113 Z2575 113),(R Z5962 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3500,(R Z6824 u68 68),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z6847 u58 58) u68 68),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4648,(R Z7577 u58 58),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1934,Z5164,Z1934,Z1934⟩,⟨(R u36 Z2661 36),(R Z6018 u68 68),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R Z271 u22 22),Z3876,(R Z7000 u58 58),(R Z271 u22 22)⟩,⟨Z1254,(R Z4766 u72 72),(R Z7722 u58 58),Z1254⟩,⟨Z2121,(R (R Z5541 u90 90) u96 96),Z2121,Z2121⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6230 u58 58),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z543 79),Z4116,Z7128,(R u79 Z543 79)⟩,⟨Z1447,(R (R Z4883 u72 72) u106 106),Z7843,Z1447⟩,⟨Z2295,(R Z5706 u120 120),Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z6547,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4422,(R Z7264 u58 58),Z697⟩,⟨Z1757,(R Z5011 u96 96),Z1757,Z1757⟩,⟨(R u40 Z2465 40),(R Z5836 u120 120),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3273 63),(R Z6735 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R Z6876 u68 68),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z4688,Z7624,(R Z941 u20 20)⟩,⟨Z1960,(R Z5187 u120 120),Z1960,Z1960⟩,⟨(R u113 Z2739 113),Z6062,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3978 u72 72),Z7032,(R u79 Z341 79)⟩,⟨Z1293,(R (R (R Z4815 u72 72) u90 90) u96 96),Z7743,Z1293⟩,⟨Z2151,(R (R Z5574 u90 90) u120 120),Z2151,Z2151⟩,⟨(R u127 Z3051 127),Z6310,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z585,Z4172,Z7163,Z585⟩,⟨Z1495,(R Z4899 u72 72),Z1495,Z1495⟩,⟨Z2345,(R (R Z5737 u96 96) u106 106),Z2345,Z2345⟩,⟨Z3213,Z6610,Z3213,Z3213⟩⟩,⟨⟨Z719,Z4478,Z7290,Z719⟩,⟨(R u36 Z1820 36),(R Z5044 u120 120),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2525 113),Z5855,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R Z6758 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z6899,(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),(R Z4722 u120 120),(R Z7651 u58 58),(R Z1048 u22 22)⟩,⟨Z2022,(R Z5486 u87 87),Z2022,Z2022⟩,⟨(R u86 Z2798 86),Z6110,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4020 u72 72),(R Z7052 u58 58),(R u65 Z446 65)⟩,⟨Z1357,(R Z4834 u72 72),(R Z7765 u58 58),Z1357⟩,⟨Z2241,Z5621,Z2241,Z2241⟩,⟨Z3100,Z6430,Z3100,Z3100⟩⟩,⟨⟨Z614,(R Z4338 u87 87),Z7200,Z614⟩,⟨(R Z1525 u22 22),Z4920,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2362,(R Z5793 u120 120),Z2362,Z2362⟩,⟨(R u63 Z3232 63),Z6674,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4520 u96 96),(R Z7387 u58 58),(R u79 Z744 79)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R (R Z5104 u90 90) u96 96),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u49 Z2542 49),Z5903,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R Z6808 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3817,Z6977,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4746 u72 72),(R Z7687 u58 58),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z5519 u90 90),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u49 Z2927 49),(R Z6166 u58 58),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z486,(R Z4062 u87 87),Z7109,Z486⟩,⟨Z1397,(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z7807 u58 58),Z1397⟩,⟨(R u36 Z2257 36),(R Z5661 u96 96),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3121,Z6484,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4379 u90 90) u96 96),Z7243,(R u79 Z658 79)⟩,⟨Z1629,(R Z4984 u106 106),Z1629,Z1629⟩,⟨Z2394,(R Z5811 u120 120),Z2394,Z2394⟩,⟨(R u127 Z3254 127),(R Z6707 u58 58),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4596 u106 106),(R Z7443 u58 58),(R u15 Z762 15)⟩,⟨Z1913,Z5134,Z1913,Z1913⟩,⟨Z2594,(R Z5978 u68 68),Z2594,Z2594⟩,⟨Z3524,(R (R Z6828 u58 58) u68 68),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3555,(R Z6835 u68 68),(R u1 Z7 1)⟩,⟨(R u15 Z767 15),(R Z4610 u120 120),Z7458,(R u15 Z767 15)⟩,⟨Z1923,(R (R Z5141 u96 96) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2622 113),(R Z5991 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,Z6987,(R u65 Z232 65)⟩,⟨(R u86 Z1127 86),(R (R Z4753 u72 72) u87 87),Z7693,(R u86 Z1127 86)⟩,⟨(R u40 Z2046 40),(R Z5526 u90 90),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2947 113),Z6186,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4086,Z7116,(R (R Z509 u90 90) u106 106)⟩,⟨Z1406,(R Z4870 u72 72),(R Z7814 u58 58),Z1406⟩,⟨(R u36 Z2262 36),(R Z5689 u106 106),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3128 63),Z6495,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z676,(R (R Z4396 u90 90) u106 106),Z7249,Z676⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4989,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2400 u106 106),(R Z5818 u106 106),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3261 127),(R Z6714 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,(R Z6854 u68 68),(R u65 Z30 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4663 u106 106) u120 120),Z7586,(R (R Z885 u20 20) u22 22)⟩,⟨(R u40 Z1939 40),(R Z5172 u106 106),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z6025 u58 58) u68 68),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u86 Z283 86),Z3882,Z7012,(R u86 Z283 86)⟩,⟨Z1274,(R (R Z4804 u72 72) u87 87),Z7728,Z1274⟩,⟨(R Z2133 u106 106),(R Z5555 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3019 63),Z6250,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4140,Z7134,(R u79 Z555 79)⟩,⟨Z1465,(R (R Z4888 u72 72) u106 106),(R Z7848 u58 58),Z1465⟩,⟨Z2326,(R (R Z5722 u96 96) u120 120),Z2326,Z2326⟩,⟨Z3197,Z6558,Z3197,Z3197⟩⟩,⟨⟨Z707,(R Z4444 u106 106),Z7279,Z707⟩,⟨(R Z1763 u106 106),Z5025,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2501 u104 104),(R Z5843 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6742 u68 68),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3701,(R Z6881 u68 68),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4699 u120 120),Z7633,(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z1971 u104 104),(R (R Z5418 u87 87) u90 90),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2753,Z6083,Z2753,Z2753⟩⟩,⟨⟨Z406,(R (R Z3995 u72 72) u90 90),Z7038,Z406⟩,⟨Z1302,(R (R Z4821 u72 72) u90 90),Z7754,Z1302⟩,⟨Z2212,(R Z5583 u90 90),Z2212,Z2212⟩,⟨(R u127 Z3063 127),Z6331,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z590,Z4182,Z7168,Z590⟩,⟨Z1501,(R Z4906 u87 87),Z1501,Z1501⟩,⟨Z2351,(R Z5745 u96 96),Z2351,Z2351⟩,⟨Z3219,Z6623,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z726 15),Z4492,Z7321,(R u15 Z726 15)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5051 u120 120),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2530 113),(R Z5860 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R Z6763 u58 58) u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3762,Z6915,(R Z139 u68 68)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4732,Z7662,(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2029,(R (R Z5503 u87 87) u120 120),Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6127,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z455,(R Z4030 u72 72),Z7070,Z455⟩,⟨Z1369,(R Z4840 u72 72),(R Z7775 u58 58),Z1369⟩,⟨Z2246,Z5638,Z2246,Z2246⟩,⟨Z3109,Z6442,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z621 15),(R Z4356 u87 87),Z7224,(R u15 Z621 15)⟩,⟨(R u86 Z1546 86),(R (R Z4968 u90 90) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2367,(R Z5798 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3239 63),(R Z6686 u58 58),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4532 u96 96),Z7411,(R u79 Z749 79)⟩,⟨Z1892,(R Z5110 u90 90),Z1892,Z1892⟩,⟨(R u49 Z2551 49),Z5939,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,(R Z6815 u68 68),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z6839 u68 68),(R u1 Z16 1)⟩,⟨(R u79 Z791 79),(R Z4624 u106 106),(R Z7485 u58 58),(R u79 Z791 79)⟩,⟨(R u40 Z1927 40),(R Z5146 u96 96),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2633 113),(R Z5998 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,Z6992,(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R Z4759 u72 72),Z7700,(R Z1154 u24 24)⟩,⟨(R u40 Z2050 40),(R (R Z5533 u90 90) u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2956 113),Z6198,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4098,Z7120,(R u15 Z517 15)⟩,⟨(R Z1415 u20 20),(R Z4874 u72 72),Z7835,(R Z1415 u20 20)⟩,⟨Z2287,Z5694,Z2287,Z2287⟩,⟨(R u127 Z3151 127),Z6527,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,(R Z4404 u90 90),Z7254,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5003 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5824,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6722 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R Z6861 u68 68),Z35⟩,⟨(R Z889 u22 22),(R Z4672 u106 106),Z7594,(R Z889 u22 22)⟩,⟨Z1943,(R Z5176 u106 106),Z1943,Z1943⟩,⟨(R u49 Z2718 49),Z6031,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3886,Z7023,(R u86 Z293 86)⟩,⟨(R Z1283 u90 90),(R (R Z4808 u72 72) u87 87),(R Z7732 u58 58),(R Z1283 u90 90)⟩,⟨Z2138,(R (R Z5563 u90 90) u120 120),Z2138,Z2138⟩,⟨(R u63 Z3030 63),Z6274,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z565,Z4154,Z7142,Z565⟩,⟨Z1471,(R Z4892 u72 72),Z1471,Z1471⟩,⟨Z2330,(R Z5727 u96 96),Z2330,Z2330⟩,⟨Z3201,Z6563,Z3201,Z3201⟩⟩,⟨⟨Z712,(R Z4458 u120 120),Z7283,Z712⟩,⟨Z1810,Z5031,Z1810,Z1810⟩,⟨(R Z2505 u104 104),(R (R Z5847 u106 106) u120 120),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3325,(R Z6746 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,Z6889,(R u65 Z71 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4708,(R Z7642 u58 58),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1975,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1975,Z1975⟩,⟨(R Z2778 u22 22),Z6091,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4002 u72 72),Z7043,(R u1 Z423 1)⟩,⟨(R Z1311 u58 58),(R (R Z4825 u72 72) u90 90),(R Z7758 u58 58),(R Z1311 u58 58)⟩,⟨Z2223,(R Z5599 u96 96),Z2223,Z2223⟩,⟨(R Z3092 u58 58),Z6342,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z601,(R (R Z4316 u87 87) u90 90),(R Z7172 u58 58),Z601⟩,⟨Z1507,(R Z4910 u96 96),Z1507,Z1507⟩,⟨Z2355,(R (R Z5750 u96 96) u120 120),Z2355,Z2355⟩,⟨Z3223,Z6655,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z731 15),Z4500,Z7343,(R u15 Z731 15)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5055 u120 120),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u113 Z2534 113),Z5865,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R Z6782 u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3767,(R Z6931 u58 58),(R Z162 u20 20)⟩,⟨(R u86 Z1108 86),(R Z4738 u72 72),Z7679,(R u86 Z1108 86)⟩,⟨(R u40 Z2034 40),(R Z5508 u87 87),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6146,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z472,(R (R Z4038 u72 72) u120 120),Z7096,Z472⟩,⟨Z1388,(R Z4848 u72 72),Z7788,Z1388⟩,⟨(R u36 Z2250 36),Z5648,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3113,Z6454,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z634 15),(R Z4366 u87 87),Z7229,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4974 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2378,Z5802,Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z6695,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4540 u96 96),Z7429,(R u79 Z753 79)⟩,⟨Z1897,Z5115,Z1897,Z1897⟩,⟨(R u113 Z2571 113),(R Z5955 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3495,(R Z6820 u68 68),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z6844 u68 68),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4638 u120 120),Z7574,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1931,Z5160,Z1931,Z1931⟩,⟨Z2645,(R Z6011 u68 68),Z2645,Z2645⟩⟩,⟨⟨(R Z268 u22 22),Z3873,Z6997,(R Z268 u22 22)⟩,⟨Z1242,(R Z4763 u72 72),Z7709,Z1242⟩,⟨Z2107,(R (R Z5538 u90 90) u96 96),Z2107,Z2107⟩,⟨Z3002,Z6218,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z530 15),(R Z4110 u120 120),Z7125,(R u15 Z530 15)⟩,⟨Z1430,(R Z4879 u72 72),(R Z7839 u58 58),Z1430⟩,⟨(R (R Z2292 u100 100) u106 106),Z5703,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u127 Z3162 127),Z6538,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,(R (R Z4411 u90 90) u120 120),Z7260,Z693⟩,⟨(R u36 Z1727 36),(R Z5008 u96 96),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5831,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6729 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z6871 u68 68),(R u1 Z39 1)⟩,⟨Z934,(R Z4682 u120 120),Z7608,Z934⟩,⟨Z1957,Z5183,Z1957,Z1957⟩,⟨(R u113 Z2732 113),Z6050,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3963 u120 120),Z7029,(R u15 Z314 15)⟩,⟨Z1289,(R (R Z4812 u72 72) u87 87),Z7739,Z1289⟩,⟨Z2145,(R (R Z5571 u90 90) u106 106),Z2145,Z2145⟩,⟨(R u127 Z3045 127),(R Z6290 u58 58),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z581,(R Z4164 u106 106),Z7160,Z581⟩,⟨Z1490,(R Z4896 u72 72),Z1490,Z1490⟩,⟨Z2342,(R (R Z5734 u96 96) u106 106),Z2342,Z2342⟩,⟨Z3209,Z6590,Z3209,Z3209⟩⟩,⟨⟨Z716,Z4468,Z7287,Z716⟩,⟨(R Z1815 u100 100),(R Z5040 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2515 49),(R (R Z5851 u106 106) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R Z6754 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,Z6896,(R u1 Z102 1)⟩,⟨Z1037,Z4716,Z7648,Z1037⟩,⟨Z2015,(R (R (R Z5461 u87 87) u96 96) u120 120),Z2015,Z2015⟩,⟨(R u86 Z2789 86),(R Z6099 u58 58),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4014 u72 72),Z7049,(R u65 Z437 65)⟩,⟨Z1350,(R (R Z4831 u72 72) u106 106),(R Z7762 u58 58),Z1350⟩,⟨Z2237,(R (R Z5605 u96 96) u120 120),Z2237,Z2237⟩,⟨Z3096,Z6411,Z3096,Z3096⟩⟩,⟨⟨Z610,(R (R Z4328 u87 87) u96 96),Z7190,Z610⟩,⟨Z1516,Z4916,Z1516,Z1516⟩,⟨Z2359,Z5790,Z2359,Z2359⟩,⟨Z3227,Z6667,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z741 15),Z4510,(R Z7352 u58 58),(R u15 Z741 15)⟩,⟨(R u36 Z1833 36),(R Z5101 u87 87),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2538 113),(R Z5870 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R (R Z6792 u58 58) u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3810,(R Z6970 u58 58),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z4743 u72 72),Z7683,(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u40 Z2038 40),(R (R Z5514 u90 90) u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2871 40),Z6160,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z481,(R Z4046 u72 72),(R Z7106 u58 58),Z481⟩,⟨Z1393,(R (R Z4853 u72 72) u96 96),Z7794,Z1393⟩,⟨Z2254,(R Z5657 u96 96),Z2254,Z2254⟩,⟨Z3118,Z6475,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z648 79),(R Z4374 u90 90),Z7236,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4978 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2388,Z5807,Z2388,Z2388⟩,⟨(R u127 Z3251 127),Z6703,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4548 u96 96),Z7436,(R u15 Z759 15)⟩,⟨Z1906,Z5129,Z1906,Z1906⟩,⟨(R u113 Z2576 113),(R Z5966 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3506,(R Z6825 u68 68),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z6850 u68 68),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4652 u106 106),Z7578,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1935 40),(R Z5165 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u36 Z2664 36),(R Z6019 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z272 u22 22),Z3878,Z7006,(R Z272 u22 22)⟩,⟨Z1259,(R Z4767 u72 72),Z7723,Z1259⟩,⟨Z2125,(R Z5551 u90 90),Z2125,Z2125⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6231 u58 58),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4120,Z7129,(R u79 Z544 79)⟩,⟨Z1452,(R (R Z4884 u72 72) u106 106),Z7844,Z1452⟩,⟨Z2300,Z5707,Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6550,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,(R Z4426 u96 96),Z7268,Z702⟩,⟨(R (R Z1759 u100 100) u106 106),Z5021,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2477,(R Z5838 u106 106),Z2477,Z2477⟩,⟨(R u63 Z3274 63),(R Z6736 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R (R Z6877 u58 58) u68 68),(R u1 Z43 1)⟩,⟨(R u84 Z951 84),Z4692,(R Z7626 u58 58),(R u84 Z951 84)⟩,⟨Z1967,Z5189,Z1967,Z1967⟩,⟨(R u113 Z2743 113),Z6063,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3979 u72 72),(R Z7033 u58 58),(R u79 Z344 79)⟩,⟨Z1294,(R (R Z4817 u72 72) u90 90),Z7744,Z1294⟩,⟨Z2154,(R Z5577 u90 90),Z2154,Z2154⟩,⟨(R u127 Z3056 127),Z6311,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z586,Z4174,Z7164,Z586⟩,⟨Z1496,(R Z4900 u72 72),Z1496,Z1496⟩,⟨Z2347,(R Z5738 u96 96),Z2347,Z2347⟩,⟨Z3214,Z6611,Z3214,Z3214⟩⟩,⟨⟨Z720,Z4480,(R Z7291 u58 58),Z720⟩,⟨(R u36 Z1821 36),Z5045,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2526 113),Z5856,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3373,(R Z6759 u68 68),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z6900 u58 58),(R u65 Z127 65)⟩,⟨(R u86 Z1057 86),(R Z4724 u120 120),Z7655,(R u86 Z1057 86)⟩,⟨(R Z2024 u104 104),(R (R (R Z5491 u87 87) u106 106) u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u86 Z2799 86),Z6118,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4022 u72 72) u106 106),Z7057,(R u65 Z447 65)⟩,⟨Z1361,(R (R Z4835 u72 72) u120 120),Z7766,Z1361⟩,⟨Z2242,Z5623,Z2242,Z2242⟩,⟨Z3101,Z6431,Z3101,Z3101⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4342 u87 87) u106 106),(R Z7201 u58 58),(R Z615 u68 68)⟩,⟨(R Z1526 u22 22),(R (R Z4952 u87 87) u90 90),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2363,Z5794,Z2363,Z2363⟩,⟨(R u63 Z3233 63),Z6679,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4524 u96 96),(R Z7391 u58 58),(R u79 Z745 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5106 u90 90),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u49 Z2544 49),Z5907,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,(R Z6809 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3823,Z6979,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4747 u72 72),Z7688,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5520 u90 90),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u49 Z2932 49),(R Z6167 u58 58),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z496,(R Z4067 u90 90),Z7112,Z496⟩,⟨Z1398,(R (R Z4857 u72 72) u96 96),Z7809,Z1398⟩,⟨Z2258,(R Z5662 u96 96),Z2258,Z2258⟩,⟨Z3122,Z6486,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4380 u90 90) u96 96),Z7244,(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z4985,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2395 u106 106),Z5812,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3256 127),(R Z6708 u58 58),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4600,Z7444,(R u15 Z763 15)⟩,⟨Z1918,(R Z5135 u120 120),Z1918,Z1918⟩,⟨(R u49 Z2598 49),(R Z5982 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R Z6829 u68 68),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R Z6836 u68 68),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),(R Z4612 u120 120),Z7466,(R u15 Z768 15)⟩,⟨Z1924,(R Z5142 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2623 113),(R Z5994 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,Z6989,(R u65 Z233 65)⟩,⟨Z1141,(R (R Z4754 u72 72) u90 90),Z7694,Z1141⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5528 u90 90),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u113 Z2952 113),Z6190,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4088,(R Z7117 u58 58),(R (R Z510 u90 90) u106 106)⟩,⟨Z1407,(R Z4871 u72 72),(R Z7816 u58 58),Z1407⟩,⟨Z2274,(R (R Z5690 u106 106) u120 120),Z2274,Z2274⟩,⟨(R u63 Z3137 63),Z6514,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z682,(R Z4398 u90 90),Z7251,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4991 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,(R Z5819 u106 106),Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R Z6719 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,(R (R Z6855 u58 58) u68 68),(R u65 Z31 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4664 u106 106) u120 120),(R Z7587 u58 58),(R (R Z886 u20 20) u22 22)⟩,⟨(R u40 Z1940 40),(R Z5173 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2700,(R (R Z6026 u58 58) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u86 Z290 86),Z3883,Z7013,(R u86 Z290 86)⟩,⟨Z1277,(R (R Z4805 u72 72) u87 87),(R Z7729 u58 58),Z1277⟩,⟨(R Z2134 u106 106),(R (R Z5556 u90 90) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3023 63),Z6251,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4142,Z7135,(R u79 Z556 79)⟩,⟨Z1467,(R Z4889 u72 72),(R Z7850 u58 58),Z1467⟩,⟨Z2327,(R Z5723 u96 96),Z2327,Z2327⟩,⟨(R Z3198 u58 58),Z6559,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z708,Z4448,Z7280,Z708⟩,⟨Z1785,(R Z5026 u120 120),Z1785,Z1785⟩,⟨(R Z2502 u104 104),(R (R Z5844 u106 106) u120 120),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3317,(R Z6743 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R (R Z6882 u58 58) u68 68),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4700 u120 120),Z7638,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1972 u104 104),(R (R Z5419 u87 87) u90 90),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2767,Z6086,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3996 u72 72) u90 90),Z7040,(R u1 Z414 1)⟩,⟨Z1305,(R (R Z4822 u72 72) u90 90),Z7755,Z1305⟩,⟨Z2217,(R (R Z5584 u90 90) u120 120),Z2217,Z2217⟩,⟨Z3068,Z6334,Z3068,Z3068⟩⟩,⟨⟨Z591,Z4184,(R Z7169 u58 58),Z591⟩,⟨Z1503,(R Z4907 u90 90),Z1503,Z1503⟩,⟨Z2352,(R (R Z5747 u96 96) u120 120),Z2352,Z2352⟩,⟨Z3220,(R Z6626 u58 58),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z727 15),Z4494,(R Z7331 u58 58),(R u15 Z727 15)⟩,⟨(R u36 Z1826 36),Z5052,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2531 113),(R Z5861 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z6773 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z146,Z3763,(R Z6916 u58 58),Z146⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4733 u72 72),Z7673,(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z5505 u87 87),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u63 Z2826 63),Z6130,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,(R Z4032 u72 72),Z7071,Z459⟩,⟨Z1371,(R (R Z4842 u72 72) u106 106),Z7782,Z1371⟩,⟨(R u36 Z2247 36),Z5639,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3110,Z6443,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4358 u87 87) u120 120),(R Z7226 u58 58),(R u15 Z622 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z4970 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2368,(R (R Z5799 u106 106) u120 120),Z2368,Z2368⟩,⟨(R u63 Z3241 63),(R Z6687 u58 58),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4534 u96 96),Z7412,(R u79 Z750 79)⟩,⟨Z1893,(R Z5111 u90 90),Z1893,Z1893⟩,⟨(R u113 Z2568 113),Z5943,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3489,(R (R Z6817 u58 58) u68 68),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z6840 u68 68),(R u1 Z18 1)⟩,⟨(R (R Z810 u72 72) u96 96),Z4628,(R Z7487 u58 58),(R (R Z810 u72 72) u96 96)⟩,⟨(R u40 Z1928 40),(R Z5147 u96 96),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2634 113),(R Z5999 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3864,Z6993,Z244⟩,⟨Z1235,(R Z4760 u72 72),Z7702,Z1235⟩,⟨Z2083,(R (R (R Z5535 u90 90) u96 96) u106 106),Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6202,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4100,Z7122,(R u15 Z518 15)⟩,⟨(R Z1418 u20 20),(R Z4875 u72 72),(R Z7836 u58 58),(R Z1418 u20 20)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5695 u120 120),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3152 127),(R Z6530 u58 58),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,(R Z4406 u90 90),Z7255,Z690⟩,⟨Z1712,(R (R Z5005 u96 96) u106 106),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5825 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6726 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R (R Z6862 u58 58) u68 68),(R u1 Z36 1)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4676,(R Z7596 u58 58),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1944,(R Z5177 u106 106),Z1944,Z1944⟩,⟨(R u49 Z2719 49),Z6034,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z295 u72 72),(R Z3895 u72 72),(R Z7026 u58 58),(R Z295 u72 72)⟩,⟨(R Z1285 u90 90),(R (R Z4809 u72 72) u87 87),Z7736,(R Z1285 u90 90)⟩,⟨Z2140,(R (R Z5567 u90 90) u106 106),Z2140,Z2140⟩,⟨(R u63 Z3031 63),Z6278,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z567,Z4156,(R Z7144 u58 58),Z567⟩,⟨Z1478,(R Z4893 u72 72),Z1478,Z1478⟩,⟨Z2331,(R Z5728 u96 96),Z2331,Z2331⟩,⟨(R Z3202 u58 58),(R Z6566 u58 58),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z713,(R Z4460 u120 120),Z7284,Z713⟩,⟨(R Z1812 u100 100),(R Z5036 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2510 49),(R Z5848 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3326,(R (R Z6747 u58 58) u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3718,Z6890,(R Z87 u68 68)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4710 u120 120),Z7643,(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z1976 u104 104),(R (R Z5430 u87 87) u90 90),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2779 u22 22),Z6094,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4004 u72 72),Z7044,(R u1 Z424 1)⟩,⟨Z1341,(R (R Z4827 u72 72) u96 96),Z7759,Z1341⟩,⟨Z2224,(R (R Z5601 u96 96) u106 106),Z2224,Z2224⟩,⟨(R Z3093 u58 58),(R Z6346 u58 58),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z603,(R Z4318 u87 87),Z7177,Z603⟩,⟨Z1510,Z4912,Z1510,Z1510⟩,⟨Z2356,(R (R Z5751 u96 96) u120 120),Z2356,Z2356⟩,⟨Z3224,Z6663,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),(R Z4502 u120 120),Z7345,(R u15 Z732 15)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R (R Z5088 u87 87) u90 90),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u113 Z2535 113),(R Z5866 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,(R Z6783 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z194,Z3773,Z6934,Z194⟩,⟨(R u86 Z1110 86),(R Z4739 u72 72),Z7680,(R u86 Z1110 86)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5509 u90 90),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z2860,Z6150,Z2860,Z2860⟩⟩,⟨⟨Z475,(R (R Z4040 u72 72) u120 120),Z7097,Z475⟩,⟨Z1389,(R (R Z4850 u72 72) u96 96),(R Z7790 u58 58),Z1389⟩,⟨(R u36 Z2251 36),(R Z5650 u120 120),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3114,Z6455,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z645 79),(R Z4368 u87 87),Z7233,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4975 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2382,Z5803,Z2382,Z2382⟩,⟨(R u127 Z3248 127),(R Z6698 u58 58),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4542 u96 96) u120 120),Z7430,(R u79 Z754 79)⟩,⟨Z1899,(R Z5116 u96 96),Z1899,Z1899⟩,⟨(R u113 Z2572 113),(R Z5958 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,(R Z6821 u68 68),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R Z6845 u68 68),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4640 u120 120),Z7575,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,Z5161,Z1932,Z1932⟩,⟨Z2647,(R Z6014 u68 68),Z2647,Z2647⟩⟩,⟨⟨Z269,Z3874,Z6998,Z269⟩,⟨Z1247,(R Z4764 u72 72),Z7710,Z1247⟩,⟨Z2108,(R (R (R Z5539 u90 90) u96 96) u120 120),Z2108,Z2108⟩,⟨(R Z3012 u106 106),Z6222,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4112 u120 120),Z7126,(R u15 Z531 15)⟩,⟨(R u84 Z1440 84),(R (R Z4880 u72 72) u120 120),(R Z7841 u58 58),(R u84 Z1440 84)⟩,⟨(R Z2293 u100 100),Z5704,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3163 127),Z6539,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,(R (R Z4412 u90 90) u120 120),Z7261,Z694⟩,⟨Z1729,(R (R Z5009 u96 96) u120 120),Z1729,Z1729⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5832 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z6730 u58 58) u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R (R Z6873 u58 58) u68 68),(R u1 Z40 1)⟩,⟨Z935,(R Z4684 u120 120),(R Z7611 u58 58),Z935⟩,⟨Z1958,(R Z5184 u120 120),Z1958,Z1958⟩,⟨(R u113 Z2733 113),Z6054,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3974 u72 72),(R Z7030 u58 58),(R u15 Z317 15)⟩,⟨Z1290,(R (R Z4813 u72 72) u90 90),(R Z7740 u58 58),Z1290⟩,⟨Z2147,(R Z5572 u90 90),Z2147,Z2147⟩,⟨(R u127 Z3049 127),Z6298,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z582,Z4168,Z7161,Z582⟩,⟨Z1491,(R Z4897 u72 72),Z1491,Z1491⟩,⟨Z2343,(R (R (R Z5735 u96 96) u106 106) u120 120),Z2343,Z2343⟩,⟨Z3210,Z6591,Z3210,Z3210⟩⟩,⟨⟨Z717,(R Z4470 u96 96),Z7288,Z717⟩,⟨Z1817,Z5042,Z1817,Z1817⟩,⟨(R u49 Z2518 49),Z5853,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3353,(R Z6755 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z6897,(R u1 Z104 1)⟩,⟨Z1038,Z4718,Z7649,Z1038⟩,⟨Z2016,(R (R Z5478 u87 87) u120 120),Z2016,Z2016⟩,⟨Z2796,Z6102,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),(R Z4016 u72 72),Z7050,(R u65 Z440 65)⟩,⟨Z1355,(R Z4832 u72 72),Z7763,Z1355⟩,⟨Z2238,(R Z5606 u96 96),Z2238,Z2238⟩,⟨(R Z3097 u58 58),Z6418,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4334 u87 87),Z7191,(R Z612 u68 68)⟩,⟨Z1519,Z4917,Z1519,Z1519⟩,⟨Z2360,Z5791,Z2360,Z2360⟩,⟨Z3228,(R Z6670 u58 58),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z742 79),Z4512,Z7354,(R u79 Z742 79)⟩,⟨(R u36 Z1834 36),(R Z5102 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2540 113),(R Z5872 u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z6806 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3813,Z6972,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z4744 u72 72) u106 106),(R Z7684 u58 58),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u40 Z2039 40),(R Z5517 u90 90),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2881 u24 24),Z6162,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z483,(R Z4048 u72 72),Z7107,Z483⟩,⟨Z1394,(R (R Z4854 u72 72) u96 96),(R Z7795 u58 58),Z1394⟩,⟨Z2255,(R Z5659 u96 96),Z2255,Z2255⟩,⟨Z3119,Z6478,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),(R Z4375 u90 90),(R Z7237 u58 58),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),(R Z4980 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2389,(R Z5808 u120 120),Z2389,Z2389⟩,⟨(R u127 Z3252 127),(R Z6705 u58 58),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4552 u96 96),Z7440,(R u15 Z760 15)⟩,⟨Z1911,(R Z5131 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2577 113),(R Z5968 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3517,(R Z6826 u68 68),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R Z6851 u68 68),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4656 u106 106),Z7583,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1936 40),Z5167,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2669 u20 20),(R Z6020 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z273 u22 22),Z3879,(R Z7008 u58 58),(R Z273 u22 22)⟩,⟨Z1260,(R (R (R Z4799 u72 72) u87 87) u90 90),Z7724,Z1260⟩,⟨Z2128,(R (R Z5552 u90 90) u106 106),Z2128,Z2128⟩,⟨(R (R Z3016 u90 90) u106 106),Z6234,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4130 u87 87),Z7131,(R u79 Z545 79)⟩,⟨Z1454,(R (R Z4885 u72 72) u106 106),(R Z7845 u58 58),Z1454⟩,⟨Z2318,(R Z5717 u96 96),Z2318,Z2318⟩,⟨Z3175,Z6551,Z3175,Z3175⟩⟩,⟨⟨Z703,(R Z4428 u96 96),Z7269,Z703⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5022 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2492,(R Z5839 u106 106),Z2492,Z2492⟩,⟨(R u127 Z3291 127),(R Z6737 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R Z6878 u68 68),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),Z4696,(R Z7629 u58 58),(R u84 Z952 84)⟩,⟨Z1968,(R Z5190 u120 120),Z1968,Z1968⟩,⟨(R u113 Z2744 113),Z6066,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z3980 u72 72),(R Z7035 u58 58),(R (R Z349 u72 72) u87 87)⟩,⟨Z1296,(R (R Z4818 u72 72) u90 90),Z7745,Z1296⟩,⟨(R Z2162 u58 58),(R (R Z5578 u90 90) u120 120),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3057 127),Z6318,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z587,Z4176,Z7165,Z587⟩,⟨Z1497,(R (R Z4901 u72 72) u120 120),Z1497,Z1497⟩,⟨Z2348,(R Z5739 u96 96),Z2348,Z2348⟩,⟨Z3215,Z6618,Z3215,Z3215⟩⟩,⟨⟨Z721,Z4482,(R Z7292 u58 58),Z721⟩,⟨(R u36 Z1822 36),Z5047,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2527 113),(R Z5857 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R Z6760 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z6905,(R u65 Z128 65)⟩,⟨(R u86 Z1058 86),(R Z4726 u120 120),Z7656,(R u86 Z1058 86)⟩,⟨(R Z2025 u104 104),(R (R Z5496 u87 87) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2800 u120 120),Z6122,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4024 u72 72) u106 106),Z7066,(R u65 Z449 65)⟩,⟨Z1362,(R Z4836 u72 72),(R Z7767 u58 58),Z1362⟩,⟨Z2243,(R Z5634 u106 106),Z2243,Z2243⟩,⟨Z3105,Z6434,Z3105,Z3105⟩⟩,⟨⟨(R Z616 u68 68),(R Z4346 u87 87),Z7215,(R Z616 u68 68)⟩,⟨(R u86 Z1534 86),(R (R Z4963 u87 87) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2364,Z5795,Z2364,Z2364⟩,⟨(R u63 Z3235 63),Z6680,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4526 u96 96) u106 106),Z7393,(R u79 Z746 79)⟩,⟨(R u36 Z1838 36),(R Z5107 u90 90),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2545 49),Z5911,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3464,(R Z6812 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3830,Z6980,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4748 u72 72) u120 120),Z7689,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 (R u36 Z2043 36) 40),(R (R Z5521 u90 90) u96 96),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u113 Z2940 113),Z6170,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z506 u90 90),Z4072,Z7113,(R Z506 u90 90)⟩,⟨Z1400,(R (R Z4858 u72 72) u96 96),Z7810,Z1400⟩,⟨(R u36 Z2259 36),Z5676,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3123,(R Z6490 u58 58),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z660 79),(R Z4386 u90 90),Z7245,(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z4986,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2396 u106 106),Z5813,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3257 127),(R Z6710 u58 58),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4604,Z7448,(R u15 Z764 15)⟩,⟨Z1919,Z5136,Z1919,Z1919⟩,⟨(R u49 Z2609 49),(R Z5986 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3540,(R Z6830 u68 68),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36142 ok36142)
