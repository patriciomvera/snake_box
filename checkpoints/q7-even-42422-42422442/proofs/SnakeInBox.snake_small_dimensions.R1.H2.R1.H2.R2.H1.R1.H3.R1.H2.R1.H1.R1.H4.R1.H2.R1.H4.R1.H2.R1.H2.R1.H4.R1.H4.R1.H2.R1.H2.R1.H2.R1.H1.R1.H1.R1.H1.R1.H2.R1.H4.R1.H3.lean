import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s29007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 10847144907794660253730) (lf 9371702679952213475356) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 8486466154191170060422) (lf 91268592222216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577847527)) (node (node (lf 110511187370117) (lf 878297595452440606) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884109) (lf 8265006123018195828766) (lf 130304812884109) (lf 130304812884109)) (node (lf 8929188018558074372242) (lf 1163278) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114718383)) (node (node (lf 83417800140907063963435012) (lf 1008913531800387648) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 810742496027377708) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287234073) (lf 140750642741316) (lf 53332287234073) (lf 53332287234073)) (lf 1148553160883421374)) (node (node (lf 101715094462601) (lf 7084261376612771282968) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 1080962874132234292) (lf 12953559197) (lf 12953559197)) (node (lf 12987084341976450695256) (lf 130855172161606) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3178809))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 8264952078723155656732) (lf 7046766631) (lf 7046766631)) (node (lf 110514274869385) (lf 108860778528776) (lf 110514274869385) (lf 110514274869385)) (lf 132506789388457)) (node (node (lf 1155085) (lf 774711505823563816) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 9372026940224896368670) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771141) (lf 129752305074196) (lf 134704738771141) (lf 134704738771141)) (lf 132507124990184)) (node (node (lf 117110136348821) (lf 117653516156995) (lf 117110136348821) (lf 117110136348821)) (node (lf 16577257623) (lf 11543347244) (lf 16577257623) (lf 16577257623)) (node (lf 778333) (lf 140751984918616) (lf 778333) (lf 778333)) (lf 141304291786944)) (node (node (lf 1279072875734867988) (lf 94568200896536) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1564831) (lf 9371900858127027437632) (lf 1564831) (lf 1564831)) (node (lf 942147) (lf 134156391448686) (lf 942147) (lf 942147)) (lf 3408201))) (node (node (node (lf 11074117765) (lf 954852741401444376) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 8855401011470265925660) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996939) (lf 90169349013516) (lf 5167996939) (lf 5167996939)) (lf 7584194637)) (node (node (lf 1171471) (lf 1080958479508570156) (lf 1171471) (lf 1171471)) (node (lf 368681) (lf 7822230227550390878248) (lf 368681) (lf 368681)) (node (lf 65426781003799) (lf 118757322850326) (lf 65426781003799) (lf 65426781003799)) (lf 134706416615604)) (node (node (lf 87421443301511) (lf 1080981565829988419) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416622745) (lf 7379562416274619760686) (lf 12416622745) (lf 12416622745)) (node (lf 794717) (lf 8707908128071660404772) (lf 794717) (lf 794717)) (lf 3408145)) (node (node (lf 122058542669966) (lf 8855301930079440338968) (lf 122058542669966) (lf 122058542669966)) (node (lf 565315) (lf 963886874261880908) (lf 565315) (lf 565315)) (lf 1597603) (lf 3539285))) (node (node (node (lf 10134610055) (lf 864776894858919964) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 7895981169550786134046) (lf 15772000427) (lf 15772000427)) (node (lf 14966907023) (lf 107761535320076) (lf 14966907023) (lf 14966907023)) (lf 69826438324271)) (node (node (lf 149534520999944) (lf 1144009971319988270) (lf 149534520999944) (lf 149534520999944)) (node (lf 1482805) (lf 8855401018067335692328) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1359910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658002029)) (node (node (lf 31337759301653) (lf 17046986878) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 8265105211006091182126) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 140749837434936) (lf 8523604055) (lf 8523604055)) (lf 3359007)) (node (node (lf 88255274414894044026257412) (lf 123155503644696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 123159664394326) (lf 117111478853765) (lf 117111478853765)) (lf 15906676901) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211639) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 774704902915325980) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 118756383326216) (lf 40136939708425) (lf 40136939708425)) (lf 16577781927)) (node (node (lf 900803497552822404) (lf 86866519416862) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062952877763674252) (lf 109961766567966) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610133) (lf 140747018862606) (lf 64327403610133) (lf 64327403610133)) (lf 7584211053)) (node (node (lf 117108257235091) (lf 12885450816) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 98967589650476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 134153707094086) (lf 123709622509769) (lf 123709622509769)) (lf 8658083905)) (node (node (lf 119307280490633) (lf 86871619387416) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 8265105214304626065460) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 9445705852119044259910) (lf 141302345490649) (lf 141302345490649)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 3825541157) (lf 864776895462899740) (lf 3825541157) (lf 3825541157)) (node (lf 128107668906181) (lf 129751499767816) (lf 128107668906181) (lf 128107668906181)) (lf 1080992019110461608)) (node (node (lf 5167620109) (lf 11274616867) (lf 5167620109) (lf 5167620109)) (node (lf 1071961176664227982) (lf 774711499985092648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 9002758786880050085908) (lf 134704470204565) (lf 134704470204565)) (lf 7986913395)) (node (node (lf 7822230220957885309074) (lf 1597516) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107986675349635222) (lf 8265105209906579554348) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 680011) (lf 134156257230956) (lf 680011) (lf 680011)) (lf 141303352131776)) (node (node (lf 120956816359564) (lf 7895990173451506008088) (lf 120956816359564) (lf 120956816359564)) (node (lf 17114325151) (lf 8855446067257749012544) (lf 17114325151) (lf 17114325151)) (lf 1990885) (lf 3244363))) (node (node (node (lf 13221798021) (lf 10939990040) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 131951865233436) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 108861046964236) (lf 42336231399437) (lf 42336231399437)) (lf 7315497005)) (node (node (lf 96217938911371) (lf 11544059948) (lf 96217938911371) (lf 96217938911371)) (node (lf 925741) (lf 8265006128515753967656) (lf 925741) (lf 925741)) (node (lf 103367511432038939215151126) (lf 101165136543766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 134705476960436)) (node (node (lf 118207768879239) (lf 1144031966183538774) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703145) (lf 8265006131814288850990) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820701) (lf 107763280150566) (lf 6241820701) (lf 6241820701)) (lf 3195157)) (node (node (lf 319523) (lf 109961363914776) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1080981565829988428) (lf 1614019) (lf 1614019)) (lf 7047258149) (lf 3539287))) (node (node (node (lf 13355901063) (lf 954852741669879836) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 7084333437505344225310) (lf 1417261) (lf 1417261)) (node (lf 130855441318030) (lf 7969885229540465754124) (lf 130855441318030) (lf 130855441318030)) (lf 132507192090799)) (node (node (lf 12013707411) (lf 954862087988478004) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 123156577386536) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 140748629475366) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1711431637323710524)) (node (node (lf 48932092846103) (lf 6346382606463792283672) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 8855446057362144362542) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 118760409858116) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 99517145063557) (lf 6420178592157042720796) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670170696942895236) (lf 131956428636256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1892455) (lf 3228003)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 9371720694350722990108) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745221) (lf 7969732104954111623176) (lf 57730333745221) (lf 57730333745221)) (lf 13282160193960349040680)) (node (node (lf 900812294652502148) (lf 963857187447791646) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3154468879) (lf 10603823134) (lf 3154468879) (lf 3154468879)) (node (lf 102762974726248130400632852) (lf 82473304375316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7584194665)) (node (node (lf 86321931657349) (lf 1144021520621748288) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416606375) (lf 8265006130714777223212) (lf 12416606375) (lf 12416606375)) (node (lf 123709622493337) (lf 1900648) (lf 123709622493337) (lf 123709622493337)) (lf 8657969217)) (node (node (lf 972861642219094152) (lf 8855193843688383250456) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228243487) (lf 9372026952319524274228) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 134154915053656) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3506497))) (node (node (node (lf 2483200005) (lf 734172511369134104) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 9371810766343270563868) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874296258756) (lf 8560262102494514708488) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7449976939)) (node (node (lf 95118293049483) (lf 1144006675268616232) (lf 95118293049483) (lf 95118293049483)) (node (lf 385069) (lf 94569274638376) (lf 385069) (lf 385069)) (node (lf 9002984002601856041108) (lf 134150351650836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007157)) (node (node (lf 1237015) (lf 1080980469741125716) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 8855446056262632734764) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 8560036937906308562980) (lf 1810635) (lf 1810635)) (lf 3293443)) (node (node (lf 1302559) (lf 7084360455804573614104) (lf 1302559) (lf 1302559)) (node (lf 141300197744825) (lf 9372026958916594040896) (lf 141300197744825) (lf 141300197744825)) (lf 1990887) (lf 3440973))) (node (node (node (lf 2617368583) (lf 1143997876692082712) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468516) (lf 7084306415907579953182) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249052438445024641036) (lf 129751768203276) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 131957302051044)) (node (node (lf 10671480967) (lf 1144021519279570988) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 109962437656616) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 91270471270436) (lf 119311441748119) (lf 119311441748119)) (lf 13798732086116386390102)) (node (node (lf 14429642899) (lf 15033172035) (lf 14429642899) (lf 14429642899)) (node (lf 864792845361676440) (lf 109962840309806) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101305045) (lf 8560262118987189125158) (lf 15101305045) (lf 15101305045)) (lf 3408153)) (node (node (lf 1368227) (lf 10201169944) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 15033172044) (lf 1613893) (lf 1613893)) (lf 7852564517) (lf 3490139))) (node (node (node (lf 2751668233) (lf 1080971123422527516) (lf 2751668233) (lf 2751668233)) (node (lf 59926403915789) (lf 8855220868584682405918) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 129751768203276) (lf 1728595) (lf 1728595)) (lf 140203907735727)) (node (node (lf 15944596496403) (lf 12080930868) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337364) (lf 783720898263105580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 129754720993336) (lf 48934106603593) (lf 48934106603593)) (lf 14093884494345342271550)) (node (node (lf 48932092846089) (lf 702645109854011416) (lf 48932092846089) (lf 48932092846089)) (node (lf 532541) (lf 139649654702126) (lf 532541) (lf 532541)) (node (lf 17114587351) (lf 134153572876356) (lf 17114587351) (lf 17114587351)) (lf 3260709)) (node (node (lf 125906229436549) (lf 86871887822876) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736542807803314182) (lf 76974940848136) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449927751) (lf 3178857)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 95667980976156) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098123534404) (lf 101164197019656) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 13282160193960214593576)) (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (node (lf 7449468943) (lf 9371909846634584522782) (lf 7449468943) (lf 7449468943)) (node (lf 119311307530389) (lf 108861583835156) (lf 119311307530389) (lf 119311307530389)) (lf 141303419363565)) (node (node (lf 117108257235077) (lf 13423370312) (lf 117108257235077) (lf 117108257235077)) (node (lf 16577405079) (lf 109962706092076) (lf 16577405079) (lf 16577405079)) (node (lf 1008925627905638552) (lf 2015350) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 141304358904001)) (node (node (lf 972878684850651272) (lf 7084324427007554584600) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575599) (lf 1080969471202000960) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 134155988795496) (lf 843877) (lf 843877)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 810737553325326360) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 10469605404) (lf 7046766601) (lf 7046766601)) (node (lf 1044953874296258696) (lf 7231790286609372577804) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1071986469458493610)) (node (node (lf 94567463469188) (lf 878307491996762156) (lf 94567463469188) (lf 94567463469188)) (node (lf 532527) (lf 8264925063722461151272) (lf 532527) (lf 532527)) (node (lf 65426915254355) (lf 9445831925420820168724) (lf 65426915254355) (lf 65426915254355)) (lf 13724904574675183108148)) (node (node (lf 10256777027746147745798) (lf 14227767363) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405154423310975000) (lf 7379508373079091216430) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122060556353738) (lf 8560262117887677497380) (lf 122060556353738) (lf 122060556353738)) (lf 3514795)) (node (node (lf 10551960982613777367054) (lf 98966247473176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620231151800) (lf 117661166649416) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1925315) (lf 3375445))) (node (node (node (lf 9597689991) (lf 783712101566103580) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 6420241643651337650206) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249124504285601103884) (lf 8707601870102859120652) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 130307833233580)) (node (node (lf 1006739465) (lf 1080959575597277230) (lf 1006739465) (lf 1006739465)) (node (lf 12148170899) (lf 1144006672785178664) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 129753378816036) (lf 135804250415255) (lf 135804250415255)) (lf 140204310323415)) (node (node (lf 14429642887) (lf 16107044931) (lf 14429642887) (lf 14429642887)) (node (lf 1414164371881738282) (lf 1144009971320061998) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1826911) (lf 118759604551736) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 29140078370853) (lf 116558433779736) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412128261) (lf 123159530176596) (lf 46734412128261) (lf 46734412128261)) (lf 15638241477) (lf 3408225))) (node (node (node (lf 92919001325703) (lf 1144000075715338268) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739125901) (lf 8855247890182446678046) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430150867) (lf 9003074034455920082956) (lf 14430150867) (lf 14430150867)) (lf 16040943791)) (node (node (lf 46731190542357) (lf 105558217089088) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447573) (lf 8855220876281263800364) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106505241) (lf 1605700) (lf 48934106505241) (lf 48934106505241)) (lf 1153061708850118878)) (node (node (lf 10330573028832560988168) (lf 9371648634557661675544) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499757) (lf 105565196386356) (lf 499757) (lf 499757)) (node (lf 17114587295) (lf 8707836088069808390212) (lf 17114587295) (lf 17114587295)) (lf 3326247)) (node (node (lf 8412526037914533249156) (lf 7822176177757792567324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512007) (lf 9002677715489687502856) (lf 13490512007) (lf 13490512007)) (lf 16040927463) (lf 3211631))))) (node (node (node (node (node (lf 548869) (lf 3178869) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 6420241642551826022428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 101164197019656) (lf 1646665) (lf 1646665)) (lf 16040911047)) (node (node (lf 110512261111941) (lf 810734798842003486) (lf 110512261111941) (lf 110512261111941)) (node (lf 846771849111306380) (lf 8855301933377975222302) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 118756785979406) (lf 1744981) (lf 1744981)) (lf 9372026984762366017710)) (node (node (lf 83418980840614172431630340) (lf 1080969474624847936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 7896017206044386557996) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509781) (lf 1622086) (lf 123709622509781) (lf 123709622509781)) (lf 2105473)) (node (node (lf 119307280507017) (lf 711652309108768792) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058221) (lf 12080218164) (lf 12685058221) (lf 12685058221)) (node (lf 1585337444088922204) (lf 134153707094086) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 8855247889082935050268) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906183) (lf 7969885227341442498568) (lf 128107668906183) (lf 128107668906183)) (lf 128108474212521)) (node (node (lf 1946263563) (lf 900827139132686376) (lf 1946263563) (lf 1946263563)) (node (lf 1071961176664260774) (lf 139648580960286) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307415701) (lf 134150351650836) (lf 119311307415701) (lf 119311307415701)) (lf 140753663541484)) (node (node (lf 117110136283269) (lf 131954482479180) (lf 117110136283269) (lf 117110136283269)) (node (lf 855785096216887446) (lf 8855392013067104190508) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 761931) (lf 130857453863016) (lf 761931) (lf 761931)) (lf 141304291655872)) (node (node (lf 1279072875734867980) (lf 7084333434206809341976) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 2089151) (lf 8855401031261475225664) (lf 2089151) (lf 2089151)) (node (lf 106994141370981130044981282) (lf 9445831973799331790956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424585))) (node (node (node (lf 13221601413) (lf 954846689523949592) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 117658213859356) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328511995280900106) (lf 91268860657676) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 7584194605)) (node (node (lf 2080497675) (lf 1080958476085649452) (lf 2080497675) (lf 2080497675)) (node (lf 7583670313) (lf 8264952085320225423400) (lf 7583670313) (lf 7583670313)) (node (lf 65426780905495) (lf 127553416003606) (lf 65426780905495) (lf 65426780905495)) (lf 134706416484532)) (node (node (lf 10671562903) (lf 14362632278) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 864786791067549742) (lf 12953526441) (lf 12953526441)) (node (lf 6510321693) (lf 9445777891021384646692) (lf 6510321693) (lf 6510321693)) (lf 3457297)) (node (node (lf 999903581552427150) (lf 105563317338136) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 581699) (lf 1080980466318344268) (lf 581699) (lf 581699)) (lf 8929278100447367282850) (lf 3359063))) (node (node (node (lf 11208351879) (lf 900805692213452828) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 8264916051025648255006) (lf 11745452171) (lf 11745452171)) (node (lf 16040648847) (lf 7969876222341210996748) (lf 16040648847) (lf 16040648847)) (lf 13503584177088541573222)) (node (node (lf 1543675923) (lf 864790095440904244) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 117659019165736) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191327264458147414166) (lf 118758396592166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1711438234930479196)) (node (node (lf 48929945346069) (lf 17046683715) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 8855401021365870575662) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 8707908139066776682552) (lf 6376054815) (lf 6376054815)) (lf 3408159)) (node (node (lf 99517413531813) (lf 131951596797976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276696404162) (lf 131955757547606) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16443547845) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 7895981168451274506268) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745223) (lf 127552476479496) (lf 57730333745223) (lf 57730333745223)) (lf 15503777959)) (node (node (lf 900812293645844612) (lf 107212987531294) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707709974640019669132) (lf 954849988058906654) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 101164599672846) (lf 64327135043605) (lf 64327135043605)) (lf 7584211049)) (node (node (lf 99516339626131) (lf 13087801408) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 9371756731943835041836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 135253218738246) (lf 123709622509721) (lf 123709622509721)) (lf 70927023743073)) (node (node (lf 119309428007061) (lf 9371657641756916432920) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592303) (lf 117659824472116) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 127557845188696) (lf 141302345474265) (lf 141302345474265)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 7822284264148849655836) (lf 2751766537) (lf 2751766537)) (node (lf 119310502109321) (lf 130851011411976) (lf 119310502109321) (lf 119310502109321)) (lf 1049465172316979368)) (node (node (lf 5167751181) (lf 11275624488) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959233624260750) (lf 7895981175048344272936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406084) (lf 101165002326036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577896691)) (node (node (lf 7822230218758660702340) (lf 139646433067075) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974287171734) (lf 8855401020266358947884) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1558297154291384394) (lf 140753863966836) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3162371)) (node (node (lf 120958896808084) (lf 8855220865286147522584) (lf 120958896808084) (lf 120958896808084)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (lf 1876163) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 139648446742556) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710733) (lf 1146892) (lf 59928551710733) (lf 59928551710733)) (lf 110016382146554406048989228)) (node (node (lf 10671480971) (lf 11543273516) (lf 10671480971) (lf 10671480971)) (node (lf 532521) (lf 8855301938875533361192) (lf 532521) (lf 532521)) (node (lf 103367511405016791359471638) (lf 107762206408726) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2023543)) (node (node (lf 14429659287) (lf 1080987066810892384) (lf 14429659287) (lf 14429659287)) (node (lf 106115288703129) (lf 8855301942174068244526) (lf 106115288703129) (lf 106115288703129)) (node (lf 761933) (lf 7969876236634862157862) (lf 761933) (lf 761933)) (lf 3277077)) (node (node (lf 352291) (lf 954846689524023320) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 14362001484) (lf 1630403) (lf 1630403)) (lf 7852630117) (lf 3359067))) (node (node (node (lf 13356032135) (lf 954848888547205148) (lf 13356032135) (lf 13356032135)) (node (lf 3020201997) (lf 783713201681711134) (lf 3020201997) (lf 3020201997)) (node (lf 130856783528078) (lf 8560181039900245147660) (lf 130856783528078) (lf 130856783528078)) (lf 16175194343)) (node (node (lf 14161207443) (lf 963869287243235380) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 131952670539816) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 1507384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089087)) (node (node (lf 31337759285257) (lf 6420169582758764707864) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 123156980039726) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 127556503011396) (lf 17114603743) (lf 17114603743)) (lf 3522847)) (node (node (lf 125906229469349) (lf 6641539521041959993372) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276495052932) (lf 139653010145376) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7986815079) (lf 3260771)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 7822203199355556839452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166948361) (lf 8707601867903835865096) (lf 48933166948361) (lf 48933166948361)) (lf 108807456308923179341512744)) (node (node (lf 1006739467) (lf 1008895937332641822) (lf 1006739467) (lf 1006739467)) (node (lf 7449468971) (lf 116558836432926) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 90169885884436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8657969261)) (node (node (lf 99516339658901) (lf 963880277192015939) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819308711) (lf 8855301941074556616748) (lf 12819308711) (lf 12819308711)) (node (lf 119311307448473) (lf 1933420) (lf 119311307448473) (lf 119311307448473)) (lf 8657838145)) (node (node (lf 972878684850667668) (lf 92369177608216) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523341871) (lf 139650057355316) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668572) (lf 140751984918616) (lf 140752589668572) (lf 140752589668572)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 702645109250031640) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 109961632350236) (lf 57727112224777) (lf 57727112224777)) (node (lf 972888033719779464) (lf 8707908112678497615880) (lf 972888033719779464) (lf 972888033719779464)) (lf 16040960235)) (node (node (lf 95118293049477) (lf 783720904101576748) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583686701) (lf 7084333443002902364200) (lf 7583686701) (lf 7583686701)) (node (lf 9003002017000365523092) (lf 9002983966861419020308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852679221)) (node (node (lf 47830836387863) (lf 1080980466318344259) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 123156845821996) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 9445480653445977653284) (lf 1827027) (lf 1827027)) (lf 3326211)) (node (node (lf 1288081172555022350) (lf 810731500911099928) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 141300197728441) (lf 139650862661696) (lf 141300197728441) (lf 141300197728441)) (lf 1892547) (lf 3457357))) (node (node (node (lf 2617434119) (lf 878288799225069596) (lf 2617434119) (lf 2617434119)) (node (lf 1044928033423917192) (lf 7895963155152276619294) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124496039062568972) (lf 134149814779916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1080994218402152620)) (node (node (lf 11745222791) (lf 864786796906020910) (lf 11745222791) (lf 11745222791)) (node (lf 3557187603) (lf 963862685006004264) (lf 3557187603) (lf 3557187603)) (node (lf 122610110881991) (lf 101166076067876) (lf 122610110881991) (lf 122610110881991)) (lf 1684411689229664342)) (node (node (lf 10671546503) (lf 15033983072) (lf 10671546503) (lf 10671546503)) (node (lf 516157) (lf 954858784151928878) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 9445777892120896274470) (lf 15101304989) (lf 15101304989)) (lf 3424537)) (node (node (lf 1400995) (lf 1143997876692156440) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 16107044940) (lf 46734412161093) (lf 46734412161093)) (lf 6778560549) (lf 3539291))) (node (node (node (lf 4899151881) (lf 10940022812) (lf 4899151881) (lf 4899151881)) (node (lf 90673421238057828838834188) (lf 95668115193886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 134149814779916) (lf 5839167571) (lf 5839167571)) (lf 16175194287)) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740197) (lf 7822203208151649861676) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603545) (lf 134152767569976) (lf 48934106603545) (lf 48934106603545)) (lf 141304358953199)) (node (node (lf 10330428896601853558792) (lf 8264843990133075312664) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074909) (lf 864790089602433076) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 135253084520516) (lf 14967038111) (lf 14967038111)) (lf 3309861)) (node (node (lf 6641602578041397330052) (lf 9371657643955939688476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 7969624018563054534664) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7449927719) (lf 3211625)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 9371729701549977747484) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101460469257547055112) (lf 8707691939896383438856) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 132506789404873)) (node (node (lf 11476787339) (lf 13087522846) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 123155906297886) (lf 96218744414351) (lf 96218744414351)) (node (lf 117112149942421) (lf 1212436) (lf 117112149942421) (lf 117112149942421)) (lf 141303419363561)) (node (node (lf 117110136316053) (lf 1144024264971190339) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577355943) (lf 954857684640301100) (lf 16577355943) (lf 16577355943)) (node (lf 977398781112287384) (lf 2097280) (lf 977398781112287384) (lf 977398781112287384)) (lf 141304358772929)) (node (node (lf 1286173) (lf 774702703892070424) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 12885524544) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 130857722298476) (lf 827459) (lf 827459)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 810731500307120152) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 8265096193911231774748) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874296242312) (lf 7969660049559096819724) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1941613)) (node (node (lf 94568470126730) (lf 94563100811308) (lf 94568470126730) (lf 94568470126730)) (node (lf 7583834159) (lf 8855220874082240544808) (lf 7583834159) (lf 7583834159)) (node (lf 65426915254343) (lf 101165136543766) (lf 65426915254343) (lf 65426915254343)) (lf 134706483601589)) (node (node (lf 87421443301523) (lf 14228676692) (lf 87421443301523) (lf 87421443301523)) (node (lf 11511056563710483300376) (lf 7896017207143898185774) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810525) (lf 8707836070477622345764) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 104464276177038) (lf 9371756720948718764056) (lf 104464276177038) (lf 104464276177038)) (node (lf 140750441922748) (lf 123158724870216) (lf 140750441922748) (lf 140750441922748)) (lf 1925283) (lf 3391829))) (node (node (node (lf 10134560903) (lf 810737553593761820) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 6641602572536254922782) (lf 3154485291) (lf 3154485291)) (node (lf 16040681671) (lf 101164465455116) (lf 16040681671) (lf 16040681671)) (lf 131957302001836)) (node (node (lf 122893) (lf 11678277678) (lf 122893) (lf 122893)) (node (lf 16308936883) (lf 8855392010868080934952) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164807) (lf 134151425392676) (lf 135804116164807) (lf 135804116164807)) (lf 17114783975)) (node (node (lf 7895918115861830975622) (lf 16107724912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 7896161322331974303790) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 127555697705016) (lf 6510338135) (lf 6510338135)) (lf 3473693)) (node (node (lf 88255274414894044227608610) (lf 8855401009271242670104) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115941660810297348) (lf 131955623329876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638241445) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 774708756708950046) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460010125) (lf 98966650126366) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309199059) (lf 81373390077966) (lf 16309199059) (lf 16309199059)) (lf 17114718439)) (node (node (lf 46732801155093) (lf 954868679756505152) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859493557) (lf 95669054717996) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287332425) (lf 118760409858116) (lf 53332287332425) (lf 53332287332425)) (lf 1153061708850118846)) (node (node (lf 10330573028832560971784) (lf 6346391613663047041048) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499741) (lf 9371810779537410097204) (lf 499741) (lf 499741)) (node (lf 1843297) (lf 118760544075846) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 8412526040113556504708) (lf 8264898035527627112476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 82472499068936) (lf 118210990497927) (lf 118210990497927)) (lf 16577798375) (lf 3244399))))) (node (node (node (node (node (lf 286739) (lf 3277173) (lf 286739) (lf 286739)) (node (lf 10847144904496058220550) (lf 6641602571436743295004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48933166964805) (lf 108860778528776) (lf 48933166964805) (lf 48933166964805)) (lf 16040911015)) (node (node (lf 110512261243017) (lf 864780749256523806) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877763674276) (lf 105563719991326) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610181) (lf 130851414065166) (lf 64327403610181) (lf 64327403610181)) (lf 1974385)) (node (node (lf 86321931657363) (lf 1080969471201927232) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764553) (lf 118760544075846) (lf 119311441764553) (lf 119311441764553)) (lf 8658083953)) (node (node (lf 119309428007063) (lf 7895918115857467949080) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685058205) (lf 8265096207105371308084) (lf 12685058205) (lf 12685058205)) (node (lf 1585337444088922200) (lf 140750776959046) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3359035))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 98966515908636) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502125705) (lf 118756383326216) (lf 119310502125705) (lf 119310502125705)) (lf 132506789159081)) (node (node (lf 42333143932939) (lf 963862685005930536) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071952929991475342) (lf 6420241649148895789096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771093) (lf 140747421515796) (lf 134704738771093) (lf 134704738771093)) (lf 140753663541480)) (node (node (lf 6641530511650192507012) (lf 1335372) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974287270054) (lf 116559775957036) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 778323) (lf 134155988795496) (lf 778323) (lf 778323)) (lf 1157564758318907584)) (node (node (lf 103914386137229) (lf 783709903146827800) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819226783) (lf 117660629778496) (lf 12819226783) (lf 12819226783)) (lf 1892581) (lf 3457353))) (node (node (node (lf 11074183301) (lf 963853888912908312) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 9371909845535072895004) (lf 128105521160359) (lf 128105521160359)) (node (lf 1925323) (lf 101164465455116) (lf 1925323) (lf 1925323)) (lf 7315693645)) (node (node (lf 2080497671) (lf 1080971124496269356) (lf 2080497671) (lf 2080497671)) (node (lf 532525) (lf 98967321215016) (lf 532525) (lf 532525)) (node (lf 103367511432038939215151174) (lf 134150485868566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1103514964915290292)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 7822284274044454305838) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 9003074047650059616292) (lf 6241820749) (lf 6241820749)) (lf 3358995)) (node (node (lf 1335331) (lf 7822320290746845429784) (lf 1335331) (lf 1335331)) (node (lf 614467) (lf 14227767372) (lf 614467) (lf 614467)) (lf 1876069) (lf 3408215))) (node (node (node (lf 13355835527) (lf 85767007526940) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 94568603549726) (lf 15772016811) (lf 15772016811)) (node (lf 130856783528134) (lf 8560172032700990390284) (lf 130856783528134) (lf 130856783528134)) (lf 13503521126143666995246)) (node (node (lf 10109185075051545919507) (lf 900818886352986164) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 64324987412517) (lf 9371909852132142661672) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571222) (lf 127554489745446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1711438234930348092)) (node (node (lf 31337759301641) (lf 17047249022) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 117659421818926) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 108864805060676) (lf 8523603999) (lf 8523603999)) (lf 3440927)) (node (node (lf 95119098552453) (lf 139648178307096) (lf 95119098552453) (lf 95119098552453)) (node (lf 954873085387358340) (lf 9372026971011221946454) (lf 954873085387358340) (lf 954873085387358340)) (lf 16443547813) (lf 3162467)))) (node (node (node (node (lf 1138821) (lf 3342711) (lf 1138821) (lf 1138821)) (node (lf 11342766215) (lf 8855211860285916020764) (lf 11342766215) (lf 11342766215)) (node (lf 48933166964745) (lf 134149546344456) (lf 48933166964745) (lf 48933166964745)) (lf 62129453998121)) (node (node (lf 7379454317793297612932) (lf 954852741804097566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877763625100) (lf 963857187447865374) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632900) (lf 107761669537806) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8657969263)) (node (node (lf 117108525670547) (lf 1144019869408149568) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 864785691555921964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441666201) (lf 140750776959046) (lf 119311441666201) (lf 119311441666201)) (lf 70927023611969)) (node (node (lf 119309428007049) (lf 6641584554839210524696) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 123157382692916) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 129756868477016) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 7046766629) (lf 8265006121918684200988) (lf 7046766629) (lf 7046766629)) (node (lf 128106595131529) (lf 134149546344456) (lf 128106595131529) (lf 128106595131529)) (lf 1080992019110232232)) (node (node (lf 42333143932933) (lf 11274838056) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154485289) (lf 8264916056523206393896) (lf 3154485289) (lf 3154485289)) (node (lf 8117540287063797563540) (lf 107762072190996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662547)) (node (node (lf 7822230220957683957892) (lf 139651063988300) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989973884518550) (lf 117659287601196) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1827037) (lf 6789149506826970382372) (lf 1827037) (lf 1827037)) (lf 3187075)) (node (node (lf 120958896808076) (lf 95667712540696) (lf 120958896808076) (lf 120958896808076)) (node (lf 8657575993) (lf 9371954901322555981888) (lf 8657575993) (lf 8657575993)) (lf 1876131) (lf 3375437))) (node (node (node (lf 2617319431) (lf 13087473688) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 6346436652957855711262) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 118756651761676) (lf 59928551661581) (lf 59928551661581)) (lf 132507057873069)) (node (node (lf 11745222795) (lf 13087637548) (lf 11745222795) (lf 11745222795)) (node (lf 925737) (lf 105564391079976) (lf 925737) (lf 925737)) (node (lf 103367511432038939215052822) (lf 118757322850326) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 69826975260759)) (node (node (lf 10671546515) (lf 1080987068958376032) (lf 10671546515) (lf 10671546515)) (node (lf 101716973658265) (lf 105564793733166) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241755165) (lf 118758396592166) (lf 6241755165) (lf 6241755165)) (lf 3326231)) (node (node (lf 417827) (lf 963853888912982040) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 1144031961552699468) (lf 1663171) (lf 1663171)) (lf 7315693637) (lf 3391835))) (node (node (node (lf 1122313) (lf 963856087936163868) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 7895990176750040891422) (lf 7315234853) (lf 7315234853)) (node (lf 130856783495310) (lf 118756651761676) (lf 130856783495310) (lf 130856783495310)) (lf 132507192058031)) (node (node (lf 945853788350218387) (lf 963869282075697204) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 64324987297813) (lf 139649252048936) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 118759604551736) (lf 1777753) (lf 1777753)) (lf 14093889002893308837950)) (node (node (lf 48929945329673) (lf 6641530511643681980440) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575917) (lf 131953073193006) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 129755526299716) (lf 15101321375) (lf 15101321375)) (lf 3178789)) (node (node (lf 99517413499013) (lf 7895918118056491204636) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 139654083887216) (lf 1630279) (lf 1630279)) (lf 7047274535) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 7895990175650529263644) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 91268592222216) (lf 57729259970569) (lf 57729259970569)) (lf 13282128667113555558440)) (node (node (lf 5033287691) (lf 1080953531370700830) (lf 5033287691) (lf 5033287691)) (node (lf 3154436111) (lf 8855401012569777553438) (lf 3154436111) (lf 3154436111)) (node (lf 119311307530437) (lf 101165002326036) (lf 119311307530437) (lf 119311307530437)) (lf 8657969257)) (node (node (lf 117108525703317) (lf 1080973869248479299) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416508055) (lf 105564659515436) (lf 12416508055) (lf 12416508055)) (node (lf 123709622395033) (lf 1949806) (lf 123709622395033) (lf 123709622395033)) (lf 70926084087873)) (node (node (lf 7969822186296669536392) (lf 6420241640352802766872) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523341855) (lf 109964048269376) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668568) (lf 129757942218856) (lf 140752589668568) (lf 140752589668568)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 878287699444989976) (lf 4630814725) (lf 4630814725)) (node (lf 3825541129) (lf 954848888547278876) (lf 3825541129) (lf 3825541129)) (node (lf 1044945627757707400) (lf 78074720927756) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906726091)) (node (node (lf 774704907278172292) (lf 810742501865848876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362461225) (lf 7379481348182792060968) (lf 4362461225) (lf 4362461225)) (node (lf 9003002018649834291348) (lf 9003074038853966594068) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7852564533)) (node (node (lf 47830836371475) (lf 14227767331) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339638497305) (lf 131952938975276) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827019) (lf 8560118002699601379364) (lf 1827019) (lf 1827019)) (lf 3416479)) (node (node (lf 1288081174635470870) (lf 8264952076524132401176) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 106115624304824) (lf 13422395464) (lf 106115624304824) (lf 106115624304824)) (lf 1892515) (lf 3490125))) (node (node (node (lf 4765048839) (lf 878294296783290396) (lf 4765048839) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 8855193846986918133790) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285601153036) (lf 140746884644876) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1080994218402152620)) (node (node (lf 11745353871) (lf 878307492130979886) (lf 11745353871) (lf 11745353871)) (node (lf 11289920812058490978322) (lf 1008898681950797864) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 135804250415303) (lf 1343524) (lf 135804250415303) (lf 135804250415303)) (lf 140204310421719)) (node (node (lf 118208171532423) (lf 1144037461594194016) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 963865983540887598) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 107764488110136) (lf 14832803997) (lf 14832803997)) (lf 3375389)) (node (node (lf 1466531) (lf 7896161310237346398232) (lf 1466531) (lf 1466531)) (node (lf 42336097181701) (lf 17046683724) (lf 42336097181701) (lf 42336097181701)) (lf 15906709733) (lf 3318163))) (node (node (node (lf 4899282953) (lf 10469531676) (lf 4899282953) (lf 4899282953)) (node (lf 95119232770189) (lf 7084360459103108497438) (lf 95119232770189) (lf 95119232770189)) (node (lf 7718232147) (lf 8560262104693537964044) (lf 7718232147) (lf 7718232147)) (lf 17114718443)) (node (node (lf 46732801122323) (lf 13087703092) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740181) (lf 7895990184446622285868) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348809) (lf 140749837434936) (lf 53332287348809) (lf 53332287348809)) (lf 141304358953151)) (node (node (lf 10330573011789929414664) (lf 8855139800492854706200) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499765) (lf 7822284277342989189172) (lf 499765) (lf 499765)) (node (lf 2089183) (lf 140750642741316) (lf 2089183) (lf 2089183)) (lf 3162407)) (node (node (lf 8412526040113757855906) (lf 6641584557038233780252) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430052551) (lf 81372987424776) (lf 14430052551) (lf 14430052551)) (lf 7986798631) (lf 3178861)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 7084360458003596869660) (lf 3825541159) (lf 3825541159)) (node (lf 119310502125765) (lf 107761266884616) (lf 119310502125765) (lf 119310502125765)) (lf 132506789404841)) (node (node (lf 13624270987) (lf 1144003926154002462) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 9371954882630858309662) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007239381) (lf 118757188632596) (lf 134705007239381) (lf 134705007239381)) (lf 141303419347177)) (node (node (lf 99516339626117) (lf 116559171977292) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577355927) (lf 963864884029259820) (lf 16577355927) (lf 16577355927)) (node (lf 1008925627905540248) (lf 127557845188696) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 141303419248833)) (node (node (lf 1279055281468375052) (lf 7895981166252251250712) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 17114341567) (lf 1144019866924712000) (lf 17114341567) (lf 17114341567)) (node (lf 843843) (lf 134156257230956) (lf 843843) (lf 843843)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 900803493190197272) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 116558702215196) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 9002677717688710758412) (lf 1663051) (lf 1663051)) (lf 7315742797)) (node (node (lf 774704907278172292) (lf 107213927055404) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 925743) (lf 95668786282536) (lf 925743) (lf 925743)) (node (lf 48934106488855) (lf 108861718052886) (lf 48934106488855) (lf 48934106488855)) (lf 134705544077493)) (node (node (lf 10268893331) (lf 1144030864524427348) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 8855247898978539700270) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 9002983975657512042532) (lf 6510321749) (lf 6510321749)) (lf 3358983)) (node (node (lf 122056462221454) (lf 7822284261949826400280) (lf 122056462221454) (lf 122056462221454)) (node (lf 140750441922744) (lf 131954818023496) (lf 140750441922744) (lf 140750441922744)) (lf 1990851) (lf 3424597))) (node (node (node (lf 11208302727) (lf 810733699330375708) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 7084324430306089467934) (lf 11745468587) (lf 11745468587)) (node (lf 13624729743) (lf 8707691942095406694412) (lf 13624729743) (lf 13624729743)) (lf 1957999)) (node (node (lf 122889) (lf 11677491246) (lf 122889) (lf 122889)) (node (lf 1466515) (lf 116559507521576) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 140748495257636) (lf 118211661586583) (lf 118211661586583)) (lf 17114783959)) (node (node (lf 1253401) (lf 1144046255204073539) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 116559910174766) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 129754720993336) (lf 8523620447) (lf 8523620447)) (lf 3490077)) (node (node (lf 88255274378863047984037892) (lf 117657945423896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 139652204838996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443613413) (lf 3473761))) (node (node (node (lf 110512261111943) (lf 774706001822973982) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884133) (lf 9371756724247253647390) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 91268994875406) (lf 14295916691) (lf 14295916691)) (lf 140203773452463)) (node (node (lf 29139004465157) (lf 963875879145463872) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 9371729710346070769708) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332377) (lf 127556503011396) (lf 53332287332377) (lf 53332287332377)) (lf 1153061708849987774)) (node (node (lf 84122774184073) (lf 6420178589958019465240) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 109963242962996) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976450695256) (lf 127556637229126) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3162419)) (node (node (lf 56628003266567) (lf 8855193845887406506012) (lf 56628003266567) (lf 56628003266567)) (node (lf 15503909063) (lf 82472499068936) (lf 15503909063) (lf 15503909063)) (lf 15638257863) (lf 3285391))))) (node (node (node (node (node (lf 548883) (lf 3162487) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 7084324429206577840156) (lf 11745435815) (lf 11745435815)) (node (lf 57729259987013) (lf 1114120) (lf 57729259987013) (lf 57729259987013)) (lf 16577781959)) (node (node (lf 756688309476966532) (lf 900806791725080606) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062944631225090188) (lf 9371810767442782191646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 134149948997646) (lf 48933972254741) (lf 48933972254741)) (lf 62129856946281)) (node (node (lf 99516071190675) (lf 12886237248) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 8855247897879028072492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764505) (lf 127556637229126) (lf 119311441764505) (lf 119311441764505)) (lf 8658083937)) (node (node (lf 101715094446217) (lf 8855148807692109463576) (lf 101715094446217) (lf 101715094446217)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 1585337444088905816) (lf 8560262136579375169606) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 9371756723147742019612) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 127552476479496) (lf 128106595147913) (lf 128106595147913)) (lf 1080992019110461640)) (node (node (lf 3020136461) (lf 1080956280485314600) (lf 3020136461) (lf 3020136461)) (node (lf 1071961176664260750) (lf 7084324435803647606824) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 9002749779680795328532) (lf 121510330671253) (lf 121510330671253)) (lf 140753663525096)) (node (node (lf 7822122132367603810436) (lf 622659) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974287270038) (lf 9371900847131911159852) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 778315) (lf 140753058660456) (lf 778315) (lf 778315)) (lf 1157564758318907584)) (node (node (lf 103364630315148) (lf 7822203197156533583896) (lf 103364630315148) (lf 103364630315148)) (node (lf 17114325167) (lf 9371909865326282195008) (lf 17114325167) (lf 17114325167)) (lf 1925349) (lf 3162443))) (node (node (node (lf 13221666949) (lf 1080953530968047640) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 123155772080156) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663115) (lf 107761535320076) (lf 1663115) (lf 1663115)) (lf 7315693613)) (node (node (lf 3154370575) (lf 11543085091) (lf 3154370575) (lf 3154370575)) (node (lf 7583834157) (lf 7379562412976084877352) (lf 7583834157) (lf 7583834157)) (node (lf 103366625961301253300994070) (lf 135249997512726) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1103514964915290292)) (node (node (lf 10268893319) (lf 1144031961552699459) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 7896071250339426730030) (lf 12416524441) (lf 12416524441)) (node (lf 761941) (lf 8560118003799113007142) (lf 761941) (lf 761941)) (lf 3178773)) (node (node (lf 303139) (lf 8265042148516679974936) (lf 303139) (lf 303139)) (node (lf 680003) (lf 1144030862041055308) (lf 680003) (lf 680003)) (lf 7047258181) (lf 3424599))) (node (node (node (lf 11208417415) (lf 85767007789084) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 9371720695450234617886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122059348295822) (lf 108861046964236) (lf 122059348295822) (lf 122059348295822)) (lf 16175194347)) (node (node (lf 10134659219) (lf 98961147199523) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 8855446054063609479208) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 130853024677926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1711438234393477180)) (node (node (lf 48929945346057) (lf 5829873772398985314328) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466222563498) (lf 9371909855430677545006) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101321431) (lf 7969885260326791331908) (lf 15101321431) (lf 15101321431)) (lf 3473695)) (node (node (lf 125905692598437) (lf 6346391615862070296604) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 139652339056726) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15369543845) (lf 3195235)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 94568469331996) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 140746616209416) (lf 57729259986953) (lf 57729259986953)) (lf 13282160193960349040712)) (node (node (lf 900812294652502150) (lf 954849988058832926) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433647) (lf 1080950779504328734) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 118756785979406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 70926084186217)) (node (node (lf 117110136283283) (lf 1144019866924638272) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 7896071249239915102252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622493385) (lf 1769560) (lf 123709622493385) (lf 123709622493385)) (lf 8657969249)) (node (node (lf 828746454143238280) (lf 8264898033328603856920) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523358271) (lf 131953475846196) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095064) (lf 130856380121176) (lf 123709958095064) (lf 123709958095064)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 1335363) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 105563585773596) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906121) (lf 140746616209416) (lf 128107668906121) (lf 128107668906121)) (lf 1080992018976014504)) (node (node (lf 42334217805837) (lf 13087604776) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362461229) (lf 8855211866882985787432) (lf 4362461229) (lf 4362461229)) (node (lf 9003002018649834406036) (lf 9002893894868871446548) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880243)) (node (node (lf 7822230220957885309060) (lf 963886874261880899) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 9371909854331165917228) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 7969741127546529169444) (lf 1810643) (lf 1810643)) (lf 3260675)) (node (node (lf 990895282651824268) (lf 9371729699350954491928) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11806492703664705601592) (lf 131954281152576) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1925351) (lf 3391821))) (node (node (node (lf 1543626759) (lf 1144003925751349272) (lf 1543626759) (lf 1543626759)) (node (lf 828755251310133384) (lf 6420223629252828135454) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249124504285601153092) (lf 127552744914956) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 132507057823917)) (node (node (lf 96217938911367) (lf 1144008871808360492) (lf 96217938911367) (lf 96217938911367)) (node (lf 925761) (lf 8265042157312772997160) (lf 925761) (lf 925761)) (node (lf 119311441748167) (lf 134150485868566) (lf 119311441748167) (lf 119311441748167)) (lf 69826975162455)) (node (node (lf 118208171532435) (lf 15033720928) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288604825) (lf 9371810776238875213870) (lf 106115288604825) (lf 106115288604825)) (node (lf 761885) (lf 134151559610406) (lf 761885) (lf 761885)) (lf 3375385)) (node (node (lf 1351843) (lf 1080947480969445400) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1080987063388209228) (lf 1728707) (lf 1728707)) (lf 7315693605) (lf 3440987))) (node (node (node (lf 40133852209159) (lf 1080949679992627228) (lf 40133852209159) (lf 40133852209159)) (node (lf 7315234829) (lf 8264925058224903012382) (lf 7315234829) (lf 7315234829)) (node (lf 1071978770662473870) (lf 127552744914956) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17114734831)) (node (node (lf 1220629) (lf 12080021539) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 7084333445201925619756) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348821) (lf 127555697705016) (lf 53332287348821) (lf 53332287348821)) (lf 14093889002892771967038)) (node (node (lf 48932092846101) (lf 7084252369413516525592) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575901) (lf 9372026949020989390894) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 130855037943876) (lf 1827031) (lf 1827031)) (lf 3195173)) (node (node (lf 125906229502117) (lf 8855148809891132719132) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883271) (lf 76974940848136) (lf 56630687883271) (lf 56630687883271)) (lf 7986864231) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 8855220867485170778140) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745161) (lf 7969741112153366380552) (lf 57730333745161) (lf 57730333745161)) (lf 13282160193960348811304)) (node (node (lf 9597722763) (lf 10940039198) (lf 9597722763) (lf 9597722763)) (node (lf 7449468967) (lf 117658348077086) (lf 7449468967) (lf 7449468967)) (node (lf 134704738771155) (lf 107762072190996) (lf 134704738771155) (lf 134704738771155)) (lf 132507192107241)) (node (node (lf 99516071190661) (lf 13422362691) (lf 99516071190661) (lf 99516071190661)) (node (lf 16577405095) (lf 9371810775139363586092) (lf 16577405095) (lf 16577405095)) (node (lf 1008925627905638600) (lf 1998964) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 141304358904033)) (node (node (lf 972878684850667656) (lf 6641602569237720039448) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581247) (lf 954868679756578880) (lf 1581247) (lf 1581247)) (node (lf 140752589652184) (lf 130857453863016) (lf 140752589652184) (lf 140752589652184)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 774708756306296856) (lf 9463472261) (lf 9463472261)) (node (lf 7046897705) (lf 1008892084881031196) (lf 7046897705) (lf 7046897705)) (node (lf 8560262138234951729288) (lf 81373255860236) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726059)) (node (node (lf 85771370446980) (lf 864785697394393132) (lf 85771370446980) (lf 85771370446980)) (node (lf 385065) (lf 7895990182247599030312) (lf 385065) (lf 385065)) (node (lf 1761367) (lf 9076897043945958047764) (lf 1761367) (lf 1761367)) (lf 7852433461)) (node (node (lf 47830836371463) (lf 14228414548) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953443865) (lf 139649520484396) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728715) (lf 8707691955289546227748) (lf 1728715) (lf 1728715)) (lf 3449251)) (node (node (lf 1288081174635470862) (lf 8855247886883911794712) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1153027620231151800) (lf 116561655005256) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1990891) (lf 3162451))) (node (node (node (lf 79187223900077411688054791) (lf 774704902311346204) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1044936279962468488) (lf 92369580261406) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939107644646129676) (lf 7969732107153134878732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 131957302050988)) (node (node (lf 783713206178758790) (lf 954858784151683107) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482931) (lf 11274911784) (lf 1482931) (lf 1482931)) (node (lf 119311441649815) (lf 127554355527716) (lf 119311441649815) (lf 119311441649815)) (lf 17114783987)) (node (node (lf 14429708439) (lf 16107462768) (lf 14429708439) (lf 14429708439)) (node (lf 417835) (lf 11677564974) (lf 417835) (lf 417835)) (node (lf 123160135106716) (lf 108863999754296) (lf 123160135106716) (lf 123160135106716)) (lf 3391773)) (node (node (lf 1351717) (lf 8265096191712208519192) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 117661971955796) (lf 55531042086981) (lf 55531042086981)) (lf 16443580645) (lf 3375457))) (node (node (node (lf 79791760605869319544422404) (lf 13087506460) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739125925) (lf 810734799445983262) (lf 130303739125925) (lf 130303739125925)) (node (lf 102158438002440724053245970) (lf 8707836057283482812428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 140203773485231)) (node (node (lf 29139004497941) (lf 1144013269854871604) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447589) (lf 8264925065921484406828) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348761) (lf 108864805060676) (lf 53332287348761) (lf 53332287348761)) (lf 140204310388959)) (node (node (lf 10330573028832560988180) (lf 85772107743256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094009373) (lf 8265006135112823734324) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 8560262135479863541828) (lf 1826975) (lf 1826975)) (lf 3211559)) (node (node (lf 8412490009117514285188) (lf 7084306414808068325404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503794375) (lf 81372987424776) (lf 15503794375) (lf 15503794375)) (lf 6912794663) (lf 3162479)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 2751782921) (lf 810733699934355484) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147973) (lf 7969876220142187741192) (lf 128106595147973) (lf 128106595147973)) (lf 132506789388489)) (node (node (lf 909820592747806859) (lf 1144021518340046878) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403384938639) (lf 131951999451166) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237781) (lf 127553281785876) (lf 121510599237781) (lf 121510599237781)) (lf 1153054011731837160)) (node (node (lf 117108525670533) (lf 116553870311491) (lf 117108525670533) (lf 117108525670533)) (node (lf 16577454247) (lf 1008900880974053420) (lf 16577454247) (lf 16577454247)) (node (lf 1008925627771322520) (lf 134154915053656) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 141304291786976)) (node (node (lf 1279072873654419468) (lf 8855211858086892765208) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564847) (lf 116561118134336) (lf 1564847) (lf 1564847)) (node (lf 876611) (lf 140753327095916) (lf 876611) (lf 876611)) (lf 3375433))) (node (node (node (lf 10000375941) (lf 83567984533528) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 9371900838335818137628) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181279307) (lf 82472767504396) (lf 7181279307) (lf 7181279307)) (lf 7315742765)) (node (node (lf 94568470126724) (lf 954857689941966892) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362444841) (lf 7379508369780556333096) (lf 4362444841) (lf 4362444841)) (node (lf 65426915254295) (lf 1228822) (lf 65426915254295) (lf 65426915254295)) (lf 134706416615636)) (node (node (lf 118207768879251) (lf 1144030862041055299) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 98967723868206) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 9445705833427346587684) (lf 6510321741) (lf 6510321741)) (lf 3211529)) (node (node (lf 122058542669974) (lf 7896071238244798824472) (lf 122058542669974) (lf 122058542669974)) (node (lf 140750441906360) (lf 139651399532616) (lf 140750441906360) (lf 140750441906360)) (lf 1990819) (lf 3473749))) (node (node (node (lf 13355786375) (lf 878300893853155356) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 774706002426953758) (lf 11611234443) (lf 11611234443)) (node (lf 16040681615) (lf 7305793435686459179020) (lf 16040681615) (lf 16040681615)) (lf 69826572574767)) (node (node (lf 106505) (lf 13087653934) (lf 106505) (lf 106505)) (node (lf 1990835) (lf 8265105207707556298792) (lf 1990835) (lf 1990835)) (node (lf 135804116066455) (lf 107763280150566) (lf 135804116066455) (lf 135804116066455)) (lf 1144050111280365782)) (node (node (lf 13745439023113) (lf 1144046259834699888) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 9371900848231422787630) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 134152767569976) (lf 6510338079) (lf 6510338079)) (lf 3522845)) (node (node (lf 88255274414891845003001860) (lf 9371909843336049639448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377215173) (lf 8855446079352376918102) (lf 125908377215173) (lf 125908377215173)) (lf 15906676933) (lf 3490145))) (node (node (node (lf 92919001325701) (lf 878296495940796446) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 864777994974527518) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 108861181181966) (lf 14430134419) (lf 14430134419)) (lf 16040911023)) (node (node (lf 46732801187861) (lf 1008911880586788928) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 7379508371979579588652) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972287513) (lf 134153572876356) (lf 48933972287513) (lf 48933972287513)) (lf 1153061708313116862)) (node (node (lf 119307280507029) (lf 6641539518842936737816) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559213) (lf 954862082686812212) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 129755660517446) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424565)) (node (node (lf 10846892702916925472774) (lf 92369446043676) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14430036103) (lf 90169080578056) (lf 14430036103) (lf 14430036103)) (lf 15638257831) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p29007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72476c4ec9813214e2725c6330ca1204e3408e44901b01a47644809893214e2230c4610a711f9e1e5806909be10023a6c6650b461fe440987e68da7011c1f3446d8aba392a09cc4fb13b100162f786310da6202440688130f161f9c3a685a3000a04e2234c4690a6a11b23fdc80b0ff53c4e2fb805503920a5c7894f15831200e40464f138c62080c33287ff8ef21e2c3ff4f118e2e3c3e2b585928f0b20943c283589e1b0e7438c83ba9e170e0c1864ee18392087c7704f098ad21632783c6ab0dbd3c160c48f038072022225ac039010d12c6258852f09690fa61e483e89e0315540d44eff8a6e14d42704efd8bfe091c77dc42d1de13be61e4804307cd0bd617c82f506cd3bde2cb8e8a9d9317f41e584231d9139061e585fb0846390218fc14b032d0c6e18d831f06cd3bd640987e70b45201e40888069de717f420f8ef18bb218aa777c01d017900ae1e0802b07b53bb627486508f2f1d5c3b1473f8e7e1e5a775c1a50259198e34486629dd307242fa82049dcf07242fb82049dcb14ac3e688191dc71f642bf4ee1852a080a76fc3a91dbb15e40df4edb8b6e1a0a76cc297040513a62db86be89cf139c29984e89daf1aac2f185c29dab121c1ed4ed38a3e0fd428c4dcd87923732768c18300b60232195c60700be1002194c32906c20caa767c0371d0d3b362eb862a9d9716f42d88ec989ae1002763c00b02b53b16126830f885e023a185c30f06ba0c2a761c55d072a3b063768ebf9b7606d275ec56f07ea138275dc5510ace163a75cc1150aaa12ba75bc5690b253ad62ba866f0df1385e1d38e169d6700dc0438015017133b67588c9502da33b2758c16b02e23272757c3311d4d3ab66958cdd05da3292755cbf5181a0bb45ff4ea9839e01040f94ea793720cdc5bc4ea59d4a3274676816119813a967528c9502d23242752c16f02c632ea751c0e702491b2635b8a3c8d871544287858e8cb71b242d486c28caf196c2d386568ef720043bd4ea18352039c6eb4e9f88da119404e80d69d3b179c0fd449b893614e274dc09701693a6635585e30d813a5e06580269d2b0e7c1914e9381ce056a748c0e702553a3e3538e8d8c661962745c09701ad3a262b785389d0f025c05c4e7d821a39f2742c3991c3d3a062968e809d0715a42c78e818a62119273fc3c90aa20faa2cbc577037d16562cb852d0b2939f62aa81aa9cf719bc3914e79850a0a3412f80b69c330e9470c4e778632138a73ac56d0b1d39ce04b80b69ce3074c12f80269cdf36d41a781249cdb0e641da4e6b8032170a402c5f707e30f0c1f847fd8ffa2012734c2d706cd393e0c18e4e89a3074430285c281d703ac26884809ccf15a42334e6580b2395239fc8130e7d398e3f287f09cc309741504e5f90361ef640787bc9cbb1a0406b84669c130f24215803d07d1205e0e38e0903c11cd640b87350fb2160272dc36f075d39662a086e2987300bc01a8c388f3720443cd4cd199a2339410b8cd699a308b41108cd083bb071c0ee4e5780b602223c0c5690b1d1dd62e384110c290ce619c877510221e0272ac25d0136035a729cc4b01b63202728c0e7024d02fe2bc83a90dfd02ee05d800d017d373e1d08dce8f2315c436e86fc8a470de432486e689931f7c3f0879088b315ac264445388a6148c22c44c98e360efe1ce86fe877b1324097c7370ec904a6094800f025d02461df835b0779023e048800b011d393e02d808e9c9b011c1f24e4b8b0639263778e4790461f5a3a9c80f0ea539161d387009c8717641f146fb87461bea720c4d5080138fe04d829b01ad38f616f83669c770b5c1924daf9b5e28e40558a0e8f071ff43c14e398bbe0f8a71bc5df07d51d2640987488fef20443fb4e358bce01241f347998faa1e623b7c8130edd1f1e07483668ec31f1c3b04e3383ca009a39dc76b0b061cec3f14e3186be0a9a713ce270ec138be32e82a69c5b154c3ae4e2b81aa0a9a714c3871b59389e41287d69c4b047c08680269c47042408c80269c43035470fc25d054d36b62aa8dac9c3b118c6814e1b9c1a160a70cc57701aa070270bc5750d021bfa70ac3810775384e1bf83b68e971ff43a54e118d561afa3e1c8250f85383e3ab87d89c1b37043ec47c7904a205239bc7370f8d382e1c081ac9c131e643ea87729c0f0dfc6f84e058f2e204c3f94e038efe203c40d4e0184ba0a8a317c5fb0c4d18b631685a50c5d37fe39c881e9bfb028431d8df09bc70ddc6f14dfb86fe0ed26fcc34f076937de1a58db29beb0cb4155c365055537ce0e981d506cd37c612e82889bdf376c1d74ded8f1e1d5e40c87569bd7078c6f4c3830505379e1e683cf0a71379623984c89bc7153c32186e69bc30b5c6efc25d07060d9a6eec54f0341376e6e0878e9bb30e1408981aa9baf06b40d48385025537561a381969ba7153c3724dd1823606626e7c143037d37362f183e89b971db43f2c8110ee91e4e39d87928e5b1cb43f285a29b9301e46e3c147032d371607380269b8711e42574dc19032205a6dfc78d1b7b20943b04dbb90561da63f08768904720944114db981420a226dbc35d064936d61a48db386fa0ed26d8c38305091d761c381ac8e731ce43ae47418eae20643a04daf814e02a45904dad822a06aa6d5c54306de06826d4c55f1b4f0e340da4587810a06622c2c5870a4216126d2c44508c9) (ReplayFast.packedGroup 6 0x193c32685c2a04f0e3c3764f77872e3dda812c3750d6e1b92811c343076940863818594a03f078c182501d8cbe1bba80dc2d7061140662ca858f0ad61c8280bc78b089d40462a99010a02b1c5c2ca50138c82113a808ce2d035600fc0588105004d403e0c5859085e30dd417886e4a01b178c1f3500b8ce60a8a804c47d01d9401e3af87c0a00b17840fc500386f6153c31d86e6a003078c1834fff86fe3f627fec47909c53fee1fe85c29ff31ac41844ff78a161e027fac11b06113fce28887809fe3018c0134fc78b523f1a7f7c5530e3a3ada7f6c56d1b9d3fae1ca86ed1fd336ec0db4e0381ee0682178ce0305e13f9e1868fe586ca0a127f1c3b51fc30d8c1424fdf873a1c6c1dd4fdd824206aa7edcbbd09fe2f6a7ecc39907753f5e24b85389fab154c7a745338a6612aa172c2e504e53f462b38fd09f9f3f3c2284fd3869e02427e8c5030b213f3e3d9875a8f171e2c40f4455903a1ecc22a4fcd8eae1d427e5c28304c219427e4c0471dad3f1e2db86509b670e5c19e8db283e701140f94fc582621b2c1934fc3840e0a827e0c5531c153efe2a981ac9f7b0e5c1a283b88ecf1d0c3b34fbb82fa3a4a7dcc5db1f6f00ec0fb4f43884e3d0a6e2c0611b893ed62fb8202853f018c14f4fb3808207da1f4c5e707d13ec612081f886770eb419d4eeb807e3baa7c2c5e700923e127d7cde104253eb63e284c49f57010c1f2402f8b9200ba7d4c5e700920faa7d3c3971bed0fa602483e889a7134c26785388e971d2c0ef4fa5894639326e6c0471b99118622e84609db317cc76c4fa185d23e827d1c5d70c4d3e862e881de9f3f0b5c193474b8e96040a7cec5fd1f37108c3154f8780ce3e1a7ccc60b0425395e0c18e56805f00bc13581dc806700cc17381de9f2f1ef43d34f9585ae0e7c1934f938a5a13927c8c3831be104fe09f80ec9f1f176c0fb4f8d8ede1fcc3094e8988f23a227c5c5330b1d3d262fc8f489f1300ec1434f878bfe176c7c2c21303f237840fb4f8386fe0ed47c0c36305113dfe2f381f69efb1dbc0ef474b8e961dc27bdc5f700aa0a5c400429f853e1fa27bcc027029a035a404c49f10113dde1a283b49eeb0e5c1db4f738b021df43ec4f7185ae0c127b7c2650b853db6299853708d53dae14c86649ed312a41f54cd3846e334a7b3c5af0ca13d961cd83ba8fa70e6c3e94f638aa21e027b0c5d50c513d7e1d183669ebb3c9c7844f5b8eae36aa7acc55109593d5e08780ec9eab14d42c94f5385ae0c1a7a8c5fb0c553d3e1c081aa9e9b11ac7a5c099016d3d2634d86269a6b091c02e808a9a5b0b7407647ed8fda34d41108d2c8c3314d42c746178ed614aa2ccc6190b32185a6e6c4a91b993d1e01e805f08023d162d283e69e87017c3e74f41807a3cba79fc579038537d61cf8df49e7b0d941964f2f8bb20f9a792c44708d53b862e38612900b180c20048019002201276bc5df07cd3abe299853708cd34c61cf8324904b18b440cc71d012120461d0880f8ada0702405c553035120063ce877904051fbe34d862c8fdb08dc10e8d308fd71e042b48f308fd3181410947e18aa23ada3efc57707520702004c74b00111f560ad83a10fa715dc0e047d18c1610023e7c5fd08011f363c085691e491b4e1e486d28f97108479744a78c02129a3cac04d1dc10f761e48ed683b70eac75741c7838e076a0f0c1c703c1077e0e381de83ff0f041ee41c9839207fa101c1c9040508060e4820087e70f0c1f9476b8f2a1daa3afc7950ebd1e1e3f087868f6b1f843ef478b8fc21ed2399c78b0e651cf63ea873c8e631f5439847b390021eca3d2c8010f491d0e40087428f47203c3d1477f901e1dfa3bec8190ef91cbe40c872e8f5f20643d74789904a1e22072c82501c9015e41280568887202c2214477902211da3a2c8110e890b5640882d48e57204439545a38fde168a3dbc7ed0b451eae3f585a28f531fa42d1452b8fa614aa3d3c7cf0a551e263e5852a8f0f1f44295477d8f9a14aa23bc7b708ed110e3d484428e8b1e9c221473d8f56110a1acc78906b11cbe3c3835885ab1df416a40e58e8a039202bc73d00ad002639780088e571cac00447318e620022399c73300113cee2a98e749e73140c75d4ecb80d23b2a762c18d1d893b9e02a8ee686570f2c1954e9d839e3a72075c3cf01d5201602a8804987300c461c4e4d8792393279bc3991bf538e61e48e389c6f0f2471b4e438792390a71fc0631c7d099e0e982668427074410941fb839e07ea0fcc1cf03f107d60e781f483ef073c0fb43e587920f921f5c3c907d510061e5840089030f3c24041f3839e07ca6e9c37b1ba50f9e1e483e687c70f241f148138aea204a3f3c6070fcd1e461d187909c6b0f2471a4f3586ca0d8c1924f33804e16cc109477588f2138230ac13b004d0a362088774840b17b40e4861504090a1e143835f05193cc6298846a9e5f00f41e585e307cd3cb633986a09e5703bc0c94f29884a0f2c26a832a9e4f14b4792c53108cd3c8e2ef8ef89bc30e7c6f047798f161de2790c52f09c13c7e18883669e37180478d4ed59cc6184a768c03d08563b42702c6331b491dd601987751c0a3b5230ace630c293b6e1d081ba8f7720643dd4ed58782171c76a44a79db61b7a24dc4a709350f6e1e083da9e3b07241024f1b8de61b7a78cc5dd1c213c5e06680269db3)) (q (ReplayFast.packedGroup 6 0xd941af8f6ea30f0d941af8306a30b032401341eb83d6021412c5183820e009a85ec3cd217946062a386e8929b0c1c184804503ed252e4a5894d0b8545fe3218b1e9c430e9c710517d888a18e28bdc2d9004d45e61c18ddf1be60b6c2e1517786f2153c8978dff0dcd45d6358830ca2831b6c8a051738a6e11928b8c1ab22d206b27b7cdf31ede0d9a8b7c2b9058a2bda8b6c0411d3545ae1628b32a2d300fc05c5167835a06ac01f8e86a2cb0b2c1628aaca05719bc2ba83a320561c028b1c54b17a1458672a8e8b1bd5457e337857507461bfa8aac66f22a945761d38e1ea2b70b6c1b35159818e06da145c28b0619455e1b38df304c2170a8aac575075244ec38050cb879a432a8a9c04307d545463818e16a29f026c133514d859e0b1459842f385e60d9a8a5c71117d145262bc83a90e01451e35c87fd0f55451609081ae8cfb19f42e1514385960b3c57351418dae170a889c555222544fe103808504ad44f63c983aea2770c640df51398ac606da89bc38d036d44d63ab90e0a2670e841b35131870a3f72825c641209544be2a790929eff3dfc0fb803b087544b66f1854f1bfe424a145c365051544ae3248c508ccf199c33585c2a2530e140d55127810a4372892c56f08d5448e1c181ef2243097414246698cd219b42e14f878ad243e203bc04d00ed09061208f86a23f178c1f1501d87264072877c55b21dd42161ba9084a0fb01e483e507388f241ca85cc56321713fae2b28fea9c070dcc70150018706400223bc3c708ed0b560e682d488870f14221473d878a1cf23a2c3c50e8942de1bb90b6a217159488550e586f643927dac0551f6940962a390249f77016c7dd503586f240d27eec5551fb93ec62ed8fb0a23b0e6c4074fb9870236b20e1c577038509fe2f0827e9ed3178c7b44f7f80923dfa3e8c24b1f7101ae03587d09d3b012474e511b8af2373a88cc39b2145445e29f8582a16f153485b51158a9a0ebc6f690b6a22706ac0d680971c494446106805904a5443e08f81aea21b0a6482a510b872a1bb27fcc37b0a9e1d5c6e081a11ff2374a884c54701f20dec0d05107840e3a52882c56b07461bf2881c549212543862a690e083870e9406a81c2a2031c342ae8580a0230e1c8084ff185b23fc2105c20b0cda380287fc7291c2d43f62ad85430b0143ee0ab8eda877b0ef40da50f988d614c42c6402d870a36b2004c093005a002287bc563026606d287ac55f0e16160c23687d70cba36f474280c1036d43ce2b6871d0b2543c62c08e479c8e1bb2877c4ef1bc93f0e1cf8fc2a1db15e41d486fca1d7050c1d08322a1d319bc05f50e786ca0d740f182849fe30a8c15380971fe13f961c18fe5060d43962a781a2a1bf437c23550e380ca3a2a870c0a90345437e745806508c943760f182589e7f0ea479f427f808209fc0fd4eef874206fa775c03f034a3bbc775427d8bc209f40fb4f69808e3da286dcabd05722b32776c5dd1dd93b5676a8202a1b30224045818d04a1200602a8800a1af00d42e981dc9cd7006c73548018bee2002864c5d5219100ce2e980328f2b17dc3ca4e1b8e1e386c37350d18082434286ac14b0325434e0be8086a1a3178413f81f69df717ec77d4f9d8baa3e723a5c5d105da1d2a6e5cdcb03b9433e01b808aa19b15940db4f998a9e0dec3734f8d9b7e0eba081c06b1f3100260048102889311243c4402f805e17247c650cb87961192842c0fb2109432631986970ca1431e1a6824e8cab17fc31445af8baa19542d78626a18b372c76c45b78b6e1962017c22d005d134631984d084470bb44784077844605c403b50c38b5e1962860c709172542fe2af9098a17b0f2c23750bb871a0eba85cc13303653e16305806b1f0942de05781a2a16b081c859c34704ad42c61e783cb09c542be2ef85dd095502762aa809d0a7105562a18e02829f053c0aa8026a15b11e428284aca157098c15350a9874215cc0ab81bea14f150c84950a58ae605140de50a38ae605140df50a18a86424c7078580a13f150c849909d9c1e160a84dc5370a6a139284cc1b7212f389c2c050738a0e41ca84ac8231b7a0e5482a81b70cba03042374ec388f215bc1fa85051d7a138c36581311d85424e1bb80a7034542462ae855f150d423e6b58c27081235f2846c2070549422e1068328a11316942d790878cb21a82842c5470d6e1ba472f908388e613cc248508182260c2a83fc06509d541f61a3820d049d0aa634082a585520d8c152507b822a3c02827c385209d1c963408724a0f3019420045238a7e1cd42915077840e0ca283ac71720d719c48355073822a12b2838c20720df3cd4151506d8f2614aa835c3a70dfd41a62a98dd8a0cf03043f55065873a1c6c82c50638e3a1652830c39d0769417e1cc8df8a0bb00e4045505b8a5e1392807c553070206ac1ce871b0ad6403c1dc505986fa0d2c1dc50578fce1f44192502fa05e206a82ac3950aca1bba829c56b0b214146223809ea09f044c0d34ff981de3fe2826c3991bed412e2a586e6a093154c3c050478aa64102822c37d0771410e1be8fd8a0831c6c787503f818238ba1dfc575077d40f61be8fbca077154c75b4fd18aa23f4281cc207054540de1af835b06ba081c15186f3064940d6324854b0dd140ce2a58522a063159c2c9502f8f7a1242816c20f1d2940ae36b86db2053) (ReplayFast.packedGroup 6 0xfc182467d8cee19f2866c00b024d3ece1848045060d2eb601c824e88f711ec29c4ba9802a002c05c4b118aca0e540da4ac9872a4332540c61b07ee10d2132d2711c3209924c7c6bf24d52406940803b060909966d98ba91b66471c132833f251909966d99271073e0b5c170890115021bac338918b131e081c883832505464a1c94286dd06be09940ad8e93004a17948a0498f811e47ac4c74a819b66471c5648b1114c60b145404b11a4e20e7c103927b248a2faa564cdb3159124066d99271073e0b5c8e9890111fe2a0458886711592081c8838325054604f436b86db06be099485585c3022e1792564d1d3238e2b22588d1d324e20e7c16b91c7175a2c4451683851f66081c93d92449623474c5d691c7162249c41cf82d7225e1d5493d8fc49f67044c7d9904e9753471c5d4498f931e300a3c5c4530f1640ca949c72319e94a461be8e6c979f19245e7528f8bb6175c185524187ea47de2b791f6a29b03549204ba9a29a2c441648ba8a51b4594564cac916214a2e32e80c105492b261608ac8a3af475c377495591fe1c244aa429d8de60a72944c26320a14a1e0e981d105454a16107902d00c20a92855cf1721554a0e1c2914502423eca7f4d055072a15947f45281860a17940fb429d853a0c9233fc6790cfe170a93fc153029a009a855c2a52156083c013514b807e01041854ae7a2962ab41648ae6a2970b041668b30959f452c5d549c79816300410d8bfe931f271c567898ea4fb1894352527b97d61c245d552798eae424a8efc385023a477a8f4c5771bce47a20bbc75302ed3fee2358469088a3fea7d9c5e51f660c127e2c565072a36f44118fc48bcb0c142f28308a4ef1b2c275527587420c92935c385023a0c2c02081a6a2df111c05c513385ae44ca5a4d16f24d62d22939cdbd21710ef62b184f30779253618385e1129949c65b591c705622cca937c0c71fd549b601c8126a4d70ae41588b10a3bb045c8ee5269821e3a5a92bc39d24ad499e02c80869d37010c74d52659d16002c74d52638fce1192930cddb1ba5497e2bb8dcea4bb0e748db5193a32644ba92dc39b1bed48c63af9230a4b30e441c98a9c87730e7438c83b8a4af1c648db52558eaa0e4c6de9158a4a715e46f3521f8bf2487a928cded075d3f367e6817aa49b152492652039d16002c7395143a2862b241668ba89db7489c01b92028283050476d524f8a920dbc926c0f90341492e0a3902ca3d747ac5d5508381f2420a924c38303da47f2904c38303da4822923c39b07711bfe2ba86ff0dfa19d48a052458aca0e5416b8325246a3b0636581311d812da615b82cd16d114d629a80b1013d490e1bd90e0a48319cc1525233a4661d9291fc37b1bb948661fb8468a38f471c5d58397243148f6128869d012145f6814917d0b8548ee3818090877b11cc1de4ebf872a159475f9054a473101c6104dbb872a36ea91bc46309cd48d616b8322a4671d4c0bc5219a38e48645d551f386f647ca918c8210dd1486619e9218a45f02dc141522d837e01840e0522b8706047405981a6a453021c9138039034d489e01b8086a44b14b4298846ea4471afc1835221857a0adc573521f8bf61c0290ece551d160a2290dc3f50ade119290cd1c707060ed45d55217806e022290ac6bf061945ce2b79172a42718240318212a4230e4438291fea41f01649058086a41b0164045920b801a035a8f2c577037e47940e05209806e0a0a903c39d077136ee12e82a11c02030432e8dbb21993f960f78fe4a40b08441515203802a02da900c039061547fe32f91591b7736ec82a4e2b84ba38aa891c64f224538ae1d28e2aa3fb02cc1414de589e637928fdc131037d45162aa9144a3f315bc1d186dd23d947de75784e2959f01c40398acea3eb09741c181e3067e081c1428e010d2e09428f9cddd1ba645d60779174938f01c403a89c6a3e30d9418651ef86e21b928f6c66f0e0147ae4f0833715d138ae3398e2aa3d33a5c0e046f18d96197437851e783c60a1a8f2c13b1d2d478e132917ca2e745cc2714639888a19d431c51e187ea10ca8efc1e9060947760f4830aa36f19bc8db51db86de43828ecc2cb15d106160c281bea3af44f441651d587a6114a8e9d1c722d53fc61b083651fe13f168858fc5036946ee08d82d9237547460ea917aa39f415481f90cca39b05140e151cb9bfe4392710c6811c4147261b08304a38f37848d851c58a7637628e1c26106cd45662b29158a38319743504615828218528dfc059011546f63589000a37704ec8044e9781a23a5a8dcc1e30c761ac47f251b78aea1bfa8dac1990326016c04551b38eae43845e847cb8f9612b275cc50708f23ae28d8c2b916d546be2a786e6a35b0e440db4f1781a63c5a6efc2d91bbd46ae2a7837b232606828c2c0cf230946a60eb8304a34f031c1c89138a317462c5d551939bfe374a8c7c1ed1ce5462e8c78beb171a464c8c551a59d16002c74351a380ce084a8c9c3a30cde15d48c98700a34313cc5ec5193a19645bc1d182d7070637cc1b3902b04c2464c8a0519f8d7e0c228cec10b023a009a8cdc6bf0615449e3129126a3330d94151518f97d6463c5c651978286070a8c7d18f22d544fe312913ea32b1af48a051938c3e1a828c8c61f2281463e16b83a71bbd462e8c582b9059e2da28c6c42508cd462e87f8beaa313))) (q (q (ReplayFast.packedGroup 6 0x488e0e781d52445431e0308059032929460f190c6949f294415c82cb149d294653482b714a1456e96b860700ca395490e915b2051488e2df85ad24454cae1b883ae94b30b1415c8a58a653157c1c693278b06389c0db532594a20b0452e5321973e13ec5ca531b9522453e8198a649fbb270c27e8b9e91730e4485f487f911640cc43f45a789de2e7a0f8c3851fba22e48a785750cde42f41d18701264207c41c28df30b4e042c013866f23f215ec28c846907f24c8a2d3d14f0aea19bc85e83a30e021b6c36b83851be60b5c1b39155067e0c5c15285a7238640a48a081ef242b0c342eb86a0a29f111c98d45a784ce169c90a48b9870a0e8c16b866f0aea1c0499086db0dae47e445c914f1bc2470c2bd85191cd6193c350861f26474c7c687532185ae0e14089834122a9453e0f8866f0aea0e8c38086d7070a37cc16b8367229e042c99090cb21554c86337857507461c0436b838505ae0d9c6f981f1229e042c04d82670b72009c0328da4a63f4c648cf514f85ae0e148aa8319067e48542d585a7229e42ac076852f225148560fb921483e304740f8931b0a6244a298dc66f0aea11aa0f8c3850cde15d41d1870105ae047436b80130db622e49058f6f03e20c3478c85d71e59482e005920aa133157c1c69098a33f277427a89c8a2ab0c24355919e9e4b0b6480448b9a63622e41c283a91be619bc8a4857505ae1b5c36d8f2506ce470c068931f22aa467c08590cb1ce1467e2f2919ea63f0e1409091450aaa09d46f3830d0d7a170a98ec7b50b094c6e91588b8a63313dc27e8bd69173386498a88b89e4b19bc2ba90bd1e492a9616282b905962a9298bc2cb21b54c5615c9313858a2bea792cf3f1e4a49fa4c7c4f7174922e61c283a91be619bc8a487190aea1f7c70c81bf245a032c45c8f7905ae1b5c18c811d0bca263c33d48b991aa0ac445c531193320ac44d1498fa26216e42d3898f1ef14c3e00b800b02592a761c7838d15394c361c890f6a5a30e04968530b868a0242968c397077546be1bd87571b8243948d780a125a14c2675481f3034d0c461b3831105414c1e0999232a60b04540d75295873a4a52839c55520e54c0e2aa81aca40f0e049034e6ba5ae39ac2e1530180b2482c04452ff9be63a5a8fec1e523f94bf60598111034d4bee01d8086a5f3007400b80d69cd739ac01080d6a5ef118c21852f584a2093c0428626a5e70d340f4807f049d4bc606982a4a25f04f489751fb8aee47ea94ac3492089450e1bf83992529426e84d9124a21f0cc45d54ae78aaa0e1c059910e8e672b9c3999142a5df1adc5ec4b6986fe3ef2573cae71ffe1ccc5b452ed8736165a8acc39322b14afe07b92be95cf1ccc5734fc5873e3f12652c0f919491cce10a8733059e2fa2975c15703854ba61b886e6a5cf010c7434e898aaa3a22972cba9242d050674b8141004d1cce3998baaa5a7473c40a4733a2fe1cca8d9c00d003a04aa760c39f040e0e542b291071d820c928bfc38125453d961c08f64979f2f3c320917e979f2f3c598473395d246cc969873325c71a0496550eb840e0d1c87552e185d61d8a96fc1e7050d4b760c181bea5b7079c12852d396d60ae496952d9850618cc2f08650a5af007c00c80d6a5a74b4c5d552d5873a4aaa969d1b30e66291c1ce837f1e1a0eec3818be924e22f42968c63b050d0bbe1b980f705de380a33dc5750b86450433d8700a4e30dec93852c7807e04928d9cbeb23662ba292cc7031ffd46ce39991b324b24b1c93d92cd15354b3e16f8324a59b081c1cf8dba9e6314b479852cb840e4b261cf8e00a3af0e3c8eb52c79c3246ca962c01d001e02da961c01d016d4b060f28252a4b346cc3999259148e0dfc9608fd8a39f36f441191cea5831c0c1bf8399252a2a6a958c0d51d090bc635b854701f60bc292cc73324b246ca94ec71f1ffd496612e80d51f85408e1cb9022a3674ac45f58b6b253a291c1b99259153645648d98762a5634ac45b582b917554afe07d8a3aa57b0dd482552bba50a37fc81252b786f64ada95cc33324a2380a95bc827105a44f6175913ca56b073c0e88250a5634ac457452b3806e02da6fcc39b1bf14ac6399839b06fe408a957c2dd064d4ab61cd92ab86fe0eea954c6dd10254a9e31286a6a54b0e6481152a3872e0d0c1db529d84ca2e326fac2071be90a761038fc3054a0d9414e506f872a15941cc820706864a7483787690e0620ac1db835d06be0c9437882a2a5430e8c950506f873e081c1a1929d0ed220ac88590550d961974837529d86860e542b28ac9036a03040989199a53a3f0a0d9c1b3026241dc88386f323314a8638191b6a53f0a8c1a3929d86ca441a94dc673211905de0bb87588e671ccc8b58baa85d70dec175512f85ba441a399cae9148e2ccc07e8703225e1d7c410903317a103f61a1809081e703cc07e8732a533083c15052979b7a2b227e2cdbd10463f141b291cea52b09746fe88270ec6473a946c1b5097e1bb26eec5db050d0bae3ab8dc11bba0bac6e9528586e6152407f81a09bfb0dec2a787571b8237f28e7c395239d49c69218dff209537f68728dfd0dcd1dfe3ab81a085df1d643bf82eea4d700e400b8124a48b175c360523187320eda910c81f0e72380a8f5c00f002e021a8e9c54f06f648c48724b69a4422da455c51c7803e004405b518b8082) (ReplayFast.packedGroup 6 0x9f61d388130aea3804151836506be18dc55a8575219609f424d865893ef046c0918086811b19bc1d39287019a034c409857521961a848f189f7062e46448a0808d251d27de1d385750cde1a8490f9287019a034c8658e0105461f441b2835f232218ac046849b8d7a0c32181c4ad060612aa113c23703ee034c11380cd10260e9c2ba866f21961a8494389f706420b5c24d84651b4a14dc29890af2281126e2ba866f2196117473c843b07c2126c804802693ef19bc11b81f701a6089c35083a70aea3804151863713ee2ad623285370a6242bc32c49f7846e07dc06982270cde1a841d38e01054618dc7ee86f588760bf61ef865884fb17847bf91f0844f1a7433783a70aea487c113846504fa4644315427d8a6214dc35e85d90955089e8c88fdc83ef1cfc90592d70aea19bc8658719046e07dc02c91bf010e3a7c06b83f70236108404d84b10d7a1aec8be8aa483ef19bc2ba9183242619bc11386a10dea1cfc0f8857521961c640fb8aa5070619348ad8e6b08722ad20fbc66f0d42482c2ba90cb0bc209f499181f6844f1cfc3378575044e482c02c91bf084e3a7a113c66f0aea460c34e873f046e07c438c86f52426480c17f82fd044e0c646e842fda4060bfc97c92d70cde0bf48fc89f702b648d217fc28715490bf62ba90cb0bb60bf417f914109623bcc6d2449d893a3f5a39fc3a90aea070433782370e7e49a48a483a90aea4d246d290871c6a2b1c1c1913aa10f06fc23290cb0af62d0426c8dcf0a392d062988537095a12ac091810f06024bfa55ad087269a2d0455a534d89ea4d2e5b282b917492d0616582b71681421e10d933315692b1e84385df0d412ad655a82b9158d4d26337857522920ea49a452698aea432c8a483a9243e18ac2d686bd0bb24d2423285370a6212cc0919268a6931f9c0df473f8e7e03549a3c7190aea19bc86586a1267e2a9239fc5750cde0354865866f0e32186c30f914907520b5c36b9157154901de39f8076a2af0e0c8ab534586b61c029a1c75726832e6c58a90b7145d4cfe1c19322a67b4bcc52880bca67707441275335867e0962999cd7b1b16103c6124277839e178413b86589fcf0e0c7f3517b802202f213bc38304ee07b48bd5323874637cc81551538bbe454a8c1c3a30e01023601c918301194b3e1d186d7259d425e16282cb15613c666408c4b01b2301a6a8c05f0076022a4a6ce27036908de6a881f10cde08dc2ba90cb129a1a847af93330cde1a841c1857521960a0c0e9902a9cf347e4035494d929a35440f8866f046e15d4235844508d2432c34e85fd0c423d7c1c191e721ce39e414291c7007e425a4a6cd510e3207c433782370aea11a48658f19154a4c8c99a83830d3a17f44a6862aa64719bc38c81f1046e15d46a88f19154a11ac22290cb24324c8c99ac6a11ca64cce8e3902aa6470e0c34e861f1cf20a1c1428011007e0d9484bc3630b860c3435587009e3319bc23483a710260a9410782a7062e3f748c38f19232135460f882371aa2078c7afc0bb1ca535460e7866f0aea08dc235844508d2432c6a88813054a083c7ee91410bc246426a8c5750cde08dc38c81f108d6111c55281ed1a7302dc7294d2f8abe425c0da4c17a2821c0217bc03b237d0bce17b82f298230b5c7af422783220bf40cb421b9a72089c10d8233182d089e60882271a5d34e669c8c310432354298fc4d9037d0a2e1c18043008e0a2a89dc3a91be60b5c89d86db07ba0c1a52ed31913ba13bc4ec4a5994b2297290acc4b01be301a8f8c0650dea181c5db86d508013f76337857523f20e8c20086db0e010a3668a8d1119c2343c67c8c9b0be60a322d3c5a7174939ae1c1866f0dea1b6436a8df320522edc28b81ef24060a1a5dbc5c3250e39aa4a6c5d71cf20a1c142803f23e1136e26d84608aaf13f42808bb6846f15ec0f885570aea19bc86591f907461c0436b86db242a08dc28b920325ae4cd481486a1050e479c2ed8f508a2f0974891928722f908de90a857b0cde15d41d187010db647e486582370a2e25340699287080236948a0931f1e3217847ee531fa50e15ec28b86a10bb6175c7eecd0f263e0d041858107022e42aa4a6cfdd13ee0d044a64fdd88023a7a4fbc06100c648d24a6c57b0a2e4c8a11bc71903e24854337857507461c0436d86d723f215ec2ab80c121961c0c99a80d3019a464434e8f190c7602ec2bd8541129a13b428c8341227e33ac7ee93331a22312c11b80a913ed3f7684c8a4d85960b14526494da50e0b5c6878fdd068244fc4a6835f05460c840cb81930102460a7eed3191fba4ce616289a0a32319bc1d192870aea1c0486586a123c6464299ac66f0aea4be4240853908c2111474f8e6b00b2187c35085df08694856337857507461c0436d86d705ae432c0f89335017639cc8e38383238600fc0f69029242a450299ac66f0aea0e8c38086db0dae0b5c86593350706470c6f9902922823774350533581aa19bc2ba83a30e021b5c8fc857b03e2155c38c81bf1b9e053428c84810a72118422293230af6146499a93378d4210c42ef8658a66b18945524a078152281a999ca2922ee2c32559c0c711a52a965528ab2a2f745ec1b34ce785320a5467353318f6a160a995c38d2655297652e82b114d12ace55982b705622a9a559caef05822aca997c3610e014cb62d885a50d7d)) (q (ReplayFast.packedGroup 6 0x42527bcc0611ef1386e2a08e1aa0af01a482b4faf86de3eba861c55d15453f962eb8fe4a17b0e4c4404e498aba39242c050af89ae377a84ec9a109ee2cb26e6c3071b9a0c12843c3790dc93fee1ad83269e6707447994fdd94ca3f5e85b89f09f5f49440d1413f820e04fa7c7c55d0abe156c54c48b9818e22e27bfc38d21ed3da60338e929b733fe487283651b71396e1c68e5a9eaf031c8d64f258d3611a273cc56f09c5391e7b491869bbf01a42004da5802a002c05a4d878abe42726bbcba9035930c68928400983f0e5c1da427784ee0f92304c5c304c245f22dbc5b7183e1824618428d851a12ca6b3c5a508013546998882a9a73391c2c14c2385622c5a57ec2b9058a2bf25dcc36106b60c1a5dbc01d001e02e25a0c44d189508ae10b822b182919360e7864c958f0e0c142918f051129361c7846c93ef452c73949a3a5221c8a4bcc38522891f2e1bb91148deb46740d546bd8e762b2235dc36f034516de2db8d770812361a326c1d3050918262038c228b6f103c20a8d668a2f293499244e9a2963a1a09fc47f027d127685b875f104240ca24dc14b2469111671a83e31c9a178c18543039c721a8217ec5dd09d21962179c5d70bb60c1a145ca3f09fa25e213bc049051508de5f384ef17b9082e2ae90f083ef0e1408e8043034d07c62d485b681a30e148e88309060e073c8ce408d809615ec6d98722809719bc0688469011a012c105807900fe08dc2ba866f03e203440fb90bd08d6046c29b8531088e126c283818317721002105c66f01a211a42ba866f046e0234068804b03e207dc2bd805f01120044091803d217a11ac29b8531093612cc28e86bd0d763fea0fbc08308d6111c69c404b8cde0344046823708d2012c1a6811b031e374426b8513101a01ac12b404b8af607c411b80d1011a012c0fb8e78809719bc23483f90c4a15d42358447088a14c429b90bd0d424cfc05d86f5009610744fb404b87c2012a087c3211ddd0346068810f011a08dc33785750af6432c13b80591e0a082c179834d0a0e060c03f82fd08ca3a7c29b83a7250e2b1c78b42fd80b215d4195934509390bce02c8f050aea432c28e8089260211e401e83a710263ca436a86d908ca36945db85311aa1082e1d4914925ba082a13bc0d1021e023411b81f10cde15ec17991f90a3a0d3408d818f04ee025c901933d0642204a13bc237011a043c2bd80d123f2147413b81f10cde0bcc08d834d031e018416c857521960bf48978f1685fb19bc2ba8f7e85e715d486583a92292032c105834d0a0e46ec16c8e9725e6477413b806b0c121af46d287ca85b3073c99d4277869a012c25091dc84174c7c28e40d1821e023411b81f10e3219bc2ba87030c4a432c35080d104160164041842b084a11946d28e9f0a6e14c422383a7250e3c5c6ef89f6841719bc31286a10aea432c13b81e30c9a193c129806322c20e9c105917884ef15d486585050a2613b406080bb0e7e09dc40982f305b20c64103825685e7369417e843485b3117420e880900963c9478b42778a82268c52c40d18cde023431286a10aea432c1d49149019603440df832104ee020c99f873f24fd09de99a825705e609da146ce350615043e08785750cde432c046823703e20a3416c933f23cd0b662ba866f2196025c05b8123008612c435d82d924060e9c105851685b315d486583a9229206fc5a09262851b19bc11b808d021e15d47ab834d02363744863819300fe446c146823f048e0c2c35086bd0cb23f746d2428d8aea19bc865828d074e204c9438f1705461f9c16c847d06be1194182853106050a3610a866f0aea3a7c3f3870106c20d6c182824b1c6a0a32025c12303d2012a7bfcfdd1d3d3d5e0878e799a1e47e41134e3f858a0ae4459410f811a08dc087834d0236161a087c1f1046e023433786250d4239e40878e3f010639947ab4e3f83c610ec12983e11c7e3d5e7398dea821f19bc11b808d0c4a1a8438c8e790aea432c39f83171eae01640418f7f1e2e043c7c78da5266d3e3e1d38421040e12c4151833f259e1af48c44f7f9d3e0fd46879315131e4c427abc1f1156939e62ba90cb0752452406a80cb01a206fc1908e7903c60c641284e7986420ea439f8e7901063de273cc6f5266a095c179c63705e5268e2af90bf21320e442c08b47134649cc3eb4e6b94c219245464d518d7a12ca24ec57508ba100424e8607265e0c2260bc2d707460c8a5dcc5b5004e2b1e16c8f5693ef1cfc32c80270d7a043c25947cb85ae0e8c38086d72282455c8bd473f8b5a16ec32c413f85b204fa18bc5a521850c0e71a8302811b023411b866f0aea11ac23485370a620c5c02f89f709363ca42128701011e35441b0835b031a0c1224dc7cb095d0c5e04682ff9902037460341f7a3f21472046c1f70e7e08dc337857521960bfc02c89f7158e0e9c40980cd250e02347948da504ee126c18b91950615126e70082a30cb20d941af849a958f01649058e9f084a46fa17fc66f03e20bfc1d3881301a62b1c3048faf15692b1e7008ab58176485217fd34703ee1cfc0f887190d3a482c96b85750cde432c55a8da524060bfc2ed8f8f07060a241b18c16956b01942118fdc84fb0b145584227a33e13dc2808bb883ef08dc0fb80d3044e27dc409873f0cde023434e827d062e18241908faf03263a944d082c11325) (ReplayFast.packedGroup 6 0x9744fa8ce0a11f19cc4384911a322244243fc54110fd2356979855d11aa160a6a8d2f30aba19746a89055217a1bba43fc87f0b053c4e1a28f369b0b1c345264d7581f2326a617c87107960f24847869b1aea36142048c2e91ab21c432e87d7104623526a1c37d1e2534ce6a182211a653f861bf8fe12555215642a8154a64721dc98fc70725e721c48c8896492231c1c389891091ab1bbc1c783930ce6235289ad1910e0e259245ec653117a344a7efc7291a353f663498d1296830dfc7ef48c599f22d04689488b8e3e3f621bbc37704de068a43fc7d70fb2208c6e0887f20aa2312429c5410aba11b42c18353072a1f644299135111547261c083b4a18b150c8e44dbf9efe36fc85d4e5d87960f2467c90c51a050f362ba83cb00360f340108e5d08c9423e1e583c925e6423c203930f881e3072979c3cb0792359491cd2391af949ce38991ee9eeb0e9c7ba51e389920eba8e5c04b236d21de0ee8876a39315fc70781549c4f389c2bf51578722455a8c8c3cb079a15d48e550e7a3920eda865c6c122621afa248d285200e1242851cc97193916f62d585bd0d813dd633882a69e270cf47ba491986fa2462730c3a9214537b68258641103a1ecc2294d798812302a393c7270e6524b68739000924737b40d0491985ae0cf418448d183c60c2a42ace0f0b0916ce1ce9058890f1f646e09024840716cc10184870b2916ce10185b30b56189c3c085530b2a1c0c42a48c5925a40cc46848bd917a248c32488c4917b190432188bc8407080c1e583c9086224626a5c4bb198127e61bf8fe28b9f0e64730421d8b9e478a101c20324e60f2c2028d028407080c1e583c925e6085498790cb048e09346ac91911a9627e46bc821d075a4c7a6bcc68521961a6c34e8d8f1e2635e298fc90b25e6080c1e4930f21960934048519187924c3c86584030b6616ac313930f2322363410192f30792432c1238d4d00aa092c66a80350ba609346ac82150b7a1a5c6c78ed90eee1dbc7d081df1b220b849225191a61e080c97983c92196091c6a6824b19aa085498f91910ed94c7e13690d6a51314b40d549f9a51227e468e5289a61e0f249445311977236d214ec3a305394c3e1e58d04a5e70f2c68284030b6616ac31592f2a5ff0dfc78652f38792432a944c40719f531de1358c76a19735a42038d8a8407080c86545f3806a17ca4afc7070e1e257a865cc2507960f246b484091af521c64ad85b90b56194465e892890ab077443883cb079210cc21883cb1a06100c16682bd100221541238ce0997b190468944878d360f3e2b490ca83bb121c94492f3079a0f3c0ee85890b1614e20eec3cb03ba32f2979d273079634342028f1f1a4143162038d1083bb0f2c6818d1b24e6102420185b30b5618ac3138f49042a1a7468a8c071a26093412582470b9a33ac66a8ce1006a015486281dca5bb03e464e49f9880616cc2d58626840727e41e583c925b901460288202a473105491c52dd983a101461049f9882627e26ffcdff247d407e16b8383203d369e2b18da689370d0424d52699f9e490a397c1cb039a1cba7b5c3911ed5227e2a790171f31121e44f8953090e3c7e9348d1a890f3c7c9398d0f090e24ea78fc9192512143c78f5289913e254a4a4c37d05ae0cf47fc489f925249cc44f87d90eae3704872844d1f31227e2a785850b0613b42ac855f0ab6157444f928907960f348e5489f913e2522944d27112b53f3e0548fcea4e70f2467c52698b1616246f352638eb21ef424743bb86fa0eea858c38f075d227e8588157113d491e1c986ee9bff37fc7cc51cb8cde119278fc3c9079e154478f84ad22f31ac407791aa9e3f0f241e791789583472c7cc4487890a121c8d549f987960f242068d6493eb0c4c78f46378c6618dc153498d81f603dc4fc4613958227d407c898c8b931724309521f87023f62685c3790c8615043734cc78702444a65ed21f1a1d12ee25d8cbd097e342a25dc4bd0976331a64bd247192e121465152478912121c67f521f9a22102c68152138aa2163a677c22d045233ba0eec26d045207728f8c37b1bde3e62869c05b21a5479e32086431641168e8f5812a81e703cc2d141c9852a01440e44ed58442015476a51e384da077262bc26d18ad477602e803b047e022a8e8c75f248546ee2f18dc2a35b190470d519f8702069a302c5f90c0a094a76ac5ed1da9465607c81772499461e32f846c9ed7031c40b4d9386f2190c70d48178abe150438793268fff15b41cd81be8be7174c40b433986723b9a10ecd931b09080e14c821d0be6080c3ff8f6a9b27364c1f69186a3231f94773518f80b202228c3cd75080a36128c1c2e91ae145f666a8d5f19570bb4655517b86b60d743f3806b064545e62a884aa97870e049814b23964619245e151619b1a36742428d6ca19f4c3c82e4da59b4a433a8adc37d17720eda69cc55d1a71205e40b81fe9a7f01741094d3d9a7a1b8469f50cd802e43326e1c5510a06370a3cbd23f0f2e06d28abce030f2e43da8a5c34b1bee02448a2c39d0e3d3fd616b83411fe93fc61bf8f7685b70b6c33f8ff0a27f1874350513ba04a1adc81741b9872a06e2618cc3108d1228e1c9820a8437086c451512f868e44fa892c347225d44561c0924682ab0dcc0aa50f5819a4a2233cc67923c543c60148cd4a18f0e5487a50958aca)))) (q (q (q (ReplayFast.packedGroup 6 0x30dc6238c390ba600cc3b687730fca1e6477383db1892100c3f3402ba67a004400f8ab3190e02d40e985bf0b5a228445981d503a20c9419183670d7e311462181cf18820854626802b186e0b9c0b788490296161c0cc832b06723122015c483060212a47518c4702fa00d42e98bef082601dc0154c878b5a16fc8654ab3803e0044459933d18a602d499a934519e60e7c96b8c87267e2acc442533f8572236a679c01f0022006406881cf19b633cc0e981d5267d4d1600f8011003203440e78cdb19e6074c0ea83a1267f0d9c0d28ca305ce23c271fce3f052a234a459c8a106862324162890691434cfc45988a0a67f0b04455533d919202ac492533b84de09ac66c53378cb234a299ac397070237ca459c1d103a60b2c15b82cd116e22cc4608399201540ae43980a71191226e38989068db31b6481542a7873e0974153838706ce0b7416f889b016202cc01353318ce21c02997c2071c754c9e05580a91421134615384d105414c968e787d6a647005400580b682ef05dc91f4f8d9f1a06d298fc2d706820c22979c54d01523eba958c5470ef914a62a680f9033e0f4c3ad87590f661ef42288529091d49fe1b7882710561d5c3b481a301b62b2293cc34f2461494e09984f71a5d3c761d28f1ca45b022460151ff891e03bc89451e58bae38428cec6811d0946461cc8db4a31313dc2c051878702154c7df9113035546162bb9141838248b4719513b8ab6371289ac6d90daa170a88ec4f721f9444e3ff8f792239439e2af8f56a17b1c341e54dcb8e1a372a858c3f51cf1226e12e82a11be2226c141505184ba02c40669050a15715ac38d839d0df9423e340915c92470dbc4918020a1030f4c22750539b7a36a2815c5710df140a61c7836b0a9e1c2495c4f1d8ada203c00981be9b970e3c10544918aa6414a1dec54901fe124210cc133077900a60148219009a372c78e5011810201ec0134f95843e3b627bcc097007e004a70dc1c106b606b240bc81706a6386a6e2c53d0b01002691f800921c91dd62b38774929b157c4a6857e8027004c6e24cc78026331a16dc01305b51bd600986f481a3004c0684609802618227b7c01323393d6e009927e8283004c0a046158026185233dc0130cf53cce00990aa8cff004c33f467d802619f2333c0130ccd3c7e00991e48dff004c37f4f1780263c5a74bc0131d2d3b5600991849d8f004c7b74eab80264622738c01322813976009902a9c67004c88944d180261342712c0132021388e00990288cd3004c334414f8026053a6f3c0131c4535460098e249a8f004c7bc4ce5802639c22e1c0130b85009e0098026985f0df48734c0b8e3e1cca600c03d08420f9a2dcc5410aba16e25ffc54722752c1e01e83e4931b196c74c84ac92cb25945808641160d259632486431701256e2ea895a92bf01741238f1492b71a7432949538a9e3eba49dc03900b605f404449298b4a1b7a488c36f0a86361c0d1490b866636fa47ac4790a0612aa46fc0432019067e07c819e91ab004c1448285012e38ca37bc6f70dbd23361b2835f060922f665d8c0302be3252457c993158a0ccc5664613931a184a44dc0130bc2134243fc00f1d8d217e5ea870d173508e66c68c6d089a35a2110c2211816087c672422184720884600485386823e52426c32f1f8920d62618d048cbf0e840a183411f3d080e3de87b08027004c101890a8b831b2c877420384060ae416582c511be22bc96588cc8993150c88084c900410f367ad87d887970dac19983ae84571c8475b402186de42c2009c0130456254c10188bd07960f3400980210456254c4ad889b12ca24a41ca91ff0a7e431c46f43cd879a0f2e10183cb0b823a0492945c1802608ac4a9895f12ca004c4ad85c1106a197c46f48358b8208ac4a9854108da0e4c46f45c18042080c95841dd8e1607722dec39710fd16ae19e8e3a83f3157480e41dd8726461a012c3991c01004e0098ff10041006e2ae85828027006c009802106fe0e5c1da8343010e36cc2d581f90b7a08ac4a9931f115e077401280711099009600980211b6616ac1bf8397076a0d0c0fc85bd255617041e58025003630345ff8853045a085c2aa8c0b180247a47928e5513e907760128013024a20d40388eab03ba217a41ac1dd106922f638183bf12bd2206383903290ff0cf47cf4877872a43da3f6d2790fb108a63f68229045a085c6a3487186964202429c8f50d6e24ea2dcc7350dcd0f3e1c08f76804316e42d588bd004208ac4a9913510ed0086010838104060f2c74091708457080c1e7421b84563352101c21b12a6080c2a98de7043615a44a943c98a8e11cc07d913a844f06240d5420390e2086c4a982270e3a080c133c3972555080e11385b90b56004c01080bd0cb221c410d89530e3a080c04886a71d8a4852113c90b25e6086c4a982030e123c7a10dc54110e2086c48888d4843721c43398871226a086c92f85411aa1086e98f887100260084429839b211e4c8c13380b92556472434d808d068615ec2d583cb004a006c00983c90042021c79981f9185e10d485482270a3a086a133d3230b7221c48478853073600940098021233e382c2aa812b011a4aac88a826705e9214e98f92f30aba21c48c886850cba0f2c1e488531a3633e468183810d36150443f8e5d1a2211b42e38389072a0e4c1da88811daa) (ReplayFast.packedGroup 6 0x16b400880230b7e07540e781270d7e0c341ad86fd0e2e12a2079c89510e6024c16c9021065e0dbc19c83af0f1e1d5c079884f190e22fc91f40f390e6024c810832f112a1f2c07982f905f6370a3e5c87306de24f416c85ad0022008c2df81270d7e223469487ca912b42a4049487b85b2024c43985ad0022008c2df9021116221cc04982d9204222541c7838d071221ec2b388eb08f2139448e86fd0e2e12a46f9491d82ae0ce2475c2d90b5a004401185bf03aa073c09386bf112e0c3425489610e2e43b244ac32f06de0ebc643878f0d621d5c91f80ef1b8638fc69488952212212245fc6b1187122ce82d858c912b247424e88be90f7225481082d9012621cc2d68011004616fc45886dd10f512a61c184a890f70cbc1d5872112c20e3c079838305f20bec43d8dc312620b1c45f4895a0420cbc43990151166225417d88ea912b0cbc81088b3067e024c43988951b860be4475c0f312c1225645982d9012621cc0088023112922ce16c809310e616b400880230b7e22c636081251b8638fa44ac1271a5222543c6878f10461d5c427910b2152225a44ac87300422cdc15f88b08fcf1c244b042d990e6024c16c83410fcd21ee2a4836f039e321c1d78faf23e21e3c3ab923f01de12246948d3d04e223223f3c7e710f620de38187090f2225823f3c50b1d750b6616c85b50b5a07440e792f50c5222ca16cc5ad0b7e0b64360809310e61f9c41b91ab01de370c43dc937257623c241bc09305b216b42df86c10ace0044450855111ea1b0c1f347e78e12258418ccd33267d0b666798383017b02f443940938632024c43982d90e7f1c5c8af40bd9192004400f89250e7e02f4057912a85b30b6447489570fce0e347f688968fcf47c4320892485b323a4197894312ae0b1c46487e711e20bac3b18fed05b2225c0988da68fcf0e0c3f34319909221cc0498837112a0ea44208011004623ac38b887b21da23241c1812511e203dc76e8319192923ae1678956912b210419988f10706232443d82c712ad21ee69982af11b520de41b8d331092153c0e981cf1286225c46d8f7f22ae1d8c478875721ca02841578de9119120de47480230032056c41b887b065e0b6243dc54f06de225c424838d1b7e4ae4475483791d2074c0e7887b21ca028444a8de9106d2256011801902b6074444a487b91d2008c00c815b03a221ec44ac32f182d21ee3af88211f3218ec0e981cf1b6220de1b78837128636fc44a82c710f538fe4508033235534a60ea81cf1e1520de41b82c7108d248e23983bc905f0cfc99747e783aa073c0e2c30722f20c12079c38f06de07540e7854f0e12321c8ba8922812721cc1b785b5038a16fc36f8961071e1c2441789430ac21f9c0498849127a40a401091f1190e1e342e588230dde409c31886cf0d9a451a049c5610a9e20bc384838f06de07147f6889721763e348f88c8712463ebc3c68131026e172c6de88231a5206dc885905511e2024c36786cd0c6203ca3f3c1d103aa0cbc194832502621f9c1ad83a119e6225c47892e1036933ce0ea81cf19e5376e38b90e89a6715ac83a4d318f1a36f44118c7e8ff31fe43324d2983a207540e78341246a0d6c679c3050236488a678c5090b2914ce90985510a650d5699d8c5104de09b462042f180ee0d541784cd98a8249ca643d261075d24f61b79251249d213e427924f127931fe564928b20a9312633882a2987303bc6e147cba1761e3c3ab924f117e0e343e5924f123930d627e8dc491d31c444ab485b8b6a16b40e880110032073c044862704a521061d48df290631c4c4a747158e2a255a019c03310622102019c03310b623a2559c1d103a6402a45bc4a912060b2445b495b86f246b2111c39704450a4e411878505261bba471c705203923062878f088447232411186491249228645088f0916b07440e78d32916708a445548a18d6e24da111cdf304460e04008801f113b02d490a422391420e04008801f016a0df42d680230b7e073c44e92b51cde1b048158c3718a6088c620489d8702004400f80b506fa16ec126809112b616fc0e78c5119e2336499d9245116a0ba4694486983a607541bf8366907313f496e4831907203fc418485b81ee21a23f3c1d10032008c0ea927502b5194e1c380b88ba742ec16788948b3316ec2d683870ca21932254c2c5059e23021edc1d103aa34c219cc38d071e2272180c07117f108161c7870900ef40946ed83ca806703e407d885a80570dcc95c40018b7616b40e88011003207540e7801f267a2284459802b0d6200cc03b830106460ce4068830b016a05f46208c43011200043298c5104da2322000c4030ba208543428625189e166410287f300023df219cc07711e10c0603b802b0d6222cc0e783971772238c16288b480ef00ac459933d0022073c00f80b900ed0b662da81d10b7e0754191832907461b7a03bcc4105d23112019c8a111660b62015c8b311424cf4559802b072e0e8c1d0839f25ae0d6c180807705b24ad420182150b7616d40e8803280ef16b400885bf003e01dc3608f19226202d203bc1d10022006400f80891b5a01da180c5ad0b7e1afa03bc0b5188638fc61a40338c4a109c3418ce11c7e32147bd8c7e80572acc45988a1042a4cf42d681d1002216fc0ea81cf003e0c941918c87016a31046218c450d7e120c01584a50942)) (q (ReplayFast.packedGroup 6 0xa146f88041004d22361cf8207054622541b2832f1d8122162aa81850965076e0ed88ae90f736f4411888c90e71bfc42dce0f0951213e38792708037152c383801a90930f141e3877c90830e7c838452589fa40945ff881f0a4a1ed461a483180ca1f3a416cbb924691f9e9778b8c824f00fc96181268e2b15b42da81be8dff14fc00d46f58baa18aa35fc263013d19fe0138125025602c498142ab86c20aaa000c0012309174e00085d28cfb00047bc467b80024042334c0012269199e0008f1c8ca7000488942a780020a9a328c0012281193600091868c2b000446a40138002004a304c001198d0b6e00082da8b87000437a45bf800218222ddc0011edd16d60008f5a828300040a045ad800218522ccc0010cf50f76000867e87b7000433e43b18002199a19cc0011e3d0c6600091e885f3000437f42d980023c5a156c0011d2d09ae0008ed48453000473842238002397210bc0011c6507460008e22839f0004334414f8002053a0d2c0011bcd06160008d5081a3000471240bd8002351a029c00107b900ce00085c2804f0004013402380a63ba2008c63b2381000600887031126074400081cf004608a400885bb0b5a00cc48382230c9a1a74328403386b6213c4834023804600443818893120d008e00883b1109d006629681be8023004413382228023004400c887b11360c64483401f8aa63c4200cc001042a16d42d68033042e0afc1568629017a234a008c0010d7e00cc15f89068003004400088ab04d60b640d8857b0e2a07440198269116e0064158914d11a5006616c81b10af61c544494011800222ac13581d1002200640e7894f0aa615b4068818503563cec2c982f9003e094c86c833f0045007e135801f0d3a19348b84185915609ac000838501a206142b6801100323cec32981a50046022490a41858aa606141ad81ab05f2062c79d42f983a200640e78251049e18947828f3a830b15b40e881cf037e39d40c28183049d0346455826b000215b42a985b50b5a07440e780d125ea0be40d5835b030a3cea068c8ab04d6000416c85530ada164c3908841070a216c79d80230ca5000613580d100020e1c48640d1915609ac19c88bf22620cfc0684339915609ac16c86bf0b6a16b42df86c10b320f6c4508897120e346419c86df1d7221244b0910b105a1e4c1e588f087b709ac45582d90d7e241c19c803306f21b2c15787e7075e0cbc1ed88da8fcf1e3c6e09033124916662dd85ad039e336c019826d04d24cda16cc2230b320d0c111837f0c9a07440e7923c84d722ac135822304d200cc111837f0e064a8a135c8730fce241c16c883104d600cc1578723017a236a135c1cf04d520c63f382d9039e1ca413547e7920e0b64418426b99ba00cc135826d15811c5638188850fce43a438a404b809643a2449c2c500652216442871311251c562dd85b50b5a16fc38a89070e22252a011c01100461b0c28a812a8e2b1c543878902921b0e8c6f947e7921a255235fc7e7120d0bee2a8850f0b1903462d68011003216fc00f86bf01a20bea559c5410e6a4092329c5530022007c0d586531015257e098927691ff14543c048bf870a22fa44dc89b106223fa486c7130e0e24324abc1e72241250e0b481651811082610492f0926f095c01d82508f174a240df422d8c921e2a017c22d005d24c60aa8e0f223924761b7878d0f1e36f43ab8da902c6068241bc39f106d242e1b5890a833f15240cf41eb8c4607aa0fcc70b03f123062a888c0809b01347ca48f58072434a3bac5030ee923ae1bf923091d30e9c99845ab872e16aa464c55111e910be217895e837315940dc48b586c63aaa423c70f1a150c461cf8310906f4a1c79942779c7209da37ac3850de9182633386088cf70e8c33d41eb869a07aa392c5d51fc91bfe1d186fe8ba715c489a86fc83ab11e428290b083a7478c2c04033919200cc0e9837f0c9a16ec2d6865111b607446f9839b25ae075434c829683ab33a414a8c8883a700cc99f8906806700cc4838837119100ce46485d303aa066c00881d3039e007c019835b245d00ce0ea81d103a6073c15186730a9e00cc31d8f99103e1ce487280a105060e0c4788e03059e211a019c1d303a20a8c0cd83ab0066004401181cf050e36c4050812511e243943af88211ba61ac43928eac83ab16d42d685bf03aa21cc1c3839f1d8d174e2e988c8914f0e9c1b345d3859607540e788b511d221cc1b791af0f1e23ac19782cf0ba643ac45348eb859e16d42d681d1039e4bd445348e9839e074c8e3828306b62aca45fc34d19e522d61c3864d0b7616b4328839f156522c62a98ff6912b34c485d488da21a2b2243dc8e9120d0a5e6738c85052e31f2434c5150b29085e0e888b5042e08b46a9484f90d2088a05ec1d103a602f241bc39910d11f2e046826489530dcc870430d8a121e0217cc18b1ce90b66019890681e70dbc2a681a0817b0e9c6244093a46e4522019c0110046024c16c80f30a06049c05e80330a0622842d685bf0d7e328a05ec5ad012603cc2df85030d7e0b640118011024e34a405e40f385b2024c07982f91e720bee2d68011004616fc0e7812723350be616c809310e616b400880230b7e1b040928dc3114200cc41b91aa81e70b6404988730b5a004401185bf204222c416c8849012621ec365856701e6484c16c80930ace) (ReplayFast.packedGroup 6 0x21644aa87550262212c1978f2b01e506e602881b91156412443541b98a8a258c1e083c7078a22642b287890eaa1ee440a848d091e1ac407781b90aa61c24812912911e506e60288077078221d494290b711e633ec13b88ca80a301444b1894f10ea167c4b090e90a9a25840dc84ed11320f1c1e189450ac621243e284c50d9644124bcc8491f59258630b871712b125761e083c300e6106a0dcc05112c6140c28584ed0372253e00f859f8c2e2562028c4ed00a21c244a7859f0a062264425856d071e0f1c1e189450ac20e840df8131098e1f143e48793079623cc89888750a9a21224a7cfed1131252e1f283e30016359a2cfc0770a360144097d0a9113101463848565071e13b430b807707820f1c2cf83c3078a04bc4ae89610aa6253c3c488490f1a1ee4413876320aa2b244a5848f01de212c285880b03563eac1b48cf7075e01440358cde9297252c4214961825e25842a6854510d52586097856509da0f1c1e287890eaa1e343dc83c1078e21d449c80f3216e0084942848d01de232c19788f30d620e0c80d495d825e13b40ae895d037306e443a495d825e15941c783c7078a25744a787890f1a0f2c479495d825e253c097856512720f141e387890f72154c27683c123fd04be27685110a0604bc4254955878e0f142a5906d265504be0978944929f151449c494b8a2224e2450c3c1078e0f142a284f1089e080c246412f8ac622840978f7e927f04140a0490d80ee245a470c509119f1c842ca48c387ea1f323e0c553070e38b433e81aa8c2f0dc42a58711119d0f860a783e1215906e649c884b07820f1c2a480f924c6493a03bc8c30a1e1f040dc89390c2e1c241c785150a1213b41e083c7078a151c4a2884b10ea158403b855311e644a407788d99f2e123a0dcc61706e206e449c85471132258c43a8553115a3c443818959119e249a3e0c5150a1e13b449c87c11095233e1e083c50c82405c82548c3837222640dc89330c2e24fc810892723b6230c3af8821121a43a44b148c38e060eac44f82c50572230c38b88e11c56233a461c72111b23884461493f927e185c0dc89330ac20f1c1e2854f0f121d548ed8926927f251430b81b90572237497588989267226479d8874925f14bc858490590921f1426348fb903a1ecc22b47c18a9e0f041e380f924c6442230bc8fb12121f0430b9040911f401c92647c1a1561b2c38d856b03721b0c2ca84ed0a12145448281311dbe223c444890323a21f02482c3c707862414481891f125e132c3e289258eae490a482c3c707861ee43e087c30ebe132c92189209207153c1e083c7091e03e442548fd8f76123a47dc90911f60dec47e8903120a1654381871d124a252c2b08959113e42a449049058a1214544b1854f03362514425856110b1240e47e856d0d8624e247ec1b9113123ee0dc889911ef193443a489f87820f1444f48ad8ada154c2c948ab87820f148ed854d1f9d21862b183c7078a13cc958886090b30f1c1e287890eaa442443a452b878e0f14295876b036906e60dc88ac85770fd477f921a83730aec0dc87a78aca258a0dcc1b905761e9c38188ab078e0f142a7837b0f121df43aa878d102a1d8c91f924d1c061b9407786b110b2234c0998161217623ec6e188fc91a72c440da838d121d216607788591622246447b485987820f0c0b1815f19f634142108c0885771c0c0dc83c7078a1c5c42c854f06f6234c1c682bb0f121df43aa878d0ec648fc85d816103690aee2b18959128a0aec95488dc91a71c6c48448618f8a228242cc56b115621d42a9858e837322ac0dc88590b2a1c744844859837215a4481893f11a622ac1e383c50b1e1b0c29d85530f121df44a78815104e2184482837506f62174437883310f2413480e8858920b2494825893290c3241446d886091a722ac2ca86eb0ad61c6c2c786c311f6154c492837b11a524fe45585950ab2158c2c7852f0a6224fc45585590b1e14bc2b1856510a2251c1fa814b09c5252e4a5892a927f1c6c49f88fc92970dec1e0894b12b9253e48f886706f624920dcc8ab037216524a5c0a91bd924961e383c50a8e241e3c48815124906e60dc890711561e042978569128a0fd4271814b109524fe90d86f31d7924361b88924920f22ac3c085530a7615a4361870306e20f1c1e285630f121d5440a91ef120e243438b892592b2412c493490d927e21e4244923e920f0f1445587810a760f1c2b1877d0ec6209c1c6928c837306e43d3c8ab0f02185e2a9887483731e9c4a288ab20420fd42b4854f11560f1c1e183c51b120c343e6852f1d02030475e84e30de604c44b185650c2e06e2481c8ab204123c62a7854b10cd236e3208f9891a7218438d8878915b22ac2ca489f8c82227a3d3c563078e0f0c1e2884b11b61f14263813111aa14ac3d3875f0f7a22ac45688d310e922b61e083c720d223cc45689390d6e1232456cfb91c52045448488cb03260d1c15f88ac91b7212446ac54b124d234e1e083c31a0a33ec91f842101de0642455c5151156212a45fc563116f22843e4876b10ed22ae284850f115625142b18939078e0f1495848ab8a1222ac2b1894491571f14276894511430f1c1e18133098d226e2b98ffc912f0df473448958aea47b213ad27b0e26225493d412192f204841c2928304ea0c1244ac7071765224e12e835d05ba))) (q (q (ReplayFast.packedGroup 6 0x178c1f581f70d8d0f0e1e083c31a1233fc20f8d2488af122464d41e18906000c2ce859b078640cc37290250d62122464b8c991f52324c0f0876f0fe6183c64f841f883e390a116c55f113104be265812f128a13dc277822d08ae247c4a78e2911f20b1445d44578a82251411686eb0ca238a47dc907b0142115c4654651928a13bc49c422d89ee212a097c12f0e0e15742a083c7078a08b46d68eb906d21ac43728789102908b609784cb127242a41164145a14a0514089904f027e064404b867b122d08b60ae87070aba15042768651022604fc82780a10f3e0d2c0c981990262052401b8027016208b41ca852a845b0f04499822d10f91e7e6ec852d0a5e2264383855d0dd615041e383c5072a1df441387630dda1b2c272813111a51946383855d0a820f1c1e28789102a4094479412f8996212c280812f057713f449c41bd8dda1bbc365865d057504be48b812f0e0e3b0a0a7c57308f2043408f81bd013a053c01383fb113506f62b984790aaa06f470d8ec9029d132e265865100ed137e2aa847909bd19462a083c7078a1c1c2ae8f728997194426544df8a0a12ba265c94512c601dc26f855f0a82132c1e383c51ee61c3c4ac92571211137e03b879f0a820f041e183c51212226476f89270f42137c2c287190fb225643d790128f433b7c38190ed09b2343a3cfc2cf23f2256237ec6fd0e0219bc39444cb8abe132a26fd0ed09b2137c6c446518ca201da333c3c1078a23ec974465191aa0f1c1e2855b1dc9115e1e083c50c92115c3d9881d20662204389890e8c1b0e6c19c41bb874a09ac0dd459f870200022a2c3a123f5132e1e383c50a821c4c7b944c58742165a248c7031ec9113e0c28f00883719c4965441987020e6c3284203873600647a7407792a20146455805109061e9403b84c50832080c4a3886d089e1512101c491083213144558051083621e42a98fc11e9e0284077892b07820f1c1e28202883722ac02884830f4a01dc2cf841b089f403c28d441b9156124485586cb0832014403b83c1078e0f0c1e288630a8e495c433886f0c82113c45087ad0f621adc3e187a30f7a2174265841b091e41940af88328b3f199c2ca449188321314333805100ee13b42a284f11236124443145458832131433387a5128e1244436441980a21e9403b85451226167c2a284c50f4a251c30680510a920f041e388fd0831183645580510f4a03e407f884520ca23b220cc5450f4a22ac262894700ee244c02885490cce0f041e383c3078a1e8420c925712422504320860d089e22943d892950f7a23b407f848e8a8b13142a285630f3e1e9c3dc883b0266214241dc8ab0a8a1e7c2b187b9072e04c402885490cce0d147de835d11220c9a3dcc0510a9221623d3c56300a21524455889121551e7e028807709e2245a2a2c8990cce014424187a500ee3fb428d8594898b22ac02883c1078e21ac3d38549098a1ee43cf883b09e21514247848d026203bc07f86b10ffe2464441483b9156014403b88870ffe04c42a284f31fda20f23cfc86b0ac201443d3854910921d8c26287550cce22ac03b839521ee1e7c41e9285207a23923cfc7a7072a21ac2b080510a9221243b190f7098a1ee43cf819b11560f041e383c309e2106c2a28843091e01b409886cb01de03fc41d818f069623ca3d3c86b0cce22ac02887a710ce193444f888910c220fa3d3c7a710d6199c45583c1078a13143d6844f08a218ec32480a11f82215c1bf87bf9f024aaa3d3c54700a1199e3d289450f7e21d43d3856111561c7438180510a9213144248815104e256433388e31bc6237478988ca8f4f1e9c45547bf91561c6c0cd85531e9e03bc4b1886b11561efc028854700ee0f041e383c5122e13c446c489f91560e047de483b9156014441980ff0b7a20ea448c6cb108521ae3d28944898b0f1c1e285610f1101460288909098a24e44b1871b0aa23c3a421c3c7078625e23d3c71b12c513163d28945115621ac42187a70f7e24e403b8fb9122e131444c88b7109521ae3d3887490871e9c47b88aa8f7f1e942b0856510da193444847a7908622ac3df86eb12721e9c2a885111e120f1c1e287030e3a153c1bd890690873fb43dfc8ab0ccf1e9403b8917128a212c3338561117e22643ff81310a9e21622a2c56110b1080e2a284510406123a3d2c927121a22ac44f850b0a0613b41e083c50f4a210c4ae87a10f5e1efc4358fc10142152c22847bf87820f14054854d08a11e96455889f0a1613b41e083c70a8a1e943df848f01de3f5448188748f4b2434455889f0a1613b41e083c50f4a1ecc4ae8451014202a47e08832913f22ac82483c100ee249c810891512c21c744788c17113e21d260bc95510dd25866908d011fa2390c1f28d27007a105c6074915a042249c03b8863113e418c48a495587820f14934494f923e3ee441f47a78f4e2262499c889223220fa482c71b0b2922ae028890890b30f1c1e1890480a3014449340f3897e442a028c61712b203cc02890148c0f1c5c2b5866f1d6a43e42c68e810c0e41e2079c0f30aa201443c04667928a131627c884a83730e1c71680b1035602cc33340f381e606c402888ab126503ce4b181b912721314079459f89e22512262c55300ee245c27f84f110963fdc4a240f380a21654381889910ea15141c78051078e0f142b287890a56) (ReplayFast.packedGroup 6 0x1eae69984a48f53386436341b98aa606e2004c70917cd000e00180088e57000c3954005800600123d3c0030f511e9600187b68f47000c77a479f80061eaa396c0030e591cc600187308d8f1b1c0294797858a2cb2252c2cf17c50fee1c383fa80a727742528053174919d621186a480a72f2c029829d148619d492187551b7a386469983990e3a19cc35286a30baa2a5c3a086590c6e03045648be68e830dfc475825d13ea009233acbcb0e3a490c3aa8dbd0e82495c3cf8a970f2e19d23cfc2b116c91e5e1bf92a316ca456415b8ae48e8302a438e839b0ffe04c495580bb0e3a0dec75b90630aa213b45eb80f9232a30dc1979045025119d657a9159165d014e3a08a43053a1e7c5e580a92156116430087030cea4b5432b80bb18a22314370805318a51d065218bcb24e22f8a070c74101c114a605484ff0a511d3607c8796894b0a743a68ba51fde12923cfcbe30e0a2f9a252c29d0f4612947ea8fc10ad21b0c5f1839917962f5c3208d130f3e195c13c86b71e6e0bd45c544a5853a15a41cc8fd51f8200fc1c085530f02146c4048499094a128c73e8447110a0b648b8825d25311e8e82387a10f462f9a3b3cac90ece03823d1cbe324222d923d0ca95057a29b223ec68108f91e7e6898eed1a2d11f67b6847d05b11e1e7d58e4d10151d3614e864d17491d162a78e02853b0a745f04715870e000223bc4fb13a90a7614e871508ee0b143a286c68e8f09741d2857911d219c418d8e008e8b38ac59644778e2a0b1438a8477053a1d1c3a24749859e2caa3a3c0d5074a1c4c2a090ff059e2cac5f2825d1c5e29323a2c2cf05722d8a38ac47717491c063878713174511de23b8be08da3196c68f447788ee386414e4477853a11dc2bc870108321b42380d25714862f8c4278bca88ef0a744ee847717ce15045f181dd16c911de23b838107360004368ca5d0c97146468744778d562f9c3688b6504d215042ae85830fb237043ab87d710461a141c9846d0dda1984521924321ca442491f8dd31f32028c07885cb0d52192c3fa874508ee1e22368c5410aba160c3ec87571486427c9218b1c8d571c1c5f3465186ea46b2188c7070e1e2f9214cc29901c10a765f0829d0ca20c4454b86ab21fe27743388713071a157c1d386d122ba03040db8dbd0f1a0f2c8e58b8a8da30e9c2a08713071a157c2c182c50fc61e4c8e583cb16050c4614e8651152e0c443558f8f0da21c0412e854126520b2c0608fc315c91c0612e85410b061bf63eb839f239d1b4636886d7858a2cba368c5412652293416282cb01821974152820715551aae14e8ba48ccf000c1bc83950a82160c23687d70fb2208c6e0910b210e1b9c35485ef0b9618fc3a64651952e194433386ab0d8f0ae45b246ab8a822d1c0638391131e42fa333c713174919464df82b91351185e488849381b64ca2188c7070e262e9a14ecbe106222a5c24992570c2e0a7479b460f8182467214ec60f053a2f8a30bc55f17c6364c596460f8abe183c1bf8fff0e0615042c187d91bfa290a307c55f22a2132a249c31109262a5a2f1c3811115132e5968d93148212745e444938732178c90f8703092609745f393250995124e2498be68bc7178c5f38fff0e06450c52145e397ce1c1c521859b965a12745e5452b9bfa1f62188c311152e157c2958b6316aa46b41ba8db3167514ae2af854121ce36f43eb859d0b050c462cd852b152d0a762af8d9307022cb412e83110182205c3208bca8367081c14e80c1036516867b58b648b3b1c3c5f1459ba4ae2f9a295c4cb0fae36f48ac8b648997006c5e54493952e41bc244cb2d05822b8a22bcb6505622cb2228c5bd1ed216aa1fdc5531f7e06ac01f83fa883f0e147df8553225204741fdc3a10e2a025c40743e183a2224a00cd22b1bb2413c089852f016216b400c836101da05021e8c397068647221e3c3d1096107161c181e305ae07121e2d31d103d00462a085b9002239221e1c71b1c2d0f0619791b885770b5c19f8ec0845b1c7490f40038006249a0fbc7d70b0501de1d186dd0201000e00180770a8625520f0c4ed21350616358931e829f0e8c36b870080a31b74474400380a2000c4a841458132009a097c7290e6504062ba86fc813b15848eb409380fe449403c8026805f024c79f400390ea132c097800302020514425855509da140427b8963122e24244a2802f08f215c444c8edf0fbe053c04e83e0828b04042aa84ed1c163d3c425850109ee258c48b894508f215c429c8099030a0fec0ac8ffc82030aec425402f8e2615041e383c50abe0e343c4852b0f1a05a499540078abe150438985828007000c49389391c523ee483d80a11212150438986670c92232a001c4cb025e249c2a083c7078a120c0018651000e00bc4b1890911e639841ba86b71132157c3c391ad103e256481a92ff119500be2418113192e3ea44388908800f132c241865109f6249c2a084ed078e0f1432d904f028a0284003822d0f11001e2a083c1078a1eb422840038a821c4c00180ef022623cc1e083c70d6e409472f84928007132c09789270c2e1c4c1b884ef09f6120c0ae85410782001c00183c70b3a0f140f0881b103a1ef43d98457092607dc08082e10cb633fc1e18fa919b600bc22841f78b420f042ce859b0e8e1d2440387f30da2183c68c83c30d5607dc8f28cfc83ef)) (q (ReplayFast.packedGroup 6 0x22446d984ca91f315bc1bf911902921a6490e48ed8ade44640a442279f52391a031c6d91196089c4768703242a301c85488eb1d16087c0318ce091ef040c14f80631d3d1a2e3458d14844f232c36c837f05fe023c72980370116005402d805f1e4e47dc11392b291e7264c4ff8855158923c664580dd183123b69069119011d23ae2a08abd0b46295a474ce7d05b5232e36c837f1196307a472c1e3119a37aa256c03d007212b2471c3f51e4d2376708830a90eb095c43a824e91b3095c12785db1e91235659f889b14f5234e7328282917f338445f8d1491a315bc23384472565232e1a186d8917f100c1fa8f7b1a0508966888ceb044a338245dcced17ea300c0b78c08916f16947b348aba146347c2458cfa914f229c6ca868b1b35229e34486911b2d22967e5828691434c8c90b489f80e2271a44dc55f1c4e439a273ce8b00c2139a44ccabb0b46295223fc47908fd225631092da9123143485846d98db21c0c2bd879104e9223620b84111839222e389870f175d21e643c8d26886310c401e8438911309ac4e848878af643fa442ca1921ce27c2441c2b91431220651984fb147921f636e83288c2f150c30b4879880e343243ac5db0c4d21c62bd886f8e46346a436c26b13e121ae5cd80a9145d1b6636c8d1a829314340a446d98db215ec8fc872290cf0ae48128b3e89271f643f187930925218e01e8ed69087210c5d7445b88b6134a430c8612472101c6bc486199ee4c3c67e48518ade214242ec34d224d216612e88a6808b0a24143804519c9215e1c381aa90a33abc275414987ea0522425c6d71525212616782b914e12116167884385722db241fc15902a2009a36cc57b1fbd1b563378eb50db21b540e885bf0c421a7a292cb8313a214945e247fd853e1ff241ecb790d6e2e7a3aec2db0eb9203e4079072907714bc7c944dfa15a3a6426f480fa01a3ae23fec2d706591eb61c790bc84ef447c13b452581f6149204fc531013d1e8612e87a08f4b118427547a1870e47f2003c81f0f6a001a3cbd29710290b6e05882da8f17279427e8bdc88ff0e1c297847f0eba06ac059812a8e932e5c8128b728e7726241e58a7a8dfb14f429f8a8a89cf0ffc27346d78d6e29ea028c57100a11af63878a9e8d531c1c55141499d3e05248b9460d8d6e27622d1c55f0e76439a2d0c017001604aa265c0390b4512963858be6891329745f042db8166009a152c071066a05e200dce3124f10026004801b05b60a942528819069e1222252c2db165a0b245f14457873e40e216dc0091fe24d2c16d8ba5059616b457143058a9e1c2493f910a85b712945d241418e2e19bc75b86a51e623a04312883080372f84004801b0282115c16d83051c32495c35584cb148645dc735853517cd132e5058a610a6a2cba182c38120be122216dc01b0012050422b839905b60d3c8e484ca85b70b6c55582c915c10b6e16682c1165505065f0801b001216843818141068a23aa0a0c2db00360dfc2d0859d028200241828707069e0ee45b38a451532439c3b1875724862f322d0c1410036168470c837f0f4916860a0801b0012168492b8305152e2f9c29a8a428b430c1430685a116c5183615e8be28a6b157c2a08d8721ca036c35e4305901e0b6e5b282b715c505065f0801b02821c0c38392d517cd0506004801b0d5218347dc8141209a1fcc0ddc65b1a2d050600486d71f721ff43d0855f0b061f5c3ec8dbd1b823d5c0a08b6316b6190416690250dc62adc59d86b1069e14d200dc1bb00360c145d282c51416298416d8b2889270dc417590ba860b06ec00d8305174a0b3c165849317be2b7c2d6c6732595124e2a08713152e361c24990e514850c165d282b9142a2d8453682db8a9e1c4c30b401b80360a963cb8ba480372f845d28387269616b40dd80090e020974165801b1f1e1eb438985410ce61c8c54b82db0b061c4c2a083870fae1f646de8dc1036e336497480c10fe618ec1528ae722423ec434f42db870e09740899123069a078c9248deb05b60c1200dc71314a62b9456986fd00351c0612e83a70ce2380418d88948b5b06ec41d883d0e922e9416782cb17be2a54570870121fe4b345f2453582262342010c2eb004109ae9218e0f003506ee70c934a82770e9412e83870fea04ec0dd826b0b5a14d40e0413b827604143c5483d858a0b245d147498e922c3a41dc83b168e0b3c5b1483b85720af45d1483381a21fd400b88178ce620da0d1c3730345203e1bf8df8900f144490947fd8a8e152c5e047fb8c42024c85a47f5870e4bf20a0ca8d21ce2d52076c0b10a5e05042d680ec8fe72e2c35b8bd68f731c6483544cb8b3a3864265855f152a298489689ec8997167426547a58a82290c6fe87d90b06157c54b473d8e7a1e92398c7310f491ede1d391ca8f6315042c18e0d20651eae3ab8db88f530e6c8e445a18b422a5a3a0d16d24291b5e22b85411f724bfc3558a9716ca439c06383911b7a42fc3eb82370dfe2f2a363d25524851aa608880b3233d0a76339874080a71aa433240098d8e014c004870922a22f9a004c05300120a7436387ab0dae38641b882cf058a0b2c3d48a61155619cc44647af8c8a199633287fb0f4d1ea61628b2a8f3f172c35c87fd0f3d00263638053053a1eac00480530f520a7436387ab05962a5c5f392cd15c51eb61c7838d1531) (ReplayFast.packedGroup 6 0x1e4402887288e171c2c14d80630fdb0b14590470b837e0a6c5cd43cd86de150c2af838d122e16040e983cd1a5d14067018b72837f140470c829b1522018c0df829b0abe2f4c6c98b208db31c2c5e941bf8a0206fc36c87ec837f1c1c0df47ed85362f522c2c7ed0b0915ce51c8e03170513f64e38a08837f140436c829b17aa21942b9850107320a6c55b8541083206fc8e48131065e27442ae85830fb61d4c14d850109fa05e40388ad723221492577c99b213e25c255bc55d00c60a6c590909f1471219628086d905362f54432855d15ca1f5c14d8501156e2a42432c29b00c614042ae8685051e2c8484f8a9110ca199a572c5410b052b8e16881d705dd0a6e2808e1905352b862bd929c92eb267c85b897495bf268485b897694db1c7c70a429b85361c0c2808e1714d92b4e1a4923094db15ec5368275053527b638389ec94db0a6c0318a6c959f0b0447b4a6d92c21c0c04882c1068623da4b0c707166d247e339927c85370a6c9548500853714fc48f829b0fb23704031914e90df15742918a648aaf0e7c734429b8af621bc14d80630aae1f646e08a6c8aaf0e0428083990fae36f441180630af62c4488591cf02621b2c13189610aae3b4c41d9170956f208c6de8ac9018231fc1c0906f041e48a417f49618732473c131838100c615548b8429b8a7e0a6c48fd1170abe2ada14dc0630fb21d5c14d891f1fae258214dc7d71b7a018c05d855f05362b3c1c681b70af61c8c06d8c54959f0a6c3ec875700c64d0214dc7d91b82018c53680630a020e643eb91cf104636f463f829b1ebd2aee2bd8274956f430c2c14aab840e3cf47e14a99a0662c2248bc36f1532245c85d875502d2414a54ccdab06de245c0b790ba952b1f643ab8fdc927b0e3449e4a8d915e0cd47534a8b94ae07645324a6da0662cda529c3750b72192459248f58ce623d2526ce03216e2c220fbc53f03ed26fe24e837b235a2cd236cc5710f71140636c8a4d0a0226fc92b88be949b14044df88f8942b495c17249bf8db214044df80630562495c50549bf937e018c1588b3685cb1c3c5e940af86f2192485b80af0eaa1d6c8e987850ef60b92505c70f166927b63878bec93ab02ac0548a0e937f1c1c280c501137e2d5a1e2c3c5108d27268968a38937f140415889be938f380c58049bf80c62c824d4c5431471257e92b8aa292ab495c52545018a021156055853f08a91406280806315f5140628082b100c624fe15e8b348a03140436c89550a02018c29f855d0b061f646e0878ba0662bea280c0630db215bc92b895f135226fc280878b083224fa280c55d07261bfc3eb8823037a0ac44d08501163126fe4af8d0e9353018c29f85a312f30ac4532495fa152257a4b1c7572486283a4b0c26b141d257e27685850fb23704031853f0b46453a4a7c94f20962a7a4aecb3d02aa285a4acc3f50aad255692b8b70929f0dec4a74951852a320a4a7c37513d524ce819899e90ab24cc50c885511b62cf249fd3271241247e53390b713e5155e4118dbd0ade4254588910b0a6e257a09cc55702710f360b083cc8a6b1c1c29a491d822224fa48bc54312390bc619982f087b31c441ec48e9922e247a44bc38711d10a7638e829c8e1b13bc89d41db8756076a090c36502411bde1cb8896879313cc1e444c98e1a1322300c6010ded251e4458ace91ff154c47f494580c600224a0c059244d20be12e8fc28e970e7c417403180621d2a2dcc7070b71184e0ae8612904f15041b881d28e63150c1b781d283c3157c41387630fb2442c82a8b1115921604365865d026203040f043d98c824ba21e0c3c114ad0f5e1ec83d70e6104e609c89c88e770abc53243c186e21f643f18dc10f264ba4372873b07820eba49cc32f125911563d890330c92149c22a493392d6236c4d547ab865e1eaa495c0f916e904761c2811d034d249e7928430924302ec625491f923e2d2c1648aee923f0af41588b129237308c5a7409f83820d8c04f8e1a922f0b3c15c82c515f1037e06f8c02922b0bfc90b8e529227094412b803b0111084612e821092230cf494847ab9b821eaa487c03b00722334904490d807a0faa484c12919451eae80187aa920f0dfc81145f58bea00a2481c70713c923f60638c8091f72f549218a4a91f31c1c5b848f78e0e2bb247ac6a50d4611a42ea83f507fa18aa341c6330bf21a5c34148ed8e1e278a44dcb5111362a22471c707177d174e1ce85d289fb13f45e2427984f2099e1cb8e3c80c71b64031826691970dfc95148bf8e1e2db2448c2e9195508461078210854f173c10782a6900314fc863406380c61b64400857b0e3e0f8633983e1019a3a121f0c39904ba0dfc3398e85004a034c108c36705be08441f04801a552018a3e5c2cd056e2db2265c1651999087e2ea8ddc80c7018c46586d90996224410f87cb00b223e491392fb050e1a6434e8cd1117d1f2e36c821f1196132c448806307ea1c0c2bd87cb242a42a490592f91d1601840ea920311d6088434d8e8111da04ac7a7421f9196132c03186d90af6087c400805906fe44640408e651d1648741419005228a37da400c4cb043e016446580872152482a10fc8cb09962244031840307ea2004603821f19c120066818ce11002234615e8aea912315bc85488f68997018c1fa88cb0db2238c7578e5305fe23447a788f503aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13dc29f8a0b149242dc3ab8ee283fb033c00887032559033e06781010e1600442ce86bd026613dc381853f129a0e4470b88be83870dfc1dc419f8e06487a080c0cf25420042067c011015b1c2c381857b04ea1aac27b80cf0ab63d9405640f18e0e292a056c57b04ea0e6c38183bb0159033e3558f8f019e15ec13a870325a1033e2bd82750e06350c27b80ad8e0e292c8628b92814b0e841c3825d019d01162ad91888023067c1d580110af6011405287291c2e23a2052c045033e0eac00880a5075215ec080853f0e16002427b855b0b021f8c3c987d91b82012c54c83cb07161e2c8a68321038501160cf8011014a14fc0228e21108a3884385800909ee156c2c087d91b82012c15c886702f62d72052c045033e004429f8ab70ab613dc2c087d70fb236f46e08f7f229e14fc27b855b0b021f5c6de8f7f075615ec05287291c2e2122052c38709ee156c2c087d71b7a3dfc101870114e5015e19f9234808b01140cf80110a7e1c2c05280ad1486156c27b85810fb237040788e1900ad03c61578a0e815b02941d4859b0ab644743ec87570a7e26fc8e58a4c814b14fc0528a430ab613dc2c087d70fb236f46e08f7f089102961e680a5152a4472052c3cd093a298202bd033140501163858011033e011429f8ab70ab613dc2c087d70fb21f8c6de87931efe015c1c1853f1b824ba431d8cd90d620dc48d683ab0af61ca470b80a514e20d640f682d703dd02961b8838b056a0ebc49c8aea80af14fc2ad84f70b021f643f187930fae36f47bf875706e246b41488e2112ba0e2c1e58b8e808b00241f7853f0ab613dc2c087d71b7a3dfc3ec8757008a38840fe40458a7e156c27b85810fc61e4c0228a1907160f2c51240458a7e156c27b85810fb23704974863d0f761d5c3eb80451b561aec70180ad014a03c4225877d08ea2cfc2ad84f70b021f646e092e919b2172c3da837107160a6402b42038ab613dc2c087d71b7a3dfc1c582b50781067e144870b033e00244c78202833f00440cf85790e1615ec55b84f7091e067c70c8289156e156c29f84f70afe1f646e087570f16490c47944cd85922c52144c289033e0044385857b1fbe1334025894509ee15ec0bd883d0a321b42266c53f128a13dc2ad857f0fb21d5c9218a2e8513251427b8011033e15e4385857b0512123e20c864a851300440cf848f099a495c29f894509ee156c2bf87d91b820a2435886e30c822922266d2570a7e251427b855b0afe1f646e08a49257a2892247c53f128a13dc2ad857f08df24943ec42a586fe07b419e8f7085130dfc0f6833d1ea5067e0cf8289156e13dc101c55b0405067e1448011156e14fc27b855b0afe1f5c6de8a8521720304847819e8513123c385800905120044152855b0f622992152c5750a7e13dc2ad857f0fb237043ab87d70f8636f48d39253026642e41a980c121c20a9434088130d9613341f6846f244a111c291838122e1148e3d891ad14190a968d68a6c8513148c4a284f70e1615ec144852306fe0044152802584ba1a04409831b00490a9697f853f128a13dc2ad857f0fb237041528a9f257a2352152c53f128a13dc2ad857f0fb61d4c3eb8dbd234e494c099835307a246b444c82a51679148e00889450a46244429f84f70ab615fc3ec87570fae36f492188848a474bfc29f894509ee156c2bf87d91b821f5c6de894f234e42e4307885483670e740d99230891f495c0084449a066279a0f7cdc10eae47ca0f6c1e3070644cc12f83a305ae470c0f781ed045216d48a487fd1e7d0fbe1d191ca86b346b450b42d58b6a3b7a0cfca8510ca2d32022c473033e03e4022429193de380c53c41fd93e2380c53d416b84c6155a0b0c2c5166d015e2ad84f70b021f646e08cd90fc61e4c3da87d707160ebc0b581610d72200c39682d50e560d641f781fd0522015a184c36506be0c22120c2411c750a660e581cd06b1080e2918b14819f033c71e864f03a2073c90241af8f8e04aa067c25d07420e1c6f880b104220d9c15080cf112505ee1d08714802321c4008870b035e002429f8db30ab613dc2c087db0ea605ec1e88aec82f701c45c9833502f605e40998aa2835f1c2c0d7932704062914508855b0f61080e87287570fb244745f341af928a14fc27b855b0afe1f643ab88fa808b1124247401190da1c2c0048011040601120bdc1af02f5080e1cd84f7070215ec1018289a262192a101c53f0aba13dc2c087d91b822a6400083c914a5019e2de85ab10fe019c7499280808b14fc3858009122e13dc437801180221c2c1cd8009070201120d7c17901de04c4101404589ee15ec000864a80231c2c00480110a7e245c2bd871f008a3ffc539404583ba2a7a008c70b001214fc2ae84f70b02245c008891104ba0e643ec8dc1070214fc53d83750dce18ec70380b1054e0d9c0698892802314fc0048db309ee245c53988a30d9615742c087d710460e4c37787dd0e861f646e08381138e29ec1ba86e7056e18ec4758343008a028414c80731136189400840458aaa06bc144810d008a083479a486d956e21b42ae84f70a7e16043ec852312c523ce1588a0e90db21b41cd837f076a2adc1a18db31c3209ac27b8a19056e23ca55bc70b001121b638580090a7e245c4364a6da0662be2504c57b072e29b24e3ca93079229ea48bc39524a521961c8925280a3) (ReplayFast.packedGroup 6 0x12e2b98fa70095013e381903c8097012c00c81a114e6013c5a643778c2e2862027c573009e0b1457d894509ea2d44165885d1579013e1c6855f0a82160441387d90eae370466c80a50d62167c50c804f06ee2bea2cfc32f070a044c80d41a1803229cc2af8b4d16da0dc48d68b56809f0e0c1c6855f0a82160439887ab0fb1000e02780030341149634485b880971c4c5a640198032012c2928b3f24b62d32292c04b0ae500464db80111701012e92f804b020226e21d4ca051b26288a152c7071725012e292911b0a4a167c1d481010caa1f7c0658edf00c6012c1be894505ae0cf415280bd11da048c31c46558fbe032c76f922b0b6918e62ad8a5d0a8216043ec8ff912ed0ea6292859f07520eec38186550202012c31c4655867a1ea231cc9e3134244b44bb4629878a2922307c2b1127d16fe4ba89ce8b3f006408089c28b372a9c6c98aca8a4b149400c925b1766166c2bd83930b7e09d42cf45bf8d96197a2cfc5431a71166e92d859a8b3b13bc51e459b945e044c894852d1b9d149629280190b3616740788703067a44522cec0191576166e2cd80451385166e02282bd0562278c4d0808d255914962928587815a240a292c0ad111202b4385854313a6277c2ad846f88de160a00cc2b9167e0064025884480330ae45b8852514324c4c00c8573820226b2292c26b16ad148e59284fb163114065ee8a4b22062cda27ec4ef178d132638183a3236e251a11dc13d255d08ce1ba86b70a8e08cc23984f1205d08ce35b9180846312bc612422f847608cc1178231186508ce60d82331ac508ee69b8d410476304a257c88d0511124664e8c9102ce2fd2247cc272666102c610444988922f8223ac15d08e91226005812488eb4684244436386c60d941a38322876316fc1d8913e82130b740849008877b0e541de444b825232721decdbd10462b2458880c10262423437883bc85e70cf416b82f30c5219542fd85aa889313e45dd43cd875607345c643c189e646521dec39f1555097e83e825f020d0986130863887730d342c341cda21e2ba2083c107022e009a0e5c1cb039a1e121c5c3f51d020c3216ac37506f625b214cc71d2559047614c89e105aa04721acc343103102be12d80ae85ab1c746a183971c2a1f8432d812912ee26e43068ca301fe276215ac6a30d4a3e74740429993c2047415a82d50532270a190c551095d0a66715898905320c84165899286431c2496642d585aa270a183c6b707790b5615c89ac856b4ce44e142a79c72390c35342999a662792148c68d0d2a348a144cd6b1b16104c613424192de26f407f89b083b7076c4e1411d93c2274408e89e30482195c65e424193a2278c12087030e0a3ffc5a082888483090415e89ac85130af44d74241848249c414481b913110a2670c8966848309741cc82890dd6473c40a92bd04823f548e482f513710a267ff871b13c909064f2914312ed000e071800283fb0e1c42c411d823a270a0fcc2db1c59047616789e28203040402280110e262e6a080c011015a285402240a58a824ba2022c11d008a040405680110af62e6c05290ff03f102965cd81f9173602943f641f985722d5a08ec0ad008a15e408087df070210640fc82d7067a1bdc04d82d5231604720fcc0110a4907b65db8ba902b501162a0870b002204040f68bcb03f201143eb8dbd051207f41678a7e83fb01143eb8dbd015a00442bd90ff048107e65e58541008a1f646e087d71b7a2a4443290b901822f4c5ab8847054e2c820f6c0110e1607b45e5854103f907be0f78a1f01f628d20f7c0f701f22dfa0f6d257015904060088a390a821c2c00880ad179601140fc810103de1f640f687d91b822c846f18bd283df04040fc804b015907b616b81ed070607ba0fcc5410e1600440fc8bcb03fb01143eb8dbd03f90a265478f7f173109067bf8865168507f65cd8f7f152107e62a080110e162f2c02287d90202252451c41018a821c2c0088289179502b61ac8541020202b4385800904820a4400886d9008a1f5c41184f70fb237045e981f9108e07f45868b431bc200441904291848202b450442418e16004405680090db201143eb88230fb213dc1208dc10eae1b645e981f9108e07f41488b431bc22c32120c011015a1c2c08080090db201143ec8dc10eae1f5c411857b0e3e4ab45e981f9108e2bc482184fc8203150400880ad0db204020fec38f25d21a247244101802207f408040ad8a8202b40088bd5056a0a64008870b071e15741d5857b0e462f2c27b8917008a372c72487d90fc61b2c32e8dc10f262a443d6837119b24ba41d08b8303a61ac431d838505ae0cbc34f83071f6609047cf42b580220ad45ea435980222f5219bc8290e6e379215ac299056a00446d98b9a864305ec3a442b580221c2c5e5891715220e845cd859f0a490a6600889a905320eac008885f0e16004414c8a3917962f541b880450fb21d5c701924f1b8213dc1c784c91b96392419b86cd0d9e0c84264832f15ae0ad437282d7237a2c82190c8e70b721b94318879e856b44042dc87d90eae0dda14cc01113520a62101c2030ea90a66056801102020a245cd8a39008a25243ec42918a0228a2144c0450fb21d5c2b941fd922e2a42080c70b179600460fe810111160042101c7c31bc907f6067801109220044387810100221c2c0fe80090ab6)) (q (ReplayFast.packedGroup 6 0xb840628019009e156c0f58a650f622a420f5c1eb05c2031402784b70096150411382b90b4d089e17080c51172012a0f5cfa700a5041e062801914c903160838053018a386401689f103d6041c70c847683d7041c2604003902a207c6de87390005074e51781b3893a2e6a001c1b51b7a06dc0e58002820f014c221810703660eac18882c503a506ce0f585c100a606cc1be8629088507ae0d9805303a607ac18841d3941e2cdc1358b208367157c57284430abe1f5c6de81b3071a36a40db813101821bda0d9c7d91b821f5c6de805308860d342af8227057606cc2cd84a483670c441be81b2819f13d451940c59c32031411a80ce820f0d341c282d7224a05ac92591df004d033e21b80c58a8203141628106818b110c8c880c503a600242af85a70b021f5c3e187b700a60d3415d80cf1741074e029834b0885041e221810705e6178a083c44323222c52062c053020e074c06282bb088503162768053018a044c34683b90885074e02980c5078a166c29282c7238a0e341b6855f0b02074c42687d68a4b157c2a085810fb237044238bae894b211c5d842c7858e2fb21e2c59b162a150459b838d1c922cd41b8852486970e7c31c42f387560c42105c379149246b451c41eb86fa0d2c1794107a09a0c42062c107078900160628004820f1564029857b020e082c2df8523094a002435c81eb011a197c38f420b820e15ec31f88810cd2082c33c8723123d19e604686b8841719a402981070c7e2204042834d09da15ec38f820b032d19a61d391cb00a618fc2ce80091102041c0f5865f902619a432b86788c7f15642af909e8c530d3404692308ab33864532850193e211de24e8a90878b15042218477078a157c2c087d90eae156431482bb0a0118e6103849a8c53157c85086b90e3218a22acc541078a157c2c087d71b7a11dc221837d00a60d342ac85e385762cda2acc55f03650f1670c89f11c3229941e284778ab2157c25282c508ed156670c85590aba178c31c831113e518e618886d88bc70c4453345598ab22992067c2d70e96033c88344a5941e185c58a4443a12e1294221859b0b83157c3d88b9a894b425c113c59b1629041e1138053094a166c08345bf89de2c92083c107212e089c02985a7264204fc33d80bb21e9166e82680528ab342844f844c19c322992083c053044e041c252c113070a0b5c1a08900820f110c2af9097044e11dc029834b06fa014c16b8107120111de58a90a1145d110e84b8436878b42841e286d90ab21ee221bce1900a64134542422780a60d041134235858a2992113c57b046a268c02982271ba2065c690820b873e052c1dd820a820f0b5c925816b020d08d602982271ba20c441be8234862315ec3db90fe85e71c64918423580a60b5c925816b020e4554409422780a60e7c11384ed1c3237dc2bd8729181e33d428b82350abe15042cd80dd2131089e94887b70af61c8c60784ed1c3215042bd872319ea145c11a855f0b021f5c7e28aec841700242d384ef02430b1459240679a3232fc2618d0280a7014c1708de104b5014e170825b00ce1edc2c3806705c2096c3db870b00a60404090909d13a21274898897682431c2c31c8f8f00a615042c087d90eae44c4080870080a7019c170825b0f6e019c08082e104b60a3c31c86850e16297402940958b021f5c6de87d9072a39241058ac916221cbc31885ef0d9a13043d38f73012a110a029c54113123e3c2c089e50fb20e546e08e49041617bc4d083790b721b94397863f0b96014a067c1310b81019e31c810111da150432f855b094a1f646e08067019e0c4416383d91335019e2df82e104b615ec2f1810111da18e432f84a50fb237043eb8dbd0e620cf42df838505ae1f0c2ad870b05c2096c2bd8c110366098c09082f300ce14648aa86cb044e16ec81681311f7601a4877843708ee27122dfc10111da18e432f84a50fb237043ab85bf15be1c52398c983206625ea32fc1010e16197c4e6899d0abe1ec2252c55b09491cb63878a4880cf0b5c1be80668e571dfc3ec47159336378c4b84707882a33ea2dbc2c5155d11de2db84f508ed07a60f492008e032b7c4e846f7867e4662378c10113c646b44e846bb83d22eb446644318862499a35cc37d15a518e61708e1904b516ce2dd81a684b736cc12d44a5a22e2742188c933139d0a6e337846884b7167c08081a18572270a067c9c11b262662027c0cf0c720684027810113b9033e00c8639009e15ec12d914b019e2f2435c870325aa1292067c0cf13b9096e2cf80190c72013c54b839106fa0a6c2d9834b0cae0c4465e8b2b04b612745208113209e028435d45b38abe033c4ed895b13390a6e2cf804f05350c4638185b306210a6e5e482b31639013e31c829b009d1aee81983790c921aea355c62508710a6e7d3829a809f1c2c31c804f0b3e1a7c35546e38e0e2f7236cd0c321410f161e28a9e8d77205440e87850ef60b448d482728c7318e400446b9808a2732323c53f0b4518e631c857b0c8e47e413a46478b3e191c34fc5410b45191e00c859f0d3e191a355c01915211a7e031873a8d1b2f7427d8bbe8cbf01144c24655a65a3e8a323c019150918e6004806311d1167e0258b3e818715042af87b1072a13bc23985b9041642fc7b986470c7e1b3436780c30e7915ce2a08735108d06861a5808d0121) (ReplayFast.packedGroup 6 0xb45ae41f39f7215041ce801b00c600242d18a93018a37dc53d419f81da067c50c801b00c600242ad8541034b11bc5ab419f833e495c4f88f6b1491067e07680630012156c2a0801b08de495c548855b0a82006c2378f6b17a503b607680190af2006c06180030af6067c0df84190a32196c52e860d1a3d067e00d80c324ae067c4d5896b225a26520cfc19f0036030c0d28969109e266a0d2c2b3033f006c0618105a4ae278a076c01b0186495c076810513560c444ca41058036030c7b589e281db006c06189888037121c00d888a80a7082c155401b81da27b41ce801b0e064164029401b81da006c26f40ed8e0603b481e805281db495c00d82a4813f17fc194401b803607cc4f6401581da041448e809f002a0b6a076c7f506720d841c381a701da06aa04fc5770222041448e82ad013d03c65038b0c803707cc2bd82750e06067c0d2917f003607cc48186e30a020b84381857b01e204a4339927d0a3e20e20d2c1a5033f07cc0cf8945159e25820cfc1f30e06067c47b81a522fe006c0f986e3120603ec2bd84b70a3213bc170844a834b1c0c7e9419f83e6161c0f984fb0582258200dc1f30af609d4280819f0036149492c8500803707cc2bd827509ea002438581f301e200242a080bb0a0e4464280839903e61c0c4b086a9212619cc87a87550eb61d7c6de87b3104206941608ac911ee030400d41a5814e0b045ea8aed206a082432486b1034a0f1c22944f583e603c42a0850103e61c0c4b090a70eae1f6427a88e30ce649f4567452583e62aea280c1f3157607cc47c850103e602b43818fd31205148e3818fbc8a0307cc15b88f689f71c0c5b444f58ab613d42bf44758aaa4c12172c05b02b507ce0f9857b128e0b940f9911b08e90b960f982e508eb040447642e583e61af43818e17117e439c172872d068a481a172c7630eae12a417241f3a4ae11d20d4cea903e606a226fc70f171d12be1ae8ffa890f040424387032616497448144a5848211dc49544878af611d413a447781ee03ec515430788e60c1a23ac57b099111564858a92888701144e84437808a00b44e542618ca22eba111c3730fb244f43f1414f8cde15d4111814f04c21a8430f859887bf3fc4061402180422a12149c393052507361d581cc87b32bf448d43c58a92420a1d4d31908e904f61c6813c814b1c4c05243798a82047212dc2e104b5013e170804e815b0574056404582ba0112080c15d02010d2e2aa84de829315bc0a442af8ade1e92105c3650635030e10580c3055e497c7dc8541078a0ea41bc855f08de0d2a1bcd25706f10f161058b3504160abc92f80c31f7229942af83a90006445c3ec8dc111b6194450243a984162c821bcc00314b6279c52f887314cd0d2e10582af01863ee4507420b8416157c84f820b055e030c7dc855f0f6228e2188c55f1b25089e27684ae84170abc0618fb924be14020f0c67b1b8e009a061c0c3164a0abc06181e10416157c00182270cb61adc8128815103e34ac06287b50e322cb46e28b3712b2148a105c0c3166a195c10580c30006196c59086b70c823672105c0c3044d07ae1b9834a83c3497c53280c3818607842af87b117890786061925f1525046e2a0855f147a429c85087550eae2f7407981e10011030e15783cf0186082c18882af0236409440a881f0e72429c0f5895912a9046e29e82af24be000c08d8a2521261d5492b89591725046e4f586d72325030e10582af24be000c004811b018a0de41c08a7b11de030c221411b801203142ad84ef2142046a105c20b0abe364c3d88bd28417497c157820b00060e0453d83a920be0ac453943a98cb60e0498486570789082e1ec855f07524aec1ec855f04150ea6001909f07510f6692f800307b24aec4f843d994f244b44f54311a4be0c44544855f0f622ed2188c2af07b2000c27d83df0abe10dc29e855f07022acc477831108873c345c944378a7a13ec2be87d91b82000c5598847171d0f7e00184fb055e497c1ef8a7b156615744af43df8006497c27d853d153e29ec81285730c86207429387b321022a421ecc00307be13ec1ec43df8a7a16140f5855f1566046a1a5c53d01fe0d2a137c3df04de315a1efcc771a750f665be92bb14650f1654f8a8b1526190c35b8d448697157c3958580855f0abc58a845506950ee65cf83d317290db62ee86c086970abc5cd43118abe364c2d18666855f0b1459082af0abe0b1429f83110b060dac29f838d0abe1f5c3f18dbd0f2636a40db90bb0262030419783310b462ac48cc8afa80ef01dc3914311858a089a157c2c5055d0be60a58dd485e713bc5e2413d872a0e445a74109827a0422163c003171d0abe92f8a6481e736f441180f31621089e0018b0883ef0e8c19641eba4be27c20e9c85b0b05046e0018a24820f09b46ae40c5890e1c32046d28522062c2a025c34720ed00b62778ab2800707ac016800305c2031400c850105c2041c001c04b0a82000a025c1eb005b00b4029400385c20314179804b00060abc0e9400385c20314027822709ea13b4179804b0722014c0f5811b0906156c0ae8a0f162a0b1c58c837b0d62000c2588b2107be07dc1ec8b3510f6023417c8b36844f150411342f383d60b840298fb9018a013c2a0837d00960e44241855b02ba3fd435882c7210e1d848d342c7941e0dec0018dd283d7))) (q (q (ReplayFast.packedGroup 6 0x36f4588813110a62de41e780070ab609845cd40638002006c061806302370e1c08d413984ba0e7c71e81cf0225018e0318025059e2fb2031c01b01860e1c0008063023741443398113873e08447004063800e156c00d80c3070e00040128019173a2ec42c186410ca21f645bd8dc10226061472c40198036030c0128ae0802b083c6dd4007803625140614001804a02b400080151359000601280ad002a000403180070032006c4bb80c590e6274200ad25f000d00060038139023600241c0839b0032006c00a8001018a276209cc007002a068208dd119037d018e01280ad0146018c046c01b07bd018e15c8062809f006c012819f0012156c2a08bd508de292a016c0251495001e0038a73000e00b4027825b13e20234084c025015a262a052c01b130224c453a408d803601144c1887312fd013e01680070036030c4a2855b0a82006c548846f13e100b6003802d02022622016c00705720f3c5424007800e00b402782c705e6167c012801b143624c44d7402d805a1a1400d80c3128a013c2cf81fd072a150405286ff16ad013e003804f0036191c29a8a38809f006c323802517a9001e003808d009e0b1c0fe801b135a150448b404f8036030c1c3804e814b0dd42af801b0fae1f6441180f30396370437786ed0b721b9436786cd0c621ad433240a3804a2792046c007011a3ee400d86470036110a046c01b0c8e0ae45cd4063804a2eca027c0250036030c7dc8475027a07f45a68b570a7e042469c82cb05b61b2c86d8147068e422a003c0250036001c0278063011a046c579408d85aa2512031c2c70b3e07ac152404f800e15042af801b0722439c45c87630ed21d5c415804f00c60234052801b0a8222e425b8a5c811b006c32385411172439c3b1875700c61da4415855f07221bbc33080c71fd617bc6e080c3128a1b3425c877d0b3a24d48728dd31f32028c2e5873c80c7009451f90a7164e018c11b404f8eae0e442af801b09de013c4a28009018604e400d84ef128a030c012808d0515001e003802c814b04e40044007803601140cf8009037a07742cf82ab0d0a0f3c2cf801b0a8206f41ca831116a6235c5a28007014a33642368d390c8a18f435985ef0cc90c462cf801b018907760cf8009072a07720dec541004a006c0de859f018a2d7a0dec0250036191c27e88b88273006c27681bd02710bce00d80450b3e2694439896a85ab167c50c81eb16b9077600d8647018e0bcc2a090be805b00b454f82d5005a0ab4188854103b90c4600d80450b3e25f45358873059e27a47dc8a6885ab00b401286fd033e3e3c00d85830fae208c00d82ad203a29ca156c02515450aae06289a6854b167c00d80c5142500b62af801b033e00b42cf854106ea00242c187d70fb2370437286e70d6a1acc15283951a7211b4079872f0bde18c404a87a30ca21fe2152c59f004a2d643288b6e83fb00945b8402d80361a7a012c02d07de0092016c541054a0aac01681fd0032009400d8045033e26cc00482c50ab6265c2378747070e25b2152c02d03fa006400d82ac83fb00b453d82ab03fa0a94163c19f00110a961c6802d0036150492989b883fb00b415581fd058e29ea0fec2a50036030c01281a5870e06940fe42a5805a167c15c82aa80a70b640294025854a009444342c78036185c512405390261a0402942ad9c42030a155c025005a2de2152c02d054a0ae42cf42a5805a00640128541054a2a140168f6b0b3d07ae00d84ef03d5005600d801501850a9600d8a830b462d2a0e9c19f0012156c2a0801b145e074c5cd420b859e0b144cf419f80361c2c03180c281db006c0618999214225ba016c01b008a00b40cf80ed06ea006c4a280c513b22b9c01289c3128a156c1c382b91cfa26b4378825d05b23dd20cfc0ed0a8200b400d89450ab625dc23789d081db00b4012819f01da0e1c0fe857b21fe06961d386711c02082c40940ed833e00b403180090ab603b40d28a390ca2292420d81f3859627fa0d2c541003611bc30b8e21152103b600d8025005a018c004855b0a8203b4517419f805a07cc00a819f003600b403180090ab6150415c81a5143107ce0cf801b005a018c00480c503e638a4104c2b916b907ce0cf82b900360ddc539419f803600940168063001203145cf819f1c5228ba0cfc01b004a00b403180090ab61504076c46f173500b600d80c3004a00b416289c2805b006c06189a0804b03b4016837f004903b60cf801b000603b40f98b09062229ea0f9c0ed24ae006c163419f9c3200b2076c01b008a03b2082c343206e408a076c105128a156c07683cf24ae0dd437841058036030c38580090036030c92b89e30ab6006c0618d93134103b6016801b0a8203b438580090ab6160c3ec810506fe37f44bb410580361c2c004855b05c22bbc08282d5235903b62a0802d24ae006c061837f128a156c07687d9033e07cc3288a3883e700b400d80c306fe37f20cfc541128a03b43ec801b1bfa2922076c55b0036160a016c01b008a067c01680190af203b492b801b00c600242ad81f308320de452e84370afa1f646e092bd13c507ce0768063033e00b492b80090ab600644bb83730de1067e88d802d805a26b407680630012156c016825b24ae067c7b5897f0ca2260a0cfc5410036168c4c3402d81da006c03180090ab6067c7dc81f30b3e) (ReplayFast.packedGroup 6 0x7c83480ac803f007c07a804507023f540888fc120be08b400a8553009e06a45d4865712ca2b1447f862d01160d14117404f803e03d40228fd51e6e062c8244045802a011402780d1858a2c22022c01f01ea20cc022404f802a2de2022c01501ca2de200ac0150e0640ec07a402d805a1c443848bec805b2ebc3828bb2802b0f3c00f80f5009e34cc7f68045002a2a8c2b0802d204a2a4c714931a805b34cc551838f102a208c377865d022608d200ac0f5003e154c06880151fe60e3416288c7164a2c84239902501e6205409a82d30059034669982c502362cda00ac39f002a0342022c01f01ea013c2a98ff31fda2a146998bb3072a15845cf9025102a207441187b30dde19740898b151736192405591d50089044e1c38e2d0162044a0a3c6af0cda1b7a029c2cf0309013e07a8053028e1c8432d804f059e2f6c35b8d2a809f03d402981470cb61c8441e8baf173e013c58a86430cae368a0a3c5530a221c84784405380a603d40a38155030b0b1459a4155859e014e07a8baf003e014c2664147803e014e1c380d10fea216400b805281eb00045c683cf01e904de0008ae881e7152c2b184730d6e409440a881b1b7a208c07987890f7a06d4813848d088210fc09b86cf0d9a0f5a09dc4c904e903d60008003027603d43f38e2922d504ee00080250006007c13a810123b103d600180f5025f0b14084c001166503d6000801f073e00940018375070e097409d80f51c7a2a7408481cd22c637bc3724109a596081c1a38895039d040633883a7040e0d1c42092cf05461b6c13187fb116903d60d2801e819f081c94f40c580022a6a00fc01f018a41a459f80c520d2007c06782bd1fde2e3a067c0c5003e0ae406740ed8e222e3a072c2cf171d033e8348b78818b007c061c0a5015b000413240a580022e32051cb230c86190458d408d8e122f7200fd25f003d0096000812e803f0294539801f152638a44bc401f814a007c55180250e1202342a984730d6e151c812881b0f7a23fc3c08a8909da028a052c08d004a007c0528e29262902962b182e10cb60ae45b88b5d0e1211cc35b8547204a34ac40a82c5104603cc3c48afb20aa347c21e8e2d0cba162486f40a3891a0f4c548401f811a007c4228024811b0094031c0012361009604680631fde0092046c08d012b2d341588b14811b018c5a68e2905c2196c41e80d1056e2e6c56683471b9241f428a8fa9077235c2031c3cf00050096046802500c62db47dc8b5d208e3f540778b710e0a11cc5ff84f111fe2d42046c02500c63ee415e8bdb1faa03bc1c0847311fe2ef4278852317fd018e0318e2911d1018e01288e9173e2ebc027c553070e06ac0778b9b0c8208cc022c8ff17290096000802516d500b607a80e4804b000415e8be8804300045b5401b8d5a120200cc00117b100460008732800f00045f540039756000600d8007000637840004007804a02b400c802d04d6004400389b2803300440038025015a26ea008c01b01863fc400d80c3002200b4010826b000e000400d8b730c2e38ac53b4011800e013c00880450032001c00d912d16110116046801904d6013c022800700c626ca00cc04f000e006401280ad12d902360278045000e0064012801b144e2e444dd912d1616018e4a284f70145013e0468045800e01140038b8f0042013c1358007059e2dca027c0070032288c1678a1c8043001c00c8001004a006c0108a26808b006c0228011059e26c2016c019000e2892010cb7b0c2e465c53e40078042001c016801900c5001e0468021000e013c016c02d00360114062402d805a0b1a027c007009e006c00c800103a621cc30b91971521013e00c804e800f008400c800700c7018c55b40078042051c00c8001000e033c1678a49225e07ca031c4f712ed00b601284f713c90086010802d012a018a051c001003625141bf852b21f902561b985430002006c04a855d0b72160431d87d90eae05540d180a11c0e42844d0409581462ada031c02d003204044bb402d811a008600d802d0aba008403185430b0204242a1855d003616043ec875702aa370400c8375000203b42dc826b1ba6251435a80951c320292010c01b00c600b44398543000e43f43ec87e30f263704000855d06ea16e46e986b5012a465c0104109871e088a031c02d0036157400c8001028e0e3c2a088271b963924165832f0d96197442089fe805b006c01681850146251400480632152185c08440a3804a006c0514185803600b400390fd0fb2030c00080251766124c6fe8aa305960d748758aec828f006451740a392622792016c0190059018e00c8025003628c458b90a10002009470c90908033009405680a300c6157400c801b13421ec44e840a38002046c031801900020de40518d850cba051c965820a828f0b3c1658990814700644f180011c32006403180a3131200044e189a120de0b0c4c940a380c600644c48001138620044e840638146006603181470032000400d80c302761504000811b071e000400d82cf08da197416592cb14a9006600c801b0186046c00040198002006c061813b000e156c12e838700322a0c53f86510aae29d20a3c0630002006c061813b0559018e2a0801b0186000408d814700c600041cf801b018609746c2903f2651051e0318007072a006c2ad8001079e160c69c87d70d96)) (q (ReplayFast.packedGroup 6 0x1c7498544878e3a21a223dcfed05a503b641e82c5161220f416980ed1fda212c072847b09030ae459f447b9a6643045c992cd0596119a076c83d13720ab40768b3f059616b423344798e7e4302156c2b9107903b65c3883d249e1d7c4108b8f01da236c5c1426b971e1adc5ed4231846209ac1b7822c84630dac1b9823084c3098415882ac84bf0084158810881572754055825e820b081c1a1839f0122408c082835f20161c7a23bc8c508eb0d54590446f8e0a2a8a236c5a912510cd60528263066a04da233cadd0d6e2b12113c2270c861904554422797a619245574223844633bc6698cd6844708cc113849d044508be32b82c71ab902ae05580a7045d11762fe90888607390c18140f193aa03c40538a2888a7129423b8a1c88972e54224c709177d110e90b8f8888832724590443f9d023ada21bcf210b210c762818775063a3ff213ac27525250a0607c8280885b2e5c0548a2a833f09d40cf441b811646fc1ff8466832b39341f2803d0329106619f901e82cf332460c81671ab10fbe07c8dfe87bf123c9998417081a35f21eec52f1f150f6e1a88a8d1179079e09481e687af2a445cd8a39127a2f121e7c3ff07f2146a1bbc6871a2906e62ef837682db06e471a41638922058c0af816d1981058e604816317f50f363888bbc878f14c47aa43b98a6218621b1c83b1fed0cde1c28fbf02921f7c33e8ede85e7010c79742df8ac20cdc81342dba46606d212dc3910431076608481d90149073e54f86411521054e15e82b104b5032e854839b0b2e002400f814d02a61f54004801f029a054c08e864d0c12032c8cf82db1d9e146445d833d039d032e0a986090012007c08e864d019616ec0e7c51907520b4c368419f8e46067a0a1c3b904c5018e1dc8263015a00940a1800305e6040403141438772098c00180ad000e0bcc09781e5065e0ae40108143018a09d49664143873e081c0a190eb23320d8c16f80c920721fec0e743b980060ccc06143798bb2177c3534377808e0faa1a5d32d1d990ce63508e7b0d4d0c462b181330e99000600092be85e700041e642d58002112208ec00102390b4e00087e6858f00045e742c380022bda156c00114dd0aae0008bd0854b00044eb428b80022c12144c00113690a060008b8484f700045c4426b80022dda132c00112e5098e00089e084c30004531425f80022c7a12dc001166108de0008ac2846b000455c423380022ab2118c001145908be0008a36845b00045104229800228ea113c00113f5088e0008ad483d700045f441e786a222bc3098c9481db03b45bc409da59602742d681eb06fe1a0439081d3805a346a0e5c709149506e62878fa8816f193c96f409d905e025c05b8387013a07f44ab8138813b4b8c1cf80b7070e09743d080f5105e025c0e5809d0b6a01840ad82dd06cd0276103839f00ae000405b83d103a6072c00480f5023a4b2c32e81e50372079c111836b0666242c04e82cf1541088e41780c104462ec45438b9d257a1d8485c4223a59a2a120f3cb7917264b341678a7883cb000439341d38e0645fc01641cb8002081c05b882f070e03d495281cb03a6094c888921711c21c9a0e9c0b7073e0e1c12e8e3d2596079c1ee41cb816e0e1c1cf825d1c7a4b2c0e5895707b902de134882f259602dc1bf8383050209ec103820b04a6093c30285ad03a60cbc050822303ca0b3c965868117d9088e1678a4883a728bc0128e73007e010c1a3820b08be081c111862703a61c8446084a5107a196c0168cb883a715ac33b83db0452074c2a8847a83a7129441e865b03a632a465a8bf9194e32dc2e685f4844739cc01f83470bae1a0401287210ad2164c2a884a5042320f4658420b812e4aca0f2c38f0e12254a05bc82f012e09740f281fd050a010405b41fd8c9e04e20f2d2cb105e081c12e809726464b1473992b30c2a079472585d504a507ae12e92d91be107762a98dd900ed074e094883d0cb632ba0e6c7c11dbd072e2ea8e4a837f0f947d5803d17e106f643a862c834f078c1c18deb04be3dc206fc0df1889069602f840083473a2c17f41a18002291a0aac45d09a505262a99128822b12ec41a8d1880ef007c00488b100ed014e02984cd175d01de00f80090292045403b81bd04ea067c839842d02a9067e000865b0fce34aa08ac0f5003e002408a80770346000432d87e7034e069208ac01f001214340df8115029606420a4c01f0012067c0a481a1031a06fc2aa8eb908f241cc256900c834f15c4008906b026906860a4801f0012068c00080770cb61f9c0d28001034e052432d87e703422eea0d3c0f5033e01dc00f80091cc200440c5857120d63ad433791b709aa0d6c0d581a7234a48920d1ceb920f6237c8394149803e00242868149022a11e41a58ebc829300043f3865b00ee069400f800900ee39842b8801120d619bc0a4419f803e00240d1819f02aa06fe00080770cb61f9c0d281bd80ee007c0d4c7910011067e07a81a3010a067a0d1c077003e00240d1850700021f9c32d8791034b09d469541a3803e0c7c00441558aaa11e4283815480ef007c03b8008833f067c00141a19b2230b420b8d98833f00048b241858462089c383828882ab12b4407413580022d22089c001177504460008c0a81eb0f3c027c04f0aa603ce00f8ff70011013e022811b004901160318002803f) (ReplayFast.packedGroup 6 0xf2c33e8eb087970f2c1e6c5e7180248521e5ce35083a3e1411e85e7180222ec4a1867d17f50f0614e84630d490ebe2fe83a582aa10021c9c8d115790e3e02d881102b50dbe0cc88bb023908ce119836782e2132a0c2c185087600aa17ac2f51749006e2308155092e006a07ccbdb01f229221b2c68b1a210b8e1998bae855723145e98d130d223442149c0f9173d08ce612816917f907f601588791a01075e381801083870b24166823282e704dc160810881930e5c1bf80c925fe4aac8118703018a001c09b9143056e0082064c1730c7603241bf82ab004202a4560870325460b420b9c0c903fa0a4c1bf8397018603dc15580210a9a12a40eb87550eb20d94411875302e604c40e1834305a30adc09b41c380420e5c0e18091064e001c38186cb07261bb4854856100110a4e061837301ee0cbc0e18091000e0aac010870309521d5485491ab00120b8c2b0829283fb241c038813683af0a14571836681930dfc1cb80c3015a057412e810504ce0cd4064828506ce075c168854f05dd032612e864f03fa0324268436ba4d63c0a198c15d08a50bd62798b9e855b380c07b8fcc854b10e41ef802a853b10d4430802a851f0f4c01541d983b204da101c20324990a260f1915a846b4b14963416b82d646ca0e2c33f0389044e1cf8e1e80570a745ca828f053a2e5411a811314660a245df829d172a0ab45da802b05722d4416582c5074a2b448fa8b188227044c1528a891c322d4415883fb16310a9614e82a4846b08d4544429d82260bd45de829d1fde28ca14ec2f5177a0a245df811306622c6414c8a89053a2d443638bb486632ed41988a891c320ac45a8433185ea2ef408982690a9e1c741448bbf21261b1c3aa8b511b7a0e643398ac90d4a1a8c06085d50c6e196217ac289177e1c1417a8a89019628cc9388bb485eb0a245df8705022648445a883990662450c12e8a33239e154c7a788151e6e2ed417a92bd16f90cc61648b188513044c144811306621c5c1474331851e43a45448113046a0a265ca871b0512495c5de42a5846a2e52144c2bd1c2e2d42015c36f21c21d5c3c7838f05960ebc19782c505721d542a683ab051200ac08e80631fda2d447e28a8885132ce455f809d15fd0a0616780a917a50996384932a845b159c45940018002099414480ff054900060008281045908d60898235079a1cfc22442ad87561bac2254235851e044c11a82c505722c645a892cd05962b42147c2cf177908d639f8bbe841312f4684420187d23732095c3e723760f92067c39f019d03a638c810906fe408c0f582cd026d03967f88108815f49c4155408d9c3208d200ac685051e100c10a8625040e313c62185ed04021f943f885c91dc2310474e8c46800b01dc42580bf05a6032c00a815d025202340028a3c811b032c07d812a80ef02fc35b807705a600147f78a3c802b005407289d880ef02fc03b86b705a6001451e81dd13b101de41e838d017e0dac1698333002a001451e82b916ba34cc5ee808d0aca0f2c8eb878d0cba36f456480c10236423459282bf08cd005635b80be800b00543f9800513b202fc169819b0a9e03dc70181290eaa36f403b883d0e3a03a45ee80af16ba04ac4258ac9018241bc47a40af81d22f7416980bf002a1fcc00289d900ee20f42a78e030eaa36f41c9915910960a6459280af178903a616980bf002a1fcc00289d901d201de8148bdd0e2e1e4200ac01500ee03a692b883c80ef2f1400a82d31a662d7403b8a3d23b61d546de91a71bb6212a03bc2d3208e0ab200acbc5017e0b4c5ee8015023a01dc36480e9107a023448582c510960fec59240e99fde0b4a03bc11d0a9602fc169819b205202a407b8e03025220f43aa8dbd10ee212c14c80ec802b2f742b080bf01ca005441e8a3d011a0e3c95b82c505724bcc3778b2516ba0cc432e92cb08cd0016072883d000a212c8e68208800b2f14072883d071a12dc03b8a3d02ba02fc35a86b305a602a492187551b7a208c165846701d22f7404683050aca2b245888ac1000a1bba074c7171c2e1b545ae82b11649039624682d2817f039438182d3207602fc16980e501d226e42478479107903a60ae812901d22892095c2991b5e03b605d8c3681d335d45c340e5817e0b4c072848f1fde289416980bf01ca1c745c38493137103960768a2500ee26e405f82d301ca212c07482991c322c241588b3e81d326e441e80e51096386424040e585a602fc072883d01da289415c8b3f02360342072cb871fde495c5128b9306f649341ca875506222e0c3f9852912b22df205fc2d3171e039405f884b01d2289409589b909221c145c9870306f62e1c92687551b7a0f0c59f930d0f221fca095c48f01c903a65c780e901ea0b2458440e981ca0b4c1c085531faa46cc8b880e505a6411c5c980bf10962e3c9088b3f07323f547e0803f025603a41c0825d06cd02fe23d89b9170e0b4c32d80cb0ffe2894094813106f603e4256871b21da02fc25286e1194218cc25c87f307820cbc04844b98ba613642ef90a2895b2e3c0658a2517261c1424840e581ca20f2252c9b9170e032c512849382523292248d2711705123e23d884b05a6123c3f9801f144a12442b18b3f1eae1d8c3ab9243170512461e18b9320de3c4c23382c11611123e2858ff720c616542a98b8f17061c0c9388a24891b)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c00f80ad1fe2054c0e181eb0e3211b47a881f50445054e0258f7706be0d740488153040e441c22b818311b1054e025817f1fe2497c0a9826101221b2c38c8703000e49bc010417f8096144428580751032024438d81a302fe11b4708862f204636cc13e835d22f6060c7049107028e129c1b2826a82ff068c02580750a16007c92f9023072e3fc40bf835d064a091c0d3c207034d068e02580750a1620940d1817f803e3ddc1cb835d06fe0c94193806b030605fa0d1c04b00ea2094048871b1032142c00f851108da3ddc1bf917b02fe38246d28657055505fe90a82ff1d360a7203ac3450095007e00f800880af344420a8cf8809708fc285851100ea015c1a3827d047e015c03a81bd0096497c0bf81dd242a480c17f417f8c420d1c103824f02fe02740fd417f80824852025c61d068e142c0ee925f0346069c699804b0e96081c0bf8f07049e0c243a08fc2834f485493282fe834729446f081a7041a068a0dec07500ae12941a38207216a06f42fd85f9108109f612b825900d60fa211fc07500c60d1c6754201a6463c62067c27d159901d603a834100ea12340ee80cf00ae48544fb82fe80eb12340ee850b0a22033c02b84ed036e080403a8c0c84032b140db800915ba248c4ff40cf891a142c2888057019e123c552865b05ae0d04925932d1d9a100433983030539033e288865b0a22015c92f83831bc24cb476682d70682080490a82ff21c60a7202bc1890306063402b80cf0a22142c0ee823f05064cb4142890f011646fc9918e52850b123c5528d331e0e214a141c30b05ee394c185803b2646022a11fc0cf0a22015c32d8d17036f119c165883c828f33fc68484071a49033e246805780ae018c067414199ca0a12067c18d19d5015e02b850b03ba01fc03c8e53013715a404988051e99024e7a58e6680af0774285851100f206340c1818924be015c06680928097033c0258147220d015e04d84a5028206dc02b8f9f047e11b446e41b78cb60e2204dc0d7088e026c74580c106b606dc4748283047e15a41d18329094e0cac23241b78ad205040db846507b33ca423c41b786b60d8432e866b036e3c1c8aa83899a2e01de03b884a836f0e241ad8329047e0a0c52c83d90aca33ac0db8fe90ec60eb49a144a99c324c5c70c8b4d1c320adc86d44a5908a2d3415e8bae8587183c5b682c915f5054e0f5815305920b0a24bc26b059e20f2247c48f05960b341608b12891f123c16482cf154d123e2db8aca891b04dc16582c101ca000a240c00b07cd11ee042818088f301ac19444139e623ada1c6c44d18510c8628483f51eb90a0638e807100ea21a408e426582ba023c0398bee84130ba405f418787c62e7a0c0c34503020e340c684131ec6061c0c6826508f208220c0c47904ca104c0c6818707ba06047ac82098682196c1408a928303063420980ff07ba1224040847904ca06040c384210902002408a846d1cfe0d044c6832104110a0664b88aa81ff099423d8413030206340c388cf1dbe15ac90983410cb6212c65189f1152603fc53d42099096347c1048cc484cb0a04132838d882615a44038b0684cb0e3413282810c590e361c68281030206341b8832b1a32002420d848e86e30dc46838d1d080a33f21c6c28104ca18b4688818708260a040c6838d083733e42088d0e871b00f4095426584ca11ec209818d00da28bc2ca871709490dc61b8840b082233da1b8cd05080e33ea132c28108f6104c0c0818d04ca159c1c6832f0f0214c441d859508361b2c3818717006e394c0608feb0e062f549798a4a84cb0a0423d8413031a0cbc004856304ca181c2ca8703092e4acc1b880c11ca50dc689b876305961d5c50091db15b109960048413065e06342b183710e120992140c47b082606040c68187065e01b424680090ac60a0443484890e060f74696867b0952125c1b8826584ca475c3c6865d1b7a419c89b449785720e34995878d0f1e36f43ab9137018212b424b8a1a895b0ee497990e501421afc5ac44a9891228bc252cbb3173602a43b380c1018e1fac3398b4c892f19cc3f5448f9a3a12fc661428185020634209847b091e16543818b9b092749c45d74281865e0634209847b091e0e343c0853b0b2a1c0c1408fae891f28bc16582cf13f912362098181031a24bc3c044898e2e21a2240c56708420f74271447b83ba104a23ccfed08270d14201c003059604da1f8c40307e100ae209802a882b10540154411882200aa03ac07500550f561ea802a80df01bc015445389f200aa214c4f10055103e207802a881b1034015440b881600aa204c4090055101e203802a880b10140154417882e00aa1b1c50b06c50cc60658024834f0d340d34241866209021e5c42907950a261a48288863b159c18e444b870a16ca224c15d15190ef62b283bc88771c245ea44398e122dc221bc553101600e46eb4435802e1222114c5470a9e08a21f4c3e905390f8e27f802a87bf2e3c4968b1287a70eb43498bae879b0a9414e85090a060f8a030c06120fd045608a8d4a879704742888e428467159c21b407380e600aa024c5e71802485411980490796047474380f51ce50f2e2f38c0105fd08ce71a841d1f0a08f42f38c01079a08cc1e983cb11e10f4e1198e35083a3e1411e85e71802059a1e5c67d117508ce1e68e35083a179c600823305fe) (ReplayFast.packedGroup 6 0x176c66a82e91a2d04fe5c78bb91b6a1c82083c28b19f1038e1188c2a806b00d40e391831aa901be10a80351aaa35b46b8869304da0eb417483de806b00d486b81071f4209b46ce404d99aa04fc0fa8fa11aaa355c2048c18806300ac2ed85d7262100be14a80208057085431185d9049a09142ed8cd5005604fc2ea8265043a1db43f282931a923b9c6b2402b805601bc2ed8cd5048a09342ec85d50bae188c2e28215101a00bc6b68c1d1a9235c46568ccb04da038c2fa815f006235cc025848309aa146a017c02b005e188c0258073023900be015806f0bb6093466a85d50bae30a46168bf704da0bb424585f3005e030a015c5db049a176409f8cd5048a17542eb86210c46171410a8123031608b40158c29184a087424287730f3207fc01781eb0d1230ac23182fe8057062c091802b1a9a363410e876d0fca01346c784630392323a0c5c1231ada30746a4821d0eda1f940268d6f08c603746464123824635a460e840d1ac9048e091802b081235ea091cc21080a3092037c5db049a176409f8cd5048a17543108623042a062c091811d04ca08743b687e500de07ac03982bd03bd01be0c5812300de176c66a8215049a176409f86230baa099410e876d0fca09141498c1d1a9235940268795046232342b4845f101101be2ed8cd5042a09342ec813f0c461754132821d0eda1e6c08e806f0a3509961558d6c80df12dc122824d0bb2188c0378c21182a0154132406f896e188c12685d9048a01bc1328d02846308c46b741df98423ed460a41238baa175c31181231a2e062c24f851f1a26162c3708d1a8247093431182b6805f188c14783d5049a176c2ec85d50bae18842e2821519aa0a4c1a181230eee1dbc86b81df04d20d5417080bb1752154c3e7802f11920bdc122880d1c82116c6fa829716b9048e1498623049a176c2ea85d70c420d0c17382a902460be4687802b180d048e2a88569048a093423180650246162c72086f903a5048e14782150606125c1a6811d024600ac0378d8f1db23532091cc29071a2fc409180a28607353c616804d1b410aa63118293068618840178623049a0a4c1a182e705520be612685db0bb217542eb86210c463c64406824d01764c8c3e781231192142c24b8127023a32c4616815f199d0aa63118293068615a4122824d0bb617642ea85d70c42163439082a911d2087c99187cf0246232417bc497045b30b40158d90805f15a4231883108c2136c11b84dd045a1c84722802f11d2139c10f42e78ad2154c2c782b7846e0bfa091d2c5069a3f9c6d8812702463392155cd7f081230a2149c623049a0a2e60384091a0509961f985f7182a10246a4425f9aaa306420a8d5a846310246c041f7962a40cc5cd41f59b0630b42048d7083d30e7c03590571d29054628582f8827f33548788035183904ae2078c0681c310747d2812b0801015e02b8c06818f02b408b811d018e0eac2a880e10b161e440fd808f067e07a45838d1b047e00b4125861d02a20c2c8f2813e83d3023c19f84d509ae017c78180891f3e00ec1ad8f7081c3097c0568117023a154407082771f56111419f8daf04c90386854825f015a045c06383ab0aa2165414180e1011e091c19f81f50d3619540f485950d360b5c7a488cf251e1b7472881f683eb023c19f87eb2602463c1cf86bb05450386056855104be045c08e81f501c2058a0fac0ad0aa2031c2ca825f022e0a0c854853102b207d419f82310c5a1fbc2fe869d1862425c72a8ac683eb047445d80e1824e4852063c0ad022e04742a88db3018e162c0c38d0e818f1e446d980c7015a154468d802d054e33e2063cdb3173602b42a8825f03ea045c08e828f00e6490c0708755018243ec54980c7168a378495480cf077a2e82142caed0e122b3213ec43b173509ee1498a2e82a3045c056855104be14b429790cd1e2a10bc936833f0496054427591e5105906560e58a2e827f4a3c7b8862b06b6091c71d4117815a1544285814b0a5e14b42728341032a138c09f819721aa017c08b905d04f609f4141c41b1a2109f61a08d3523ca1f445dc849a84f70b5c1c181e32002339418d91e504a108c6296852f0461097e2a980ac846339dc270414380ea01460228e19015a050c12f80c500a208c40d08003023a396c3c787571b7e1d1413d425f8e06097c0eb427581ee030a130c45300e605e212fc3a7236d000632d8001025232ca11fcd0319f2101c688423780ca0eba0d7c25d073e37840d74229846e0b0414540cfa12e033c1608b1484470b9c65840e1945610b41bd80e121c107ee0398c0683eb28ac1478a288387436c16582b7169906f67928f5c834f31b45f8841718dd068e633840b18dd05fe0bf8c7518d61014632417f82fe318c2038c6882ff102c2088c5e82a73184637841118d904063e5839281cb040403a81eb05920392080c15302fe01d4010848d20de0404003417fa4be03120a9c2b101ca01d6022802500c61234080834704e9012e02580198a2a143400f81a10096145405680a500961454289850d001213b418380188097012c0bf8ff10346054c283817f009601d405682d31fe2497c04887030e320314003825f073239b48e4836906be08a496986e482a7012c1a281530096007c0bf8ff124be3ddc1cb835d064a0c9c0c181a70919068e0f582c90211054e0bf804b0122)) (q (ReplayFast.packedGroup 6 0x322409a8387042d018e03a8011028600542018025003a013c00b8089049a1a94391814f0269013e40b86731cfa0d7c22b402f8022100c00b8015028603047298897253604d200bc02f08060074012824300ea098c0088017001601f402c881705aa14746718951004100be201801d004a090c0088143002a47e4391813b19d23a24223804f002e002c02c8817005e3222027c44f006e225c05c402580c633aa00ec075015a018c00e835119d5007603a826303f60bfc05680110c4a485400e827f0672004200ec25904a60c4c103820d062a3bda00ac01505fe005403a80ad018e00441318001009e00941a88c9b024a007497c86732596227200ac075015a031c00882630002013c01283511936049400e843503423c0c07492f90ce64b2c05a8109014e0052074c07504c6013c0568c9b046a394a063c07504c6013c64d8039007e4852012c07504c6013c0318c95004a00fc01c80de804b01d4056800100c6098c0278c95086a3a8c65d802501d2031c00440e9802207540a1402580e648b2008c025022207ac00882c901d1035e2378a9e818f04cc06240bd81e602f400f811d00e20f4409b40bd81e6039405e811d00e6141407980ad037502f6079806d0702032c08b80c702ba04b49528343241622ec06b8159017a02b410b91b2825b031c03880f3026d031e03680c70239045e03682fe81bb037463d40f38aa6045c079811c822f01cc0388fc11faa00fc1c080cb072e4124287850900120ed40ae8343067a196c2338e9114ae04cc66240d780da0d9c0b340c7803e0d1418f40af8bbe2432055c1cd0fbd02966cc8d710822364204fc0e51e72039428580ab013e241c0a8807f068e435403c90a911621e0405d8117025a007405240ab813e03940a8807f0a160d1c86a8079215207743c08117025a007496280a5a24a035c729409f81ca027c0638ff6813f0394285814b013e065c86a90cf20ba154c0ee80f5070235da04fc0e50a16052c0c081911c9a0d141b1818523ca06dc0c5408d8d3a0a0a028c26f04722c82022c62d068e00ac018809f0c4d00c6316802b0c5d000e91086e88003000400192570006032c0d081eb03ae02ba001ce1900890006000808d020a0144000811124be023400180ad0196068408e80ab0176030c02790a906e606743aa8823014a189401886a70cba1c0c01080070012158492340a5809e147403982d518760dac5f9408da4be044400080cb034205cc064811c800702b400080cb034218ec001805124be0cd40ec8229023a153c1b9874505de1d6c1ab81090ef6029c13940518006000406581a11fe2047406481eb059a0af404640038006042400080cb0342497c08e80c903d6000408281c680070ac40008105004100060038051000602b4052800120520682000c003000205ec0974051a4be098a000c19f0662497c000819f00a20792000d25f015a032c000419f8392067c92f8001a15200020e4cdb30285067e065814282b70e541884143815a067c8fc81c902b6007c0a1415ba3f2056c32541c9873a1c641dd81bb85a606ea000c2d30a3200040adc3a904c504fe3f7802b1e9104662a8850f09461254250828c81c7230c97b838a81b30df41a48db503c62ee47768fe280df0d4412f404f84ea0682026d323258a056a01ac2cd057a3ed2018c6a1114e07aa015c031005617542eb80351ac235743708d5e806b00c468d86210bae17542ed802b0062176401a811d012233541d6802d1c2e01346ce82e9175e2de45a6872505662c52026c3ad04da1a4c17183de806b02440ae8cd5042a00d46cf8d9d00de0ba43b88783067500d61e98d1a8063176c018813f0e361bac311802b0bb217542eb8621042a344c06c83ed006a01343b687f7009e0464071404f8c6217c433140358bae17542ec802b0bb6335468985c5042a00d43b687e5009d00d61368034809f091c06c83ed0062013c2c5813f0e36175c2ba802b0bb617643108623042a0724379846908ca016429b8ee71e0a12cc6a7830b092d07261238031009e04fc38d802b0c42188c40988e9043e00dc72b832881b300ac06c8cea82cb017c78140d98062013c2c5813f0e36188c0158d03101a08dc65f8c8101b204740b28c07048e072206cc50b03ba3d0c3e78c072646036462541c9901a21f47a141198d021292027c13f0062175c2ea802b0bb6176431086230392013c2998cd51ab23644174892d017d013e0e4871b023214cc027821d0239013e381804f03fe08be1678b9a83ff07fc3209160845b10a45e281ffa4e228f208cc1ff1192154425880090956114c08e811908fa210a0ffcbd317b60a3c6b8892d04d5072638d853303922f4c0ff8fdb023a077405d89d518e231cc6308485164507fe5e98d8d1ad20a3c59141c999aa07fc0ee811d00e6072410ec2cf030d07fe05d847513aa190463841c99b1a35a461281c925ca31b2018c13f0c421ca41ce802b0bb617542eb862119aa37ec11782c71b3a0ba401880a4838f0af4010413f8baa344c3108721027e175431085d70bb600ac1c0837f03fe36bc0e341ff827e0dfc1c080ba827f17542ed802b0c421c847f191e7027d071e3908cd518e6316c1749311038d05061bf814083bf19045e241c9889a09c459041c78e4227e44b2413f827e00ac675418b845a35c209fc6210056176c2eb813f0bae) (ReplayFast.packedGroup 6 0x6e48be4295852a3b4414b9214853303f42324297852a09a47d542959c9e015a148c2690a35057e1a8815e84d3044408b811d00e609a2145c2f324290a0e07a8f0110ae14e4021916e84c3125407a8c0508c23c64021826084d3045c088808f180d098624a80f51e9614e2110c673241507f631a8658838320140e080290d4107067a188050d49063e05980c682db017c22d880482bf013c60141558096278a0a8c11d029b045c084894a824b10ac583402b80be00f4015410d976621dc54240eb8b4a1b4a00bc5fd002d0386633840518c1023614881fc80df17e400b4065809e01ba026c05f047d00ae7a280e0805300fc015808d005222dc8574029811a00fc0148863050500a66818c070516103c67c8d1102da38e425085af002e17fc66a8d1704d217a467085d1005100fe34e803f02be08fa01fc08d016a00ac03490af062e00fc26b851b00ca03cc34e80e5024a1c0c026800880cb215c086875c809b42bc305831707da18ec09884ed009a0e840a681c1063211842388065258212a2032c11d011e00ec49b832f04c21d3c3a887c31b82131c2908561235e4ba4518404d89ae21fc0268e57242900fe34e802b011a02d408b81831c720a7476580eb08c20bfa015c08d02a21a740af8065023a00fc015818d07b208fa01fc151011a019408e802b022e057c01f818f02aa0d0432d403f803e4854991803f1ce6026a0aac117031e0d04015869d053a01ac8598d170442119a032c15d02be054434c869d011a02d411f806502aa0bfc035851b011e069402f89131eda16c4782833f06da12ca0aac23f07fe057448a4065811a02d40a8869d02be08fc0aa81510d3a057c046823f00ca049434c8eef02ba100418b8057011e4b2c980415f9e46218c90a4151811a054414a886302be32fa14ac151050722dc00b823e82bf340c1458c0719f2103c7d28d111936057c1314151916e195c0a8808d016a1c8414a8065074905464838151034a027c0474151802e02340a8811b1c72015a0a8c40100ca0bfa046c151011a0a0c00b85fd01590a5684784a485070544141408d811a054671a85df1e46218c14b829502a20ecc452865682a3218c14a8e3901ea054214ac69d05290a5e7e4886306dd0a560c282231c710a4e50c83ef16b908b6214822d17b50a3614783e31ad10a0634e80c884ff3a040b3422381ea00ba056c0ad1a1d06e64488222815f00f402f8421011501461438050813f027c1fa80ae82970a1c23b40db8866048a057c109029608ac73c40ab95823e6406d87968093095c024825880570424064802b04fe04dc05781b9015500ae09b80af03720424015828284ff1a7445b8f61010a005a057c27f015e042486a40af826e02bc084818108f60934141427f84fe04dc8a9921484ff0424064818501571a742ea88b723c2189a000c0ab00010386070800082330464000427589120002139c487000109c6140800084df3d64000426d8826000204dc09b0001024e049800084cf0c8400041bd837a0002132c3fb0001098e1e5800084bf10dc000423384660002129c3cd0001091e7418000848b399c0004243887e00020b6c16d000108e68188000846f107c000423599e20002118c3c7000108ae1ee800084530ee4000421f866e000210ec807000105260a48000842f1cfc000420f920a00020eec1dd000107fe115800083f70d6400041f98f0e00020f5c299000107961e1800083c722b400041dba0c600020ecc7c10001075e186800083ab1f8400041cd85f600020e4cfef0001071e4608000837742ac00041b78ca600020d6d213000106ae7ea800083433e1c000419fa1e600020cec81900010646820800083173efc000417b9f8200020b9cfd10001059e784800082b340540004151a03200020a7c7eb0001050e405800082771f3400041379e72000209ace7f000104be3618000825b116400041258b12000208dc5030001045e28880008223143c00041098a160002082c509000103f62b4800081eb154400040f38e2e0002074c56b0001039e2b6800081cb1c7400040e38e360002064c5950001031e2c98000818b163c00040c38b1a000205ac58b000102ce2a98000815b340c2028cf880eb102c6884063800200fc33e80e7071e3ce418685531ca1017636480be809f11240ed40138002154c1c381ab0002004c1c3825d073e1f1c0fc4013841e004a017c781000100ae0718000804b3adc0004021a076000200ed0490001004e00083870aa606ac04e8001002602cc716401381ea00741a88001070e154c0d680b104ba0e7c71e80f505460a84009845f06520c8c16e81af0cfe019418e8f1b0c0220242c8401d80020e1c12e8fd51f820e647ff80b10166099c01092c90b9e004c22f801d1e360cb416e82d880430e1c12e89f51e6d007600080f50aa6159c23f8538802f18b40158626802b0e5c6db8f76802301743f4400ba34616f2003c7cf00163cba000c00101ca005c13181a1002200540648173002e098c061801d0342005407e8703018a1d1408280070eaa21ec010401d8022495c00a401781ca00541e88017015a06ec1c0855517863acc8b382fe802f0054008811b00420f44168400d801a002c0174015803a00540088143002e0094006802f806e113a012c011028600542018025003a013c00b824d02760ce401780630d32))) (q (q (ReplayFast.packedGroup 6 0x4a408e81ef00fe2fd4138802280cf1c0c0108023000e076c082870303aa019c00a80850239022e06e8bf680ff008c03f80070e06076c21282310489021651c8bc517aa2a440ad8bca80ff001c38181c700b2008c00a870300fe12d40488349039204a203fc0230e0601fc045809080ff008c00a807f24ce1c0c0a6822107360eec042408b9d8a0322042c023002a0474381814d0d4e088431d92ed02ae00245e29085170501fe01181ab0416001c38192a70c76021403f8249011628e40028daf23a5022e1bf81eb11a502161a488e50115001e0118007010a0672045c37d076e0d8461785e50fa23a3c0a640858686008a03fd23b004501e638181d4800f1c0c03c807f054e05cc003809a80ff008c03c8015023a1c0c047807f029a1a9c1e086731e32040c868889f15ad01fe0118015011e072403c85fd00fe1004418820080ff01e42fe870300fe118c37a86a28103072405d83e1240501fe381817300f217f40118015023a01cc04781c91e3202ec0938bf703de0d2c31585d50bb63f9a03cc70301fa01e415380f504d2030a03cc703004601e43358015011e0a7434b8ecd1a261b840fa407981fa0054352827f0d4611a414c8e8104d2175429b81fd033e146c7a8806107c23a7a033d2570047008c10b827c808b06144a582a480771c145ea402397a61c445cd401982fa006200fc04b0191006600a8019010a012400f82cb059a2eba00fc01500922b341678aea80330064687809f01fa00ec004801f0e06012410e822c8033045c00c81250045006600c810900923d0c01882a28047006411f803b031a0064084802919f232fc6898d110b8e008a01dc03b0092005470b81d28077019c03c8045013e032407a80490032049401d406780ce03a4063406782ce0124022809f022e006431680671e52129c2368e09003201240ae808d02a9019e0248045003218b40c48117002a03fc04f83d9095e0ca469f91dd0b6216947b886c51c12019a03ccedf002a01240e94045813e01140644067822e00540248497028d0116042804900ce01e4022823e80f3045c092406780f2021400a80490656201468d86fb005900561a28015012100ee03d862d241a08fc0d2860304d9005604f8009002a0d1400c8117009205740148d13007633e42e6807b030632fc011806700d700c411f4023816a3d0c035832b02da344467082251a320ddc011407b820e005c02b403b84c604940a882a080730af450c4015807203f400a4039813e007c7f880ba802b01ec04f811501e6024400f8049002a01fc040803b007218b40148287032636bc04f811501e605fc1cb8f7706ba415a00ac07b013e04540798091009200540148f8302463ddc1ae835f0586492c0f4808b02fe01bc22b4123813e007c6d740158446005409a8115010a03cc0248ff11f6e195c6d9865b0246317463c820918b1048e11382c1024504d604f801f1fe236ba00ac09f022a03cc04880e308da16940428397047600540f090f51a7d01ee04f811501e60244071801f007a031410e8e37026a0f947d485a508da01ec042813f1ca63ddc1ad823b002a34fc14f8836827f4b140a080ba82470b3459a4115868a03f410e81991eee36cc1bf8eeb242903ce1a7818081d71c1452540e18e0a2f7205fc3e3164a0b140c340138b86004a05bd15302223c8a057c049009e33aa056c049023902ae088802e814b0564079866f0cea090a034c3331449000e2a78002809301a413a804924be01a413981dd150a2ecc5178395014a490c5cd40a580d209cc92f8a85014a00643aa875f1b7a20848d39139169a0304339839f0342387c38181f6809301a400c80ab010a189402440ab8596497c52b806904e60b2c1428aed014a1a14055806904e607740f940ab85960ae42a78305015649fc36786cd15ae4154454863d0f5d029604f8008809306140528347009102960348019010a1aaa04dc6a506f21204402406980d2012c04d80a5242a06041268074814b012c0648069013e02b40528181034a16c42d2860308ba00a41d840ad819220c409f814e814b027c02581850446252a034c09f00d20294056806b1c6a001c7a38254815b029402580af054a00f40568069013e007c04d83e7016e36ba057c0af01364852057cf41014902b605280690096026c05780bf04963bf405640bf834631b2057cc6d18ce10345f840ad814a01a41278f4104a10296034809f0096007c04d80a506e2048c12580ad01c231b2056c04b01360dc404f801f1b5e0a0414340a5814a06140d285b10b4a180c0568daf02a502b61d8803f0d4902967a188311e3101a604f804b045602bc03480eb032609bc8da803b19aa02b46ef8f43265a029418581b9017d02b602580ac81d7417402f8059027501a60918185032e01a43e740af813e012c00481c1008e3cbc0578197054a03ac6ef40af815e24ec08a8efb00e907060cc803d2369053607286a48137027c00f81c1029a026c0ae8263055200dc08342a99ce6024a0e0c14d013e1f3c00f9322829b0aa404d809f029a015c02f81c0855308fc04d81171f5501d668180751a1d026e1548037013e007c991820b01350aa6154812305e60a92154c09f003e4c8c20087cf0b4a3be40c2820b006e026a151c1090012060c03340238bd6184473180228543340c095c12b1a210a5e2d08f048373) (ReplayFast.packedGroup 6 0x220a026c265046e0342022ca4b17ba078c11b870305e22e4a008c217002100ae07e802b04c1007607e80c7019203d4009401183360eac00e843b00222484002809d057210e200ec0fd000a0074026812f008a2f740e292bb1725013607e801d000a012402289e500e6153c0e28b9305e20ccc5ee82ad09da06b2022c0050092071415c804320520472021c005013a2cfa00ec161058a01244d090291612007400282bb09810106058802721ba001201ec073051e06fc67c4033800a01244628c0719d64b9402c824d0099000e170865b002a04a4019803d01ee000c051804123561c0c01180a90c8230f44658adb1db60c02020c2e103be09aa001c54f1c061d7c410837505c21b9c001826b0e0a2f740f282bd16b900f651e80338d6e03ec170865b002a242200ec2b915f5006e31280048027012c28d4005800a19cc00d8113000a006c12e83e10092047400e8269019a034c019830f002600f434e8ac700cd00f6002801d0ce603f415a80c68027001405980128067001406980cd00360f84024811d003a19cc3528f2d016a193c019801304d2001402481390706019a019c00504ba0124043920906a202ba00dc049023a007427680050ce600cc0a680410182035401e832f003601b404781050012014428b401b80362ad201ec01b0176485400e8049000a19cc019814d008202bc069826925f612d418582fd0d41006e002804101a603343398033029a0124021801b0896050c25a8049023a112406f401b808602cc0028041019a03543398033029a012408e801d12823a1c9739169053a00f45db801b09d1010e05980050082034c06686730066053402485c306a101060028673003a01242348041084a023a020c005003a386402482690ce611a41e780fd08d6111c019814d023a3c648b480bb0172010c0a4803d80ca00f41ed40338066033a01ec10510fd00ce07280050ce61a8c00e807d00650076027801d0082012400280c9008a3cb401483f907ea489c01e401d8092047402080050ce6013c0a680c9008a007412e8f2d00520fe41fa803d23d612d4043920905ca0d44752401d803a012408e80fd000a19cc027814d008a36bc0d68c4d017e0fd400482f509e62b7415f8b24809f0014339804f039203941f086a304fe01f405d85d50c56109c90a404f800a19cc07e804901921a74027801d01763b6c12e814f00b601240d6812706dd013e02480c90d3a0014030804f1f22033a030c01d0092010407e80c90d3a047438180050ce606b412383d71de6231202dcac706a100f6002867301fa01243508185023a06b401e8e36808b00143398049054a11a4218808e8083386400240118152072c43540058022070c0cf80e5073603d41dd865b000a345a008c05b008a018433781c301ca0dfc03880850d06024400887bf03920204020809280230214038801100b601140e181c901ca0184337868304d2012408e82870102049c99182130116086c6a18612812303947cd85db1fc1021602d81c301ca1a9c327807104d201840088085053a02dc1f582211e3102160308463008a016c0e180e50d4e07441bf801104f23c62038c1db0385019e03881e680c3070c03080e5029a076c211824280c3019c030804500b603f4064862b0052176c143822921bd019e03080450092047402d80111d9a019c315864f1a26021440684cf09aa024468d80b5055e0bfa048c0730dc230b2042c04500c23bc4008810680c3016c008806100ae0a54134814d009204747d2827707b5018600880fd030a01840d683e480c3482c0a74045802203f42d2866b010a018404883fd00ce06b40224091854a094c03340858cd6169400892190c362a041fb920b07d609a4152406181fa17ec2fe846508d23a7c29b920b00c23cbc03380da80fb19ac07283170d45016e55281c90176004490a403381fa07c42ea80331f363812008c049241e023c02d807d01360024042842508d200443358245088e0474052806d01224acc75980c30266293a061c38709da293c0048049023a04f42b180c30012158c0da87650ea605d40bc80ef009e406c78383288187047419782da81230124048409b8092483c0478085084a03f479380e5018d02160248085011e0fe49138091a41e394a042c049241e04ea02dc04923d6023c02d82e5010e0fd41338105124d01f6082924080872edc021814480b3110c0444027810601f4013403781660e1c0d78856801f003c01b825e80a34c1c85c4047911e0f1201ec03d008e21fc0b1403f8012012408e809b011e0fb422980c3007e146c1b8824b037a016490b802f1d021a5c028403f81ea021401f8024810b0fb406180490136023c048823f0092228404240918186026c0108049001a463c04840c387da026c024803d231e0a6c1f3846d1a32130c044805b197d026e04d828b0255026e1f6810681230fb4046cf25047d0216125814a80e30854038815e80ff03e44f1406780960a4201dc34315ad008e033800717a6008c01d812d21923f6201dc00700762f4a033c00717a61a54688400780461c0c03f800700ce02140a68215053e1a9c00a811d113e434490a408580fe0bfa033c023000e053438186a700fe2b5c042806706860962042c34304ad019e2f0823d072e384c7464007800e189456b80070046019c381839b0776005406580e7039a)) (q (ReplayFast.packedGroup 6 0x43818015016608e200ac00100460054082804b023a01cc00b80071c72301c67c88a1051e312c0548a3c802f0054082804b00021c0c01280b30046005c46288a10085005e00a8105009604740398007000204947268e431a262fdc613868f005500560008703046a0004381802d002e0054119402d80021c0c00381670166008c01681851c723eac68981a701521904005402d80021c0c0b38023016601d41ff8007160e027c90b8153023a02a41468a3c800f01e40004003800e000a015c00700fd005e00380168053001c06b4027800e129200cc007039d00560038030802703f40874011800e2a7a007c007171d002e0038a48800b001c00a89e301c607945b6924307221d546de90f7035100060038001016603d40058015023a000c002800f002228948c882cd13fd004600080b30016001400781e51c3249c451c844117aa450c548400f800a003c0058001016603d400a811d057a0a4a007c0010166003c05d8daf1895003e00380010016001405980f5002a0474001800f01b2124401c400f8c820b3456b4005800e002c00080b301ea005408e800317a629245c7849d166a036448880048017001c00080f50166002c5ed8a49175e0ae416292bb16da2cd46f08b8e801708bc1678001016649c45174001800e003c000800b17a6110415e82cd00763cdc5ab400b800e00040078015001602a4008802f0222312c0938c9b24e201fa008c00f002a047400580a9000201cc01f8c4a8017001c0008a49001e005408e86410022075c01781111a2606440018657116e3f1c51280d90dbe16ac488800a8023001c0008a490c82346c0148d12801f001c000800f14920b3c517400f800e003c24982b9000e0b2c167802d16da0274029400f800e08bc5e9400d800e2a7c5ed8a4902b62fb2000c0010156003c003802b00020034044805f231e00bc013823f00de11a2007c02b023a000409b800908a601cc60480270085000607e80c50002075c0fc802b001e062c0a18385052e010a007c00703f200ac021800f231e395c008806b10a100060098009005604740128001152604cc65f887f008207b401b81d911fa2d72000c00717b606c40658000802703f400c801301890066017802500320024015811d008a00f40248001800e1c8400082cf15090006003800100a501260038bed175e2a7c10f82f1171d00f6004802f004a0064015811d008a1bac01e404581960f246d98a7a803313b40048045009204cc02680bd035605ec65f8019180d013600480490266158c0268de50d96013c003872110262112027c0071766204c252404d800e1f143e48dc10ed63dfc87b8baf17360d4c825404980560472022c02b023a158c239813310ee3afc3b187650cba1cdc26383ed053210f49584043800e01ea020c0b31d41006600c8062807b001c0ff4033802a1142002c0050201003e006800e805b0014575402b802a077200dc0070059004602f9216800f03f400380ad002204bc039803c802300ac07e801100362e7c10b8bb3015a001c05980c70e060314002800900260f245bc8385029208dc19f82d70316042c5428ec100820252015c0fd000e02cc0eb80c7009207e401580c105fe003c044805f011900ae0568073000e01246038c81001e463a003c011003601244e18011003628bc07e8011003600140248007019206b43818043038a0cfc05d80f1188a31340b4816f017e05c461f804517de020c72840078022006c019827b009200cc022802b000e049c0548c4a80570124008801b0056010a022c01100360124021800508322c5405380ec808704a4120865b042100ce07e84ed0a9e004400d821701ea04bc08d80c700e60024381803316f20ab407b82eb0ea21d8c0ba8545021900ce07e80f5018e1c0c00d8011005700140e281b31629006e0fd8004802303f40088049003603d409780c7015a01cc01e802b006600a451c88c5007f2284603403381fa001419f8119035900ae07e801b025e02b4039803d035a046c01f801100d200cc07e81ad025e00ac681403381fa006c09780ad00e600f407a80c7002200a40198a38807b03f409781ad023600fc07a80c70092009c01e811f0932010c11f8c050d36463c2344043809211840b282fe807b012442b814317524b9408387cf00ad009e07e849509460a0a00dc049023a03f4024801b2152009c32d8045018a075c039803d003601140eb8073004e196c854804310ae050c03b81d700924b946064043804e196c0088042808b0044013865b0166010e02e8d16807b0a5c03b8c0c804f004410b802701fa1c0c0c781ca804f006c8548011004e27c454980b3070a075c0c580a1007a2a42013c2d7000a0cfc00d8011042e009c1c2814923be010c02282b916e1011616b8005067e0124103816b107e3a52021c005042e004401383850316028400d80b303ae0b5c19f8ec105722d7401e8b56804f0b5c19f8a4b1d82220a00dc011042e0eac0028009008a006c0ca8a4b13e2009c15c8a250576286200dc0fd008a002405980c7018a1c0c009801b004e034415c8042804f0bc422a401b81fa02cc06283850316006c04c8097231a0bfa00dc005067e0524085801b0166009c2e1820d04ad010600d80410009011610b8011008a13140988009000a013451e826502410136384820505be1b2c0268a250e96) (q (ReplayFast.packedGroup 3 0xc00580390152312c0db8d750021002e6a1800e8013005400480070002003400880eb002a002427980010052002c0ad86cb060e0dec5c980470d6200cc48c4011800e038400040058002047400980050045002e099856304320d4c1014005802a00240f281bb0d96002c00380010e0600140548003002200645398a7b23a60acc35882cd14ca0a2452b4011802a0024003856302660af45ae837b0405002e0038a19147a096c4f84005801600140084013823a001c976820f026213b40018013001600ac007817706fa0cbc830401380021c0c3e98015003a06ec00983bf19c238742fb805507e21e743bc8034802b) (ReplayFast.packedGroup 1 0x21c0c00f80010e06008400180010e06006c70b80268007000408e80070e0600140048e190046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29007 : (runProg 6 (evenMask 217) (s29007,get4 s29007 0) p29007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h40 h60 h62 h80 h88 h91 h102 h103 h104 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have good : Claims4 f s29007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z958 u27 27),Z5087,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1815,(R (R Z6780 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2612 113)⟩,⟨⟨Z182,Z4200,Z182,Z182⟩,⟨Z1141,Z5263,Z1141,Z1141⟩,⟨Z2133,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z2133,Z2133⟩,(R u103 Z2833 103)⟩,⟨⟨Z480,Z4536,Z480,Z480⟩,⟨Z1352,(R Z5434 u102 102),Z1352,Z1352⟩,⟨Z2260,(R (R Z7452 u16 16) u80 80),Z2260,Z2260⟩,(R Z3263 u125 125)⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨(R u93 Z1529 93),(R Z5621 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2458 u16 16),(R (R Z7772 u40 40) u104 104),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z996 24),Z5122,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1848,(R (R Z6848 u40 40) u104 104),Z1848,Z1848⟩,Z2667⟩,⟨⟨Z247,Z4254,Z247,Z247⟩,⟨(R Z1195 u88 88),Z5309,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2176,(R (R Z7197 u16 16) u80 80),Z2176,Z2176⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z504,(R Z4599 u102 102),Z504,Z504⟩,⟨(R u91 Z1406 91),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u45 Z2297 45),(R (R Z7473 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4963 u60 60) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5737,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2502 49),(R (R Z7812 u40 40) u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z5179,Z1019,Z1019⟩,⟨(R u45 Z1880 45),(R (R Z6932 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u62 Z2748 62)⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5345,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2205,(R (R Z7300 u16 16) u80 80),Z2205,Z2205⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z543,Z4679,Z543,Z543⟩,⟨(R u91 Z1442 91),Z5532,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7552,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3393⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5008,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5796 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2520 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4147,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z5216,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2021 103),(R (R Z6993 u40 40) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2802⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4419,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1307,Z5404,Z1307,Z1307⟩,⟨Z2236,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),Z2236,Z2236⟩,(R u62 Z3169 62)⟩,⟨⟨Z568,(R (R Z4726 u60 60) u124 124),Z568,Z568⟩,⟨(R u93 Z1489 93),Z5572,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),(R (R Z7711 u40 40) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3460⟩,⟨⟨Z908,(R (R Z5048 u60 60) u124 124),Z908,Z908⟩,⟨Z1753,(R (R Z5854 u60 60) u124 124),Z1753,Z1753⟩,(R u113 Z2555 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3852,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z968,(R Z5093 u102 102),Z968,Z968⟩,⟨Z1822,(R (R Z6786 u16 16) u80 80),Z1822,Z1822⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z189 u72 72),(R Z4219 u102 102),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1145 u88 88),(R (R Z5274 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2152,(R (R Z7081 u16 16) u80 80),Z2152,Z2152⟩,(R u24 Z2844 24)⟩,⟨⟨Z489,(R (R Z4543 u60 60) u124 124),Z489,Z489⟩,⟨Z1356,(R (R Z5440 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2273,(R (R Z7458 u16 16) u80 80),Z2273,Z2273⟩,(R u62 Z3268 62)⟩,⟨⟨Z606,(R (R Z4934 u60 60) u124 124),Z606,Z606⟩,⟨Z1553,Z5638,Z1553,Z1553⟩,⟨Z2467,Z7781,Z2467,Z2467⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1000 24),(R Z5139 u102 102),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1858,(R (R Z6858 u40 40) u104 104),Z1858,Z1858⟩,(R Z2676 u124 124)⟩,⟨⟨(R u8 Z262 8),(R (R Z4301 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1199 u88 88),(R Z5318 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2182,Z7224,Z2182,Z2182⟩,(R u49 Z2895 49)⟩,⟨⟨Z508,(R (R (R Z4612 u60 60) u102 102) u124 124),Z508,Z508⟩,⟨(R u91 Z1410 91),Z5494,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2306 45),(R (R Z7480 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4973,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1595 93),Z5743,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2508 113),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4110 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,(R (R Z5187 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1931,(R (R Z6937 u16 16) u80 80),Z1931,Z1931⟩,(R u62 Z2754 62)⟩,⟨⟨Z340,(R (R Z4358 u60 60) u124 124),Z340,Z340⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5368,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2212,(R (R Z7345 u40 40) u104 104),Z2212,Z2212⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z547,Z4692,Z547,Z547⟩,⟨Z1450,Z5537,Z1450,Z1450⟩,⟨(R u45 Z2336 45),(R (R Z7589 u40 40) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3413⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5018 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5803 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2526 49),Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4162,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5224,Z1095,Z1095⟩,⟨(R (R u103 Z2026 103) u104 104),Z7002,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2817⟩,⟨⟨(R u65 Z440 65),Z4442,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R (R Z5409 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2240,(R (R Z7422 u16 16) u80 80),Z2240,Z2240⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z575,Z4906,Z575,Z575⟩,⟨Z1500,Z5577,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7741 u40 40) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3465⟩,⟨⟨Z923,Z5059,Z923,Z923⟩,⟨Z1762,(R (R Z5863 u60 60) u124 124),Z1762,Z1762⟩,Z2575,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z5101,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1832,Z6799,Z1832,Z1832⟩,(R Z2650 u60 60)⟩,⟨⟨(R Z193 u72 72),Z4231,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u24 Z1151 24),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2159,(R (R Z7173 u16 16) u80 80),Z2159,Z2159⟩,(R u24 Z2853 24)⟩,⟨⟨Z496,Z4552,Z496,Z496⟩,⟨(R u91 Z1388 91),Z5459,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2281,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z2281,Z2281⟩,(R u62 Z3279 62)⟩,⟨⟨(R Z613 u80 80),Z4948,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1567 29),Z5649,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),(R (R Z7800 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,Z5147,Z1004,Z1004⟩,⟨(R Z1865 u104 104),Z6863,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u49 Z2682 49)⟩,⟨⟨Z281,Z4310,Z281,Z281⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5324 u60 60) u124 124),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2186,(R (R Z7269 u40 40) u104 104),Z2186,Z2186⟩,Z2946⟩,⟨⟨Z512,Z4658,Z512,Z512⟩,⟨Z1424,Z5499,Z1424,Z1424⟩,⟨(R u109 Z2315 109),Z7495,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3325⟩,⟨⟨Z724,Z4980,Z724,Z724⟩,⟨Z1639,Z5749,Z1639,Z1639⟩,(R u113 Z2512 113),Z3674⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4119,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1037 u88 88),Z5197,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1946 u40 40),(R (R Z6941 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R (R Z2781 u102 102) u126 126)⟩,⟨⟨(R u103 Z344 103),Z4368,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1254,(R (R Z5379 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2219,(R (R Z7398 u16 16) u80 80),Z2219,Z2219⟩,(R Z3020 u60 60)⟩,⟨⟨(R u91 Z554 91),(R (R Z4699 u60 60) u124 124),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1465 u124 124),(R (R Z5548 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2356 109),Z7612,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1712,Z1712⟩,(R u49 Z2531 49),Z3739⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4176,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1114,Z5231,Z1114,Z1114⟩,⟨Z2083,(R (R Z7011 u40 40) u104 104),Z2083,Z2083⟩,Z2822⟩,⟨⟨Z460,(R (R Z4458 u60 60) u124 124),Z460,Z460⟩,⟨Z1330,(R Z5422 u102 102),Z1330,Z1330⟩,⟨Z2244,(R (R Z7439 u16 16) u80 80),Z2244,Z2244⟩,(R Z3237 u61 61)⟩,⟨⟨Z585,(R Z4912 u102 102),Z585,Z585⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5585 u60 60) u124 124),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2420 109),(R (R Z7745 u40 40) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3493⟩,⟨⟨Z929,(R (R Z5070 u60 60) u124 124),Z929,Z929⟩,⟨(R Z1788 u39 39),(R (R Z6723 u40 40) u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2587 49),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R (R Z5112 u60 60) u124 124),Z992,Z992⟩,⟨(R Z1839 u40 40),(R (R Z6831 u40 40) u104 104),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R Z2654 u60 60)⟩,⟨⟨(R u65 Z227 65),(R (R Z4243 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1158 24),Z5302,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2166,(R (R Z7193 u16 16) u80 80),Z2166,Z2166⟩,Z2868⟩,⟨⟨Z500,(R (R Z4580 u60 60) u124 124),Z500,Z500⟩,⟨(R u91 Z1396 91),(R (R Z5470 u60 60) u124 124),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R Z2291 u124 124),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3299⟩,⟨⟨(R Z617 u80 80),Z4955,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5721 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R (R Z7805 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1869 u104 104),Z6907,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2731 u125 125)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4328,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5335,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2192,Z7291,Z2192,Z2192⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z536 u27 27),(R (R Z4663 u60 60) u124 124),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R (R Z1437 u27 27) u60 60),Z5511,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7546,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3337⟩,⟨⟨(R Z750 u13 13),(R (R Z4988 u60 60) u124 124),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R Z1655 u80 80),(R (R Z5776 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2516 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4135,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),Z5208,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1950 u40 40),Z6954,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨(R u8 Z354 8),Z4407,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1286 93),(R Z5389 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,(R (R Z7406 u16 16) u80 80),Z2225,Z2225⟩,Z3042⟩,⟨⟨(R u91 Z558 91),(R (R Z4711 u60 60) u124 124),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5558 u102 102),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2382,(R (R Z7705 u40 40) u104 104),Z2382,Z2382⟩,Z3454⟩,⟨⟨Z894,(R (R Z5039 u60 60) u124 124),Z894,Z894⟩,⟨Z1730,(R (R Z5844 u60 60) u124 124),Z1730,Z1730⟩,(R u113 Z2551 113),Z3759⟩⟩,⟨⟨⟨Z175,Z4187,Z175,Z175⟩,⟨Z1131,Z5243,Z1131,Z1131⟩,⟨(R u109 Z2110 109),Z7028,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u103 Z2829 103)⟩,⟨⟨Z472,(R Z4519 u102 102),Z472,Z472⟩,⟨Z1345,Z5427,Z1345,Z1345⟩,⟨Z2251,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z2251,Z2251⟩,(R Z3258 u125 125)⟩,⟨⟨(R Z590 u16 16),Z4920,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5605 u60 60) u124 124),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2424 109),Z7749,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3506⟩,⟨⟨Z933,Z5081,Z933,Z933⟩,⟨(R u103 Z1798 103),Z6761,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2602 113),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3842,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z959,Z5088,Z959,Z959⟩,⟨Z1818,(R (R Z6782 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2613 113)⟩,⟨⟨Z183,Z4203,Z183,Z183⟩,⟨(R Z1142 u88 88),Z5264,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2136,(R (R Z7075 u16 16) u80 80),Z2136,Z2136⟩,Z2835⟩,⟨⟨Z483,Z4538,Z483,Z483⟩,⟨Z1353,Z5437,Z1353,Z1353⟩,⟨Z2269,(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),Z2269,Z2269⟩,Z3264⟩,⟨⟨Z600,(R Z4928 u102 102),Z600,Z600⟩,⟨(R u93 Z1531 93),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z7773 u40 40) u104 104),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z5123,Z997,Z997⟩,⟨Z1852,Z6849,Z1852,Z1852⟩,Z2670⟩,⟨⟨(R u8 Z249 8),Z4276,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1196 u88 88),(R (R Z5311 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2177,(R (R Z7199 u16 16) u80 80),Z2177,Z2177⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z505,(R Z4608 u102 102),Z505,Z505⟩,⟨(R u91 Z1407 91),Z5490,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 Z2299 45),(R (R Z7475 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4968,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5739,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u49 Z2505 49),Z7847,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5180 u60 60) u124 124),Z1023,Z1023⟩,⟨(R Z1894 u39 39),(R (R Z6933 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u62 Z2749 62)⟩,⟨⟨(R u8 Z302 8),Z4355,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u24 Z1214 24),Z5347,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2209,(R (R Z7301 u16 16) u80 80),Z2209,Z2209⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u91 Z544 91),(R (R Z4682 u60 60) u124 124),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1444 91),(R Z5533 u102 102),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2333 45),Z7556,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3395⟩,⟨⟨(R Z776 u77 77),(R (R Z5009 u60 60) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5798 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2521 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4151,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z5217,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2022 103),Z6994,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2808 u39 39)⟩,⟨⟨(R u1 Z408 1),Z4426,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,(R (R Z5405 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2237,(R (R Z7416 u16 16) u80 80),Z2237,Z2237⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨Z569,(R (R Z4727 u60 60) u124 124),Z569,Z569⟩,⟨(R u93 Z1490 93),Z5573,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z7718,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3462⟩,⟨⟨Z920,(R (R Z5051 u60 60) u124 124),Z920,Z920⟩,⟨(R Z1759 u102 102),(R (R Z5857 u60 60) u124 124),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2556 113),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z5096,Z969,Z969⟩,⟨Z1826,(R (R Z6787 u16 16) u80 80),Z1826,Z1826⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z190 u72 72),(R Z4220 u102 102),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1146,(R Z5278 u102 102),Z1146,Z1146⟩,⟨Z2156,(R (R Z7120 u40 40) u104 104),Z2156,Z2156⟩,(R u24 Z2847 24)⟩,⟨⟨Z491,(R (R Z4544 u60 60) u124 124),Z491,Z491⟩,⟨Z1357,Z5442,Z1357,Z1357⟩,⟨Z2275,(R (R Z7459 u16 16) u80 80),Z2275,Z2275⟩,Z3272⟩,⟨⟨Z607,Z4936,Z607,Z607⟩,⟨(R u29 Z1555 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,(R (R Z7797 u40 40) u104 104),Z2473,Z2473⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1001 24),Z5141,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1859,(R (R Z6859 u40 40) u104 104),Z1859,Z1859⟩,(R Z2678 u124 124)⟩,⟨⟨(R u8 Z263 8),(R (R Z4302 u60 60) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1200,Z5321,Z1200,Z1200⟩,⟨Z2183,(R (R Z7240 u40 40) u104 104),Z2183,Z2183⟩,(R u113 Z2921 113)⟩,⟨⟨Z509,(R Z4619 u102 102),Z509,Z509⟩,⟨(R u91 Z1411 91),Z5495,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7487 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3317⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4975,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1606,(R (R Z5744 u60 60) u124 124),Z1606,Z1606⟩,(R u113 Z2509 113),Z3668⟩⟩,⟨⟨⟨Z87,(R (R Z4111 u60 60) u124 124),Z87,Z87⟩,⟨Z1031,(R (R Z5191 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1934,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z1934,Z1934⟩,Z2757⟩,⟨⟨(R u103 Z341 103),(R (R Z4359 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5369,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2213,(R (R Z7354 u40 40) u104 104),Z2213,Z2213⟩,Z2999⟩,⟨⟨(R u91 Z548 91),Z4694,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1451,Z5538,Z1451,Z1451⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7590,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5022 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2527 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4163,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1107 24),(R Z5226 u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z7003,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u65 Z447 65),Z4446,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,(R (R Z5412 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2241,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z2241,Z2241⟩,Z3211⟩,⟨⟨Z579,Z4907,Z579,Z579⟩,⟨(R u29 Z1501 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),(R (R Z7742 u40 40) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3467⟩,⟨⟨Z924,Z5060,Z924,Z924⟩,⟨(R Z1763 u102 102),(R (R Z5867 u60 60) u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u49 Z2577 49),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z5108,Z985,Z985⟩,⟨Z1833,Z6801,Z1833,Z1833⟩,Z2651⟩,⟨⟨(R u1 Z195 1),Z4234,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1152 24),(R (R Z5295 u60 60) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2161,(R (R Z7188 u16 16) u80 80),Z2161,Z2161⟩,(R u24 Z2855 24)⟩,⟨⟨Z497,Z4567,Z497,Z497⟩,⟨(R u91 Z1391 91),Z5460,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2283,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z2283,Z2283⟩,(R u62 Z3280 62)⟩,⟨⟨(R Z614 u80 80),(R (R Z4949 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7802 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4051,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,(R (R Z5154 u60 60) u124 124),Z1005,Z1005⟩,⟨(R Z1866 u104 104),Z6869,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2708 113)⟩,⟨⟨Z290,Z4314,Z290,Z290⟩,⟨(R u24 Z1205 24),Z5329,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2187,Z7275,Z2187,Z2187⟩,(R u62 Z2953 62)⟩,⟨⟨Z519,Z4659,Z519,Z519⟩,⟨Z1425,(R (R Z5500 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z7500,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3327⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4982 u102 102),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1645,(R (R Z5751 u60 60) u124 124),Z1645,Z1645⟩,(R u113 Z2513 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1038 u88 88),Z5202,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1947 u40 40),(R (R Z6943 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R Z2782 u126 126)⟩,⟨⟨(R u103 Z345 103),Z4378,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1260 29),(R Z5384 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2220,(R (R Z7400 u16 16) u80 80),Z2220,Z2220⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨(R u91 Z555 91),(R (R Z4700 u60 60) u124 124),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1468 29),(R Z5552 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),Z7622,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5028 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R (R (R Z5811 u60 60) u102 102) u124 124),Z1723,Z1723⟩,(R u49 Z2532 49),Z3741⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4178 u60 60) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1120,(R (R Z5232 u60 60) u124 124),Z1120,Z1120⟩,⟨(R u45 Z2084 45),(R (R Z7013 u40 40) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u103 Z2823 103)⟩,⟨⟨Z465,(R (R Z4459 u60 60) u124 124),Z465,Z465⟩,⟨Z1335,Z5424,Z1335,Z1335⟩,⟨Z2246,(R (R Z7441 u16 16) u80 80),Z2246,Z2246⟩,Z3242⟩,⟨⟨(R Z586 u16 16),Z4916,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5599 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),(R (R Z7746 u40 40) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3495⟩,⟨⟨Z930,Z5072,Z930,Z930⟩,⟨(R Z1791 u39 39),Z6724,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u49 Z2588 49),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,Z5114,Z993,Z993⟩,⟨(R Z1840 u40 40),Z6834,(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z2660⟩,⟨⟨(R u65 Z232 65),(R (R Z4244 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,(R (R Z5304 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2171,(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),Z2171,Z2171⟩,Z2871⟩,⟨⟨Z501,Z4587,Z501,Z501⟩,⟨(R u91 Z1401 91),(R Z5474 u102 102),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R Z2292 u124 124),(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3300⟩,⟨⟨Z671,(R Z4957 u102 102),Z671,Z671⟩,⟨(R u93 Z1582 93),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),(R (R Z7808 u40 40) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,Z5173,Z1009,Z1009⟩,⟨(R Z1870 u104 104),Z6910,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2734⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4335 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1210 24),Z5336,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2197,(R (R Z7296 u16 16) u80 80),Z2197,Z2197⟩,Z2982⟩,⟨⟨Z539,(R (R Z4664 u60 60) u124 124),Z539,Z539⟩,⟨(R Z1439 u60 60),Z5515,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2329,Z7547,Z2329,Z2329⟩,Z3339⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4990,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5780 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2517 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4138,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z5209,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2015 103),(R (R Z6984 u40 40) u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R Z2786 u102 102) u126 126)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4410 u60 60) u124 124),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1287 93),Z5399,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2229,(R (R Z7408 u16 16) u80 80),Z2229,Z2229⟩,(R u91 Z3043 91)⟩,⟨⟨Z560,(R (R Z4712 u60 60) u124 124),Z560,Z560⟩,⟨(R u93 Z1484 93),Z5566,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R (R Z7706 u40 40) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3455⟩,⟨⟨Z905,Z5043,Z905,Z905⟩,⟨Z1736,(R (R Z5847 u60 60) u124 124),Z1736,Z1736⟩,(R u113 Z2552 113),Z3760⟩⟩,⟨⟨⟨Z176,Z4194,Z176,Z176⟩,⟨Z1138,(R (R Z5244 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u109 Z2115 109),(R (R Z7045 u40 40) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u103 Z2830 103)⟩,⟨⟨Z475,Z4527,Z475,Z475⟩,⟨Z1346,(R (R Z5428 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2253,(R (R Z7446 u16 16) u80 80),Z2253,Z2253⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z591 u16 16),Z4922,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5607,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2435,(R (R Z7769 u40 40) u104 104),Z2435,Z2435⟩,Z3531⟩,⟨⟨Z934,Z5083,Z934,Z934⟩,⟨Z1800,(R (R Z6764 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2603 113),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3847,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z960 u27 27),Z5089,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1820,(R (R Z6784 u16 16) u80 80),Z1820,Z1820⟩,(R u113 Z2614 113)⟩,⟨⟨Z187,Z4210,Z187,Z187⟩,⟨(R Z1143 u88 88),(R (R Z5265 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2150,(R (R Z7078 u16 16) u80 80),Z2150,Z2150⟩,Z2840⟩,⟨⟨Z486,Z4539,Z486,Z486⟩,⟨Z1354,Z5438,Z1354,Z1354⟩,⟨Z2270,(R (R Z7454 u16 16) u80 80),Z2270,Z2270⟩,(R u62 Z3266 62)⟩,⟨⟨Z601,Z4931,Z601,Z601⟩,⟨(R u93 Z1532 93),Z5633,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R Z7775 u40 40) u104 104),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,(R (R Z5124 u60 60) u124 124),Z998,Z998⟩,⟨Z1853,(R (R Z6856 u40 40) u104 104),Z1853,Z1853⟩,Z2673⟩,⟨⟨Z256,Z4291,Z256,Z256⟩,⟨(R Z1197 u88 88),Z5313,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2178,(R (R Z7201 u16 16) u80 80),Z2178,Z2178⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z506,(R (R (R Z4610 u60 60) u102 102) u124 124),Z506,Z506⟩,⟨(R u91 Z1408 91),(R (R Z5491 u60 60) u124 124),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2302 45),(R (R Z7476 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3314 u126 126)⟩,⟨⟨Z714,(R Z4970 u102 102),Z714,Z714⟩,⟨(R u93 Z1593 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2506 113),Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4099,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,Z5182,Z1024,Z1024⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u62 Z2751 62)⟩,⟨⟨(R u8 Z305 8),Z4356,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5349 u60 60) u124 124),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2210,(R (R Z7304 u16 16) u80 80),Z2210,Z2210⟩,(R Z2996 u124 124)⟩,⟨⟨Z545,(R (R Z4683 u60 60) u124 124),Z545,Z545⟩,⟨(R u91 Z1445 91),Z5535,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2334 45),Z7558,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3401⟩,⟨⟨Z830,Z5014,Z830,Z830⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2522,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4153 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6995,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R Z2810 u39 39)⟩,⟨⟨(R Z429 u13 13),Z4431,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1316,Z5407,Z1316,Z1316⟩,⟨Z2238,(R (R Z7417 u16 16) u80 80),Z2238,Z2238⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z573,(R (R Z4728 u60 60) u124 124),Z573,Z573⟩,⟨(R u93 Z1493 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),(R (R Z7733 u40 40) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3463⟩,⟨⟨Z921,(R (R Z5055 u60 60) u124 124),Z921,Z921⟩,⟨(R Z1760 u102 102),Z5859,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2557 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3857,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z970 91),Z5098,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1827,(R (R Z6790 u16 16) u80 80),Z1827,Z1827⟩,Z2647⟩,⟨⟨Z191,Z4226,Z191,Z191⟩,⟨(R Z1147 u88 88),(R Z5279 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2157,(R (R Z7129 u40 40) u104 104),Z2157,Z2157⟩,(R u24 Z2849 24)⟩,⟨⟨Z492,Z4550,Z492,Z492⟩,⟨Z1358,(R Z5455 u102 102),Z1358,Z1358⟩,⟨Z2277,(R (R Z7460 u16 16) u80 80),Z2277,Z2277⟩,Z3274⟩,⟨⟨Z611,Z4939,Z611,Z611⟩,⟨(R u29 Z1556 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u104 104),(R (R Z7798 u40 40) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1002 24),Z5143,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1860,(R (R Z6860 u40 40) u104 104),Z1860,Z1860⟩,(R Z2679 u124 124)⟩,⟨⟨Z265,(R (R Z4303 u60 60) u124 124),Z265,Z265⟩,⟨(R u24 Z1202 24),Z5322,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2184,(R (R Z7249 u40 40) u104 104),Z2184,Z2184⟩,(R u113 Z2927 113)⟩,⟨⟨Z510,(R Z4620 u102 102),Z510,Z510⟩,⟨(R u91 Z1412 91),(R (R Z5496 u60 60) u124 124),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2313 109),Z7490,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4976 u60 60) u124 124),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u24 Z1624 24),Z5746,(R u24 Z1624 24),(R u24 Z1624 24)⟩,(R u113 Z2510 113),Z3671⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4112 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1035,Z5193,Z1035,Z1035⟩,⟨Z1943,(R (R Z6939 u16 16) u80 80),Z1943,Z1943⟩,Z2764⟩,⟨⟨(R u103 Z342 103),(R (R Z4360 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5370 u60 60) u124 124),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2214,(R (R Z7370 u40 40) u104 104),Z2214,Z2214⟩,Z3011⟩,⟨⟨(R u91 Z550 91),Z4696,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1453,(R (R Z5539 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u45 Z2338 45),(R (R Z7605 u40 40) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3430⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5023 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5806 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2528 49),Z3735⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,⟨(R u24 Z1108 24),Z5229,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7009 u40 40) u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2820⟩,⟨⟨(R Z455 u77 77),Z4447,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1327,(R (R Z5416 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2242,(R (R Z7437 u16 16) u80 80),Z2242,Z2242⟩,(R Z3234 u61 61)⟩,⟨⟨Z580,Z4908,Z580,Z580⟩,⟨(R u29 Z1502 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R (R Z7743 u40 40) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3488⟩,⟨⟨Z926,Z5067,Z926,Z926⟩,⟨Z1765,(R (R Z5870 u60 60) u124 124),Z1765,Z1765⟩,(R u49 Z2579 49),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5109,Z989,Z989⟩,⟨Z1834,(R (R Z6810 u40 40) u104 104),Z1834,Z1834⟩,(R Z2652 u60 60)⟩,⟨⟨(R u1 Z207 1),Z4238,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1154 24),Z5299,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2164,(R (R Z7191 u16 16) u80 80),Z2164,Z2164⟩,(R u24 Z2858 24)⟩,⟨⟨Z498,Z4575,Z498,Z498⟩,⟨(R u91 Z1394 91),(R (R Z5461 u60 60) u124 124),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2286,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z2286,Z2286⟩,Z3284⟩,⟨⟨Z615,Z4952,Z615,Z615⟩,⟨(R u29 Z1569 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7803 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4052,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),(R Z5158 u102 102),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1867 u104 104),(R (R Z6886 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z294 u72 72),Z4318,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1206 24),Z5330,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2188,Z7284,Z2188,Z2188⟩,(R u62 Z2964 62)⟩,⟨⟨Z525,(R (R Z4661 u60 60) u124 124),Z525,Z525⟩,⟨Z1427,(R (R Z5503 u60 60) u124 124),Z1427,Z1427⟩,⟨(R u109 Z2319 109),Z7516,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3331⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4986,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5758 u60 60) u102 102) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2514 113),Z3677⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1039,Z5204,Z1039,Z1039⟩,⟨(R Z1948 u40 40),(R (R Z6945 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z2783 u102 102)⟩,⟨⟨(R u103 Z346 103),Z4380,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1278 u27 27),(R Z5385 u102 102),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2223,(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),Z2223,Z2223⟩,Z3037⟩,⟨⟨Z556,Z4706,Z556,Z556⟩,⟨(R u29 Z1473 29),(R Z5553 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),(R (R Z7689 u40 40) u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5036,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1725,(R (R (R Z5815 u60 60) u102 102) u124 124),Z1725,Z1725⟩,(R u113 Z2549 113),Z3756⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4179 u60 60) u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1127,Z5236,Z1127,Z1127⟩,⟨(R u45 Z2095 45),Z7016,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u103 Z2827 103)⟩,⟨⟨Z469,(R (R Z4460 u60 60) u124 124),Z469,Z469⟩,⟨Z1336,Z5425,Z1336,Z1336⟩,⟨Z2247,(R (R Z7443 u16 16) u80 80),Z2247,Z2247⟩,Z3244⟩,⟨⟨(R Z587 u16 16),Z4917,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5601,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7747 u40 40) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3498⟩,⟨⟨Z931,Z5075,Z931,Z931⟩,⟨(R u103 Z1796 103),(R (R Z6749 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u49 Z2590 49),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z994 24),Z5116,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1846,(R (R Z6840 u40 40) u104 104),Z1846,Z1846⟩,Z2661⟩,⟨⟨(R u65 Z233 65),Z4250,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,Z5306,Z1187,Z1187⟩,⟨Z2174,(R (R Z7195 u16 16) u80 80),Z2174,Z2174⟩,Z2877⟩,⟨⟨Z502,(R Z4594 u102 102),Z502,Z502⟩,⟨(R u91 Z1402 91),(R Z5475 u102 102),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R Z2293 u124 124),(R (R Z7468 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3310⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4960,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1583 93),(R Z5724 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2497 49),(R (R Z7809 u40 40) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,(R (R Z5175 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1871,Z6914,Z1871,Z1871⟩,(R u62 Z2742 62)⟩,⟨⟨(R Z298 u102 102),(R Z4336 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5337 u60 60) u124 124),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2198,(R (R Z7298 u16 16) u80 80),Z2198,Z2198⟩,Z2992⟩,⟨⟨(R u91 Z541 91),Z4670,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1440 91),Z5517,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2330 45),Z7549,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3340⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5005,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5783 u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2518 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z5211,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2016 103),Z6987,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2787⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4411 u60 60) u124 124),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z5400 u60 60) u124 124),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2230,(R (R Z7410 u16 16) u80 80),Z2230,Z2230⟩,(R u91 Z3044 91)⟩,⟨⟨Z565,Z4719,Z565,Z565⟩,⟨(R u93 Z1485 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),(R (R Z7707 u40 40) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3456⟩,⟨⟨Z906,(R (R Z5044 u60 60) u124 124),Z906,Z906⟩,⟨Z1737,(R (R Z5851 u60 60) u124 124),Z1737,Z1737⟩,(R u113 Z2553 113),Z3761⟩⟩,⟨⟨⟨Z177,Z4195,Z177,Z177⟩,⟨Z1139,Z5246,Z1139,Z1139⟩,⟨(R u109 Z2116 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2831⟩,⟨⟨Z476,Z4531,Z476,Z476⟩,⟨Z1347,Z5430,Z1347,Z1347⟩,⟨Z2255,(R (R Z7447 u16 16) u80 80),Z2255,Z2255⟩,(R Z3260 u125 125)⟩,⟨⟨Z593,Z4923,Z593,Z593⟩,⟨(R u93 Z1527 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u40 40),(R (R Z7770 u40 40) u104 104),(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3553⟩,⟨⟨Z955,Z5084,Z955,Z955⟩,⟨(R u103 Z1808 103),(R (R Z6771 u40 40) u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2604 113),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3850,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),Z5091,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1821,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z1821,Z1821⟩,(R u113 Z2615 113)⟩,⟨⟨(R Z188 u72 72),Z4215,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1144 u88 88),Z5267,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2151,(R (R Z7079 u16 16) u80 80),Z2151,Z2151⟩,Z2841⟩,⟨⟨Z488,(R (R Z4542 u60 60) u124 124),Z488,Z488⟩,⟨Z1355,Z5439,Z1355,Z1355⟩,⟨Z2272,(R (R Z7455 u16 16) u80 80),Z2272,Z2272⟩,(R u62 Z3267 62)⟩,⟨⟨Z605,Z4933,Z605,Z605⟩,⟨(R u93 Z1534 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2461 u16 16) u40 40),Z7776,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,Z5126,Z999,Z999⟩,⟨Z1854,(R (R Z6857 u40 40) u104 104),Z1854,Z1854⟩,(R Z2675 u124 124)⟩,⟨⟨(R u8 Z261 8),Z4298,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1198 u88 88),Z5316,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2180,Z7212,Z2180,Z2180⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z507,(R (R (R Z4611 u60 60) u102 102) u124 124),Z507,Z507⟩,⟨(R u91 Z1409 91),Z5493,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2303 45),(R (R Z7478 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4972,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1594 93),Z5742,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2507 113),Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4106,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z5184 u60 60) u124 124),Z1025,Z1025⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6936 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u62 Z2752 62)⟩,⟨⟨(R u8 Z308 8),(R (R Z4357 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u24 Z1216 24),Z5363,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2211,(R (R Z7305 u16 16) u80 80),Z2211,Z2211⟩,(R Z2997 u126 126)⟩,⟨⟨(R u91 Z546 91),Z4691,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1447 91),Z5536,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7582,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3412⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5016,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5801 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2525 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4155 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,Z5221,Z1091,Z1091⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7001 u40 40) u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u65 Z434 65),(R Z4433 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z5408,Z1321,Z1321⟩,⟨Z2239,(R (R Z7419 u16 16) u80 80),Z2239,Z2239⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z574,Z4904,Z574,Z574⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5576,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2409 109),Z7734,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3464⟩,⟨⟨Z922,Z5058,Z922,Z922⟩,⟨(R Z1761 u102 102),(R (R Z5861 u60 60) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2558 113),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),(R (R Z5099 u60 60) u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1828,(R (R Z6792 u16 16) u80 80),Z1828,Z1828⟩,(R Z2649 u60 60)⟩,⟨⟨(R Z192 u72 72),Z4227,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1148,(R Z5281 u102 102),Z1148,Z1148⟩,⟨Z2158,(R (R Z7145 u40 40) u104 104),Z2158,Z2158⟩,Z2851⟩,⟨⟨Z495,Z4551,Z495,Z495⟩,⟨Z1359,Z5458,Z1359,Z1359⟩,⟨Z2279,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z2279,Z2279⟩,(R u62 Z3278 62)⟩,⟨⟨(R Z612 u80 80),Z4947,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7799 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3963 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R (R Z5145 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1864,(R (R Z6862 u40 40) u104 104),Z1864,Z1864⟩,(R Z2680 u124 124)⟩,⟨⟨Z267,(R (R Z4304 u60 60) u124 124),Z267,Z267⟩,⟨(R u24 Z1203 24),Z5323,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2185,Z7254,Z2185,Z2185⟩,(R u113 Z2934 113)⟩,⟨⟨Z511,Z4651,Z511,Z511⟩,⟨Z1413,Z5498,Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z7494,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3323⟩,⟨⟨(R Z722 u77 77),Z4978,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1629 u16 16),(R (R Z5747 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2511 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4118,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1036 u88 88),Z5194,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1945 u40 40),(R (R Z6940 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2773⟩,⟨⟨Z343,Z4367,Z343,Z343⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5377,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2217,(R (R Z7374 u40 40) u104 104),Z2217,Z2217⟩,Z3016⟩,⟨⟨Z551,(R (R Z4698 u60 60) u124 124),Z551,Z551⟩,⟨Z1456,Z5541,Z1456,Z1456⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7609 u40 40) u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5025 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2529 49),Z3737⟩⟩,⟨⟨⟨Z150,Z4175,Z150,Z150⟩,⟨(R u24 Z1111 24),Z5230,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2029 103),(R (R Z7010 u40 40) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2821 103)⟩,⟨⟨Z459,(R (R Z4457 u60 60) u124 124),Z459,Z459⟩,⟨Z1328,Z5420,Z1328,Z1328⟩,⟨Z2243,(R (R Z7438 u16 16) u80 80),Z2243,Z2243⟩,(R Z3235 u61 61)⟩,⟨⟨Z581,Z4910,Z581,Z581⟩,⟨(R u29 Z1503 29),Z5583,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7744 u40 40) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3489⟩,⟨⟨Z927,Z5069,Z927,Z927⟩,⟨Z1785,(R (R Z6716 u16 16) u80 80),Z1785,Z1785⟩,(R u49 Z2586 49),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z990 24),Z5111,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1838,Z6811,Z1838,Z1838⟩,(R Z2653 u60 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z4242 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1155 24),(R (R Z5300 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2165,(R (R Z7192 u16 16) u80 80),Z2165,Z2165⟩,Z2867⟩,⟨⟨Z499,(R (R Z4579 u60 60) u124 124),Z499,Z499⟩,⟨(R u91 Z1395 91),Z5463,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R Z2289 u124 124),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3298⟩,⟨⟨(R Z616 u80 80),Z4953,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5718 u102 102),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7804 u40 40) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),(R Z5160 u102 102),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1868,(R (R Z6902 u16 16) u80 80),Z1868,Z1868⟩,(R u113 Z2714 113)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4326,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5334,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2189,Z7290,Z2189,Z2189⟩,(R u62 Z2965 62)⟩,⟨⟨Z530,(R (R Z4662 u60 60) u124 124),Z530,Z530⟩,⟨Z1430,(R (R Z5507 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u109 Z2322 109),Z7517,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3333⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4987,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1654 u88 88),(R (R Z5771 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2515 113),Z3697⟩⟩,⟨⟨⟨Z113,Z4131,Z113,Z113⟩,⟨(R Z1040 u88 88),(R (R Z5205 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1949,Z6952,Z1949,Z1949⟩,(R (R Z2784 u102 102) u126 126)⟩,⟨⟨(R Z347 u72 72),Z4393,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R (R Z5387 u60 60) u102 102) u124 124),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2224,(R (R Z7405 u16 16) u80 80),Z2224,Z2224⟩,(R u91 Z3038 91)⟩,⟨⟨(R u91 Z557 91),(R (R Z4710 u60 60) u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1477 29),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z7697 u40 40) u104 104),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3452⟩,⟨⟨Z883,Z5037,Z883,Z883⟩,⟨Z1729,(R (R Z5840 u60 60) u124 124),Z1729,Z1729⟩,(R u113 Z2550 113),Z3758⟩⟩,⟨⟨⟨Z165,(R (R Z4180 u60 60) u124 124),Z165,Z165⟩,⟨Z1128,(R Z5238 u102 102),Z1128,Z1128⟩,⟨Z2107,Z7017,Z2107,Z2107⟩,Z2828⟩,⟨⟨Z471,Z4467,Z471,Z471⟩,⟨Z1344,Z5426,Z1344,Z1344⟩,⟨Z2249,(R (R Z7444 u16 16) u80 80),Z2249,Z2249⟩,Z3254⟩,⟨⟨(R Z588 u16 16),(R (R Z4918 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1508 29),Z5603,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7748,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3500⟩,⟨⟨Z932,Z5077,Z932,Z932⟩,⟨(R u103 Z1797 103),(R (R Z6756 u40 40) u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2591 49),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z995 24),(R Z5118 u102 102),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1847,Z6841,Z1847,Z1847⟩,Z2666⟩,⟨⟨(R Z244 u77 77),Z4252,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1193,(R (R Z5307 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2175,(R (R Z7196 u16 16) u80 80),Z2175,Z2175⟩,(R Z2888 u88 88)⟩,⟨⟨Z503,(R Z4595 u102 102),Z503,Z503⟩,⟨(R u91 Z1404 91),(R Z5476 u102 102),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R Z2294 u124 124),(R (R Z7471 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4962,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5735 u60 60) u124 124),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2500 49),(R (R Z7811 u40 40) u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4087 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z5177,Z1018,Z1018⟩,⟨(R u45 Z1879 45),(R (R Z6917 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u62 Z2743 62)⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4342,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1212 24),Z5342,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2199,(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),Z2199,Z2199⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z542,Z4671,Z542,Z542⟩,⟨(R u91 Z1441 91),(R (R Z5518 u60 60) u124 124),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2331 45),Z7551,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3352⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5006,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5787 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2519 113),Z3712⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),(R Z5213 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2019 103),Z6992,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2796⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4412 u60 60) u124 124),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5403,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2235,(R (R Z7413 u16 16) u80 80),Z2235,Z2235⟩,(R Z3046 u124 124)⟩,⟨⟨Z567,Z4720,Z567,Z567⟩,⟨(R u93 Z1486 93),Z5571,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R (R Z7709 u40 40) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3458⟩,⟨⟨Z907,Z5046,Z907,Z907⟩,⟨Z1752,Z5853,Z1752,Z1752⟩,(R u113 Z2554 113),Z3762⟩⟩,⟨⟨⟨Z181,Z4196,Z181,Z181⟩,⟨Z1140,(R Z5259 u102 102),Z1140,Z1140⟩,⟨(R u109 Z2122 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u103 Z2832 103)⟩,⟨⟨Z478,Z4534,Z478,Z478⟩,⟨Z1348,Z5433,Z1348,Z1348⟩,⟨Z2257,(R (R Z7450 u16 16) u80 80),Z2257,Z2257⟩,(R Z3261 u125 125)⟩,⟨⟨Z595,Z4924,Z595,Z595⟩,⟨(R u93 Z1528 93),(R Z5618 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7771 u40 40) u104 104),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3566⟩,⟨⟨(R Z957 u27 27),(R (R Z5085 u60 60) u124 124),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u103 Z1809 103),(R (R Z6779 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2605 113),Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29007 ok29007)
