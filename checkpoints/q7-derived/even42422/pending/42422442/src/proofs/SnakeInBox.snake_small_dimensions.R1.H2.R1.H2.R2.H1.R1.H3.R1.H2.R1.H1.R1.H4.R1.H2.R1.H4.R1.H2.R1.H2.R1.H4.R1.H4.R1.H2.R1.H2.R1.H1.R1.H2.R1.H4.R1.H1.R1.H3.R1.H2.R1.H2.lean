import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s24181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 954849988058873886) (lf 95119098552453) (lf 95119098552453)) (node (lf 125358554316932) (lf 972862741059141644) (lf 125358554316932) (lf 125358554316932)) (lf 139104127393965)) (node (node (lf 756688309476966532) (lf 1008905283517022260) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739125925) (lf 9297942734051098345516) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135158293) (lf 1044953871208480856) (lf 64327135158293) (lf 64327135158293)) (lf 974937)) (node (node (lf 117108257235077) (lf 8264952076524132401176) (lf 117108257235077) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 8264961099116549947444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007699) (lf 1107963581577822222) (lf 1007699) (lf 1007699)) (lf 3244301)) (node (node (lf 119307280507017) (lf 1135002771930857500) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 963875880890449984) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 1044953867785797664) (lf 1892515) (lf 1892515)) (lf 3277113))) (node (node (node (lf 729663413244969092) (lf 774708756306296856) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 100617059377319) (lf 783720904437121068) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 936833944576983060) (lf 57729796874249) (lf 57729796874249)) (lf 7584211053)) (node (node (lf 9887797112474035109892) (lf 774702701744455704) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 25841409253391) (lf 94565516771372) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704738771093) (lf 9002677715489687502856) (lf 134704738771093) (lf 134704738771093)) (lf 1007723)) (node (node (lf 30238650327047) (lf 963853888912949272) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107957911) (lf 1008905279020580916) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321693) (lf 1107966880112705556) (lf 6510321693) (lf 6510321693)) (lf 3440925)) (node (node (lf 1269907) (lf 116553870278684) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 138546787516488) (lf 4094074909) (lf 4094074909)) (node (lf 1941733) (lf 8707800041680603316260) (lf 1941733) (lf 1941733)) (lf 3260743))) (node (node (node (lf 1351813) (lf 100066497314844) (lf 1351813) (lf 1351813)) (node (lf 101716168319113) (lf 1008905283852566580) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871693) (lf 129752774836256) (lf 130305886871693) (lf 130305886871693)) (lf 16577896691)) (node (node (lf 10671480971) (lf 7084261376612771282968) (lf 10671480971) (lf 10671480971)) (node (lf 62126769446959) (lf 8264952088618760306734) (lf 62126769446959) (lf 62126769446959)) (node (lf 999917878962176150) (lf 1062924286098276360) (lf 999917878962176150) (lf 999917878962176150)) (lf 135255903944894)) (node (node (lf 7895918115861830975622) (lf 963853890657894424) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 100060793208886) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338079) (lf 936831191234117654) (lf 6510338079) (lf 6510338079)) (lf 3309861)) (node (node (lf 86441664369572064459407374) (lf 1135030259721961500) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 8265105231896812109908) (lf 4228309039) (lf 4228309039)) (node (lf 15638257831) (lf 1071986461069115440) (lf 15638257831) (lf 15638257831)) (lf 3375445))) (node (node (node (lf 11208351879) (lf 11275624560) (lf 11208351879) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 11275206728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434569) (lf 1044926383417786406) (lf 62127843434569) (lf 62127843434569)) (lf 1135041812513849524)) (node (node (lf 82814444134824463330082835) (lf 7084324427007554584600) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 1135002771931070510) (lf 1482805) (lf 1482805)) (node (lf 6510288921) (lf 1062926485121400844) (lf 6510288921) (lf 6510288921)) (lf 3482023)) (node (node (lf 31338296188949) (lf 100066832859164) (lf 31338296188949) (lf 31338296188949)) (node (lf 101717107875993) (lf 954868679756546112) (lf 101717107875993) (lf 101717107875993)) (node (lf 123710025179345) (lf 1107975676205760544) (lf 123710025179345) (lf 123710025179345)) (lf 3522863)) (node (node (lf 53330676293661) (lf 810734799177547806) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362543153) (lf 85221278351368) (lf 4362543153) (lf 4362543153)) (node (lf 16040960235) (lf 9076861061328427384936) (lf 16040960235) (lf 16040960235)) (lf 3440993)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 8265060166213724373022) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468220762757857286) (lf 1098963530625744908) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 1135037413930401964)) (node (node (lf 9597722763) (lf 105564055601216) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 9297969755648862617644) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632852) (lf 1099005862830047336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 958553)) (node (node (lf 954862087250813074) (lf 819738699897421848) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002857884217955877012) (lf 9298023803242437673012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 9076861011850404134926) (lf 1810643) (lf 1810643)) (lf 3424531)) (node (node (lf 119309428007061) (lf 100060390408220) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 1135012667536048192) (lf 1564851) (lf 1564851)) (node (lf 1089999768121016482) (lf 1071984262045827104) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3440955))) (node (node (node (lf 2483101701) (lf 819744752580083736) (lf 2483101701) (lf 2483101701)) (node (lf 100617059360903) (lf 94569274916908) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772262603) (lf 738675561106538518) (lf 15772262603) (lf 15772262603)) (lf 62129856913457)) (node (node (lf 13758472331) (lf 83567715778584) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943850287122169894) (lf 918828889500385324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002018649834406036) (lf 9002686722688942260232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664527037)) (node (node (lf 84023517546404981246148614) (lf 918817892102406168) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 8265105214304626065460) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369933) (lf 9002758786880050085908) (lf 8389369933) (lf 8389369933)) (lf 3359007)) (node (node (lf 33537319477261) (lf 138546787188764) (lf 33537319477261) (lf 33537319477261)) (node (lf 8389107741) (lf 954875278705459276) (lf 8389107741) (lf 8389107741)) (node (lf 1876133) (lf 9002983975657512042532) (lf 1876133) (lf 1876133)) (lf 3391821))) (node (node (node (lf 2617319431) (lf 138549404860444) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 963870387090407478) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906480269) (lf 90170355744804) (lf 15906480269) (lf 15906480269)) (lf 7852679221)) (node (node (lf 11745353871) (lf 7822131139562495524888) (lf 11745353871) (lf 11745353871)) (node (lf 1369155863667154990) (lf 7896026214343152943150) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1108007568553951382) (lf 8560226073697495678984) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389533793)) (node (node (lf 7896026205551422750854) (lf 1134990677303492632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 8265060179407863906358) (lf 4362543159) (lf 4362543159)) (node (lf 15101321431) (lf 7674584207470803320854) (lf 15101321431) (lf 15101321431)) (lf 3260711)) (node (node (lf 999886538786652302) (lf 810740302507048990) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 1008923971792142422) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 8560262142076933308496) (lf 1908841) (lf 1908841)) (lf 3359063))) (node (node (node (lf 1188963496369373188) (lf 819749701120606252) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 24741897609229) (lf 1135019267558703180) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540220488) (lf 114359611818032) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 7986667575)) (node (node (lf 14161207443) (lf 774702706307989528) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 95665028448302) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441764505) (lf 9002749775282748817420) (lf 119311441764505) (lf 119311441764505)) (lf 3178761)) (node (node (lf 48932092846101) (lf 123156577386524) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288604825) (lf 1135012667535720512) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709958095056) (lf 101158828245024) (lf 123709958095056) (lf 123709958095056)) (lf 3309873)) (node (node (lf 10625756967207516225560) (lf 810734801861902366) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115624304824) (lf 1044920334828765192) (lf 106115624304824) (lf 106115624304824)) (lf 16040943787) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 86868935426078) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 85221681004558) (lf 5973352521) (lf 5973352521)) (lf 62129856700463)) (node (node (lf 13624500363) (lf 1135012670153392192) (lf 13624500363) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 864785691287486508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771155) (lf 1108015258960576620) (lf 134704738771155) (lf 134704738771155)) (lf 7852466233)) (node (node (lf 47830433718291) (lf 7527136356769936703512) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424767508519) (lf 1008905279020531764) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 738671705165398036) (lf 1728715) (lf 1728715)) (lf 3277079)) (node (node (lf 972878684850667668) (lf 105557948629020) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466523) (lf 7516831816) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 1108016358136594464) (lf 7047258149) (lf 7047258149)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 1008895936929988632) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 95668786495534) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124504285802504266) (lf 1044920335768289302) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 62129722695729)) (node (node (lf 918828891447050372) (lf 963853888912588824) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384971407) (lf 954857686519414828) (lf 131403384971407) (lf 131403384971407)) (node (lf 7986683991) (lf 1044909887320227848) (lf 7986683991) (lf 7986683991)) (lf 139104060407996)) (node (node (lf 100615582834823) (lf 1008889885857792024) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 1135006070466281524) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 7969822183543728963604) (lf 15101305037) (lf 15101305037)) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 123151745400860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 1135019264605814860) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 1044949469739221040) (lf 7047274535) (lf 7047274535)) (lf 3359055))) (node (node (node (lf 122887) (lf 1134996726899245086) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 963875884648546368) (lf 1400875) (lf 1400875)) (node (lf 5436465167) (lf 972867689868099620) (lf 5436465167) (lf 5436465167)) (lf 7852433461)) (node (node (lf 14026924169) (lf 9297870665461944008728) (lf 14026924169) (lf 14026924169)) (node (lf 3691405331) (lf 864786791201767470) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348809) (lf 8781695088973470040072) (lf 53332287348809) (lf 53332287348809)) (lf 794689)) (node (node (lf 31337759301653) (lf 86866250678300) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639449) (lf 954863184077553718) (lf 3825639449) (lf 3825639449)) (node (lf 14967038111) (lf 8707908120375079010326) (lf 14967038111) (lf 14967038111)) (lf 3391789)) (node (node (lf 18144022470681) (lf 92369580851230) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819292319) (lf 698134917183275016) (lf 12819292319) (lf 12819292319)) (node (lf 128108541542568) (lf 9076861048134287851600) (lf 128108541542568) (lf 128108541542568)) (lf 3178841))) (node (node (node (lf 1188989885655097350) (lf 1135001675037114412) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 59926672416805) (lf 1135023665605214292) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 130852286480432) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 29139004497941) (lf 783709902878392344) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 9298113871936450363438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311374647448) (lf 8707800028486463782924) (lf 119311374647448) (lf 119311374647448)) (lf 3293449)) (node (node (lf 48932092846089) (lf 864785690750451740) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495894168) (lf 9298077853035035983936) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 876647) (lf 130849266073632) (lf 876647) (lf 876647)) (lf 3473717)) (node (node (lf 1368227) (lf 819742001116659742) (lf 1368227) (lf 1368227)) (node (lf 12953551032) (lf 1107970729612066824) (lf 12953551032) (lf 12953551032)) (lf 68727060930605) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 89620398440472) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 963857189192777758) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286921) (lf 1062934733740933134) (lf 5973286921) (lf 5973286921)) (lf 16040943791)) (node (node (lf 42333143932939) (lf 123156241973344) (lf 42333143932939) (lf 42333143932939)) (node (lf 34637904994343) (lf 9298023798844391161900) (lf 34637904994343) (lf 34637904994343)) (node (lf 134705007239381) (lf 6789068426640514777096) (lf 134705007239381) (lf 134705007239381)) (lf 7047159865)) (node (node (lf 47832447000599) (lf 8265006119719660945432) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 8265060178308352278580) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 972858889278324756) (lf 1810525) (lf 1810525)) (lf 3473689)) (node (node (lf 253979) (lf 963875879145439260) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 117655261069384) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 1098968476816900132) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 11275624476) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 95668786823214) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285802504204) (lf 101163324604448) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 62129454063665)) (node (node (lf 43433863667727) (lf 756691609017630744) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176664260774) (lf 1008900882047959084) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 7674584199774221926408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16510730462)) (node (node (lf 100615985488007) (lf 8265096191712208519192) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 8265006136212335362102) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353229) (lf 9003074038853966594068) (lf 16980353229) (lf 16980353229)) (lf 3178789)) (node (node (lf 86440483642843358226989070) (lf 116555749425180) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564735) (lf 117655261069390) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 1062968266563715120) (lf 7986798631) (lf 7986798631)) (lf 3490127))) (node (node (node (lf 9597689991) (lf 112161461657676) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 11274928200) (lf 11611234443) (lf 11611234443)) (node (lf 44535523156041) (lf 1098968479434702884) (lf 44535523156041) (lf 44535523156041)) (lf 139104664461525)) (node (node (lf 13959807112) (lf 92369177870360) (lf 13959807112) (lf 13959807112)) (node (lf 12282388627) (lf 864786793483468846) (lf 12282388627) (lf 12282388627)) (node (lf 5973401625) (lf 666609712812425228) (lf 5973401625) (lf 5973401625)) (lf 3219847)) (node (node (lf 48930482233367) (lf 1008893184392282140) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107974313) (lf 9298167919530025418806) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287299617) (lf 936838887815544864) (lf 53332287299617) (lf 53332287299617)) (lf 3408175)) (node (node (lf 53328528793625) (lf 9297933719155262193694) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564831) (lf 85221278220296) (lf 1564831) (lf 1564831)) (node (lf 15638233256) (lf 9003074076237361938520) (lf 15638233256) (lf 15638233256)) (lf 3539291))) (node (node (node (lf 10268778629) (lf 918833290969448500) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307651620) (lf 138549740404848) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916691) (lf 1062950677531951160) (lf 14295916691) (lf 14295916691)) (lf 974965)) (node (node (lf 83417800140907063963435012) (lf 9297942723055982067736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 9298167915131978907694) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 9076861010750892507148) (lf 761931) (lf 761931)) (lf 3490059)) (node (node (lf 84628054252200188107194376) (lf 94565516541980) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 499755) (lf 8265096213702441074752) (lf 499755) (lf 499755)) (node (lf 1990885) (lf 1044936275599491104) (lf 1990885) (lf 1990885)) (lf 3408183)) (node (node (lf 10773132750418740527108) (lf 8265006123018195828766) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15302557900) (lf 738675560435449868) (lf 15302557900) (lf 15302557900)) (lf 139104127639757) (lf 3375473))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 86868935376926) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839118409) (lf 1044920335097200652) (lf 5839118409) (lf 5839118409)) (lf 1135037413930598604)) (node (node (lf 1138699) (lf 98966986162228) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 7527082324569524437036) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327403610133) (lf 1062968269717995608) (lf 64327403610133) (lf 64327403610133)) (lf 974905)) (node (node (lf 117110136316053) (lf 810731503327019032) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 864790089333997620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007691) (lf 7674584203072756809742) (lf 1007691) (lf 1007691)) (lf 3293453)) (node (node (lf 119309428007063) (lf 98960878764060) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 9298122889031309770816) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 1071975465952673824) (lf 1990891) (lf 1990891)) (lf 3309881))) (node (node (node (lf 1089541) (lf 783709901133471768) (lf 1089541) (lf 1089541)) (node (lf 96218610196615) (lf 864785697729937452) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663051) (lf 1044920335634071572) (lf 1663051) (lf 1663051)) (lf 62129856946225)) (node (node (lf 9887797121270128132100) (lf 783709901133414424) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 1135001672419442732) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443482325) (lf 675614713043927048) (lf 16443482325) (lf 16443482325)) (lf 2072701)) (node (node (lf 47832447049751) (lf 1008889885857742872) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 98963563331636) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 7674584206371291693076) (lf 6241820749) (lf 6241820749)) (lf 3473693)) (node (node (lf 1269899) (lf 117653516124188) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 1008918473160114252) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 8781587017975575740452) (lf 15906676901) (lf 15906676901)) (lf 3293511))) (node (node (node (lf 1105927) (lf 10939334684) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 98967321706548) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832771277) (lf 135247849324571) (lf 14832771277) (lf 14832771277)) (lf 16577880243)) (node (node (lf 11745222795) (lf 711652308840333336) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446957) (lf 810743597954924590) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571222) (lf 1098953083654111240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1024113)) (node (node (lf 7896026205551489900690) (lf 9298122867041077215256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772813337) (lf 1008906378532159542) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376054863) (lf 972859988789952534) (lf 6376054863) (lf 6376054863)) (lf 3162407)) (node (node (lf 105014031999119) (lf 138546787516444) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 963886876006727764) (lf 4228309023) (lf 4228309023)) (node (lf 16577847527) (lf 1099008059235991600) (lf 16577847527) (lf 16577847527)) (lf 3391829))) (node (node (node (lf 11208417415) (lf 138549740724348) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 138549740404808) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 1062940781927301158) (lf 62128917192783) (lf 62128917192783)) (lf 1103514964915290292)) (node (node (lf 10134659219) (lf 774702703623634968) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 918829989012013102) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973286937) (lf 1107962482066194444) (lf 5973286937) (lf 5973286937)) (lf 3514795)) (node (node (lf 48930482233365) (lf 105564391079964) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288703145) (lf 963875879145504832) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709890961617) (lf 91262686642208) (lf 123709890961617) (lf 123709890961617)) (lf 3178801)) (node (node (lf 53330676293657) (lf 810734799580200990) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362477601) (lf 74775045472264) (lf 4362477601) (lf 4362477601)) (node (lf 15906726091) (lf 9076870070726705397868) (lf 15906726091) (lf 15906726091)) (lf 3514795)))) (node (node (node (node (lf 9518673074317735018500) (lf 3375485) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 6641602578041397330052) (lf 918821192918990878) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1468229558850879494) (lf 698140415144149006) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 9298226494919463764140)) (node (node (lf 13624254603) (lf 1008911876090232867) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674276) (lf 819749695013699628) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12544308436063486623764) (lf 1099008061853302892) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 958521)) (node (node (lf 7822230218758660702340) (lf 8264961083723387158552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 918833285130944564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 675621310113693716) (lf 1810587) (lf 1810587)) (lf 3195157)) (node (node (lf 119309428007049) (lf 1008906378532012060) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564843) (lf 954875276826345544) (lf 1564843) (lf 1564843)) (node (lf 1876069) (lf 1108013059601661984) (lf 1876069) (lf 1876069)) (lf 3473723))) (node (node (node (lf 1409392645) (lf 89620398800920) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 1008900885806055468) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980235) (lf 747682760361295894) (lf 13758980235) (lf 13758980235)) (lf 7584210993)) (node (node (lf 11610988677) (lf 918817891967795224) (lf 11610988677) (lf 11610988677)) (node (lf 91277957943850287122169870) (lf 1008900880974069804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 738665108095631368) (lf 1761367) (lf 1761367)) (lf 139104597410012)) (node (node (lf 87421443301523) (lf 8265060162915189489688) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669463) (lf 963869283820683316) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241755165) (lf 1044916484390125588) (lf 6241755165) (lf 6241755165)) (lf 3408159)) (node (node (lf 51129505521677) (lf 1008918473160097820) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559221) (lf 963882477960216652) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 9003074047650059616292) (lf 1892455) (lf 1892455)) (lf 3440973))) (node (node (node (lf 73735) (lf 92369916772382) (lf 73735) (lf 73735)) (node (lf 1044928033423917192) (lf 100066833334326) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132620) (lf 828752501791981604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566549)) (node (node (lf 783713206178758790) (lf 7895918115857467949080) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1369155863667154988) (lf 8264961095818015064110) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1777753) (lf 8560262102494514708488) (lf 1777753) (lf 1777753)) (lf 8389533761)) (node (node (lf 1253401) (lf 92369580179484) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 918834387058524214) (lf 3825655833) (lf 3825655833)) (node (lf 1843423) (lf 1071939182068629526) (lf 1843423) (lf 1843423)) (lf 3309863)) (node (node (lf 999903581552459926) (lf 864783498035593246) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 9298167937122211463254) (lf 12953575583) (lf 12953575583)) (node (lf 7584161865) (lf 8707908152260916215888) (lf 7584161865) (lf 7584161865)) (lf 3424599))) (node (node (node (lf 9740205143286557491204) (lf 94568939323436) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 123156577386574) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716473473078771784) (lf 118757658394672) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16577880279)) (node (node (lf 7748434236364146507923) (lf 9297933715856727310360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 1135002771931119662) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509721) (lf 936825693676109836) (lf 123709622509721) (lf 123709622509721)) (lf 3211529)) (node (node (lf 31338296188937) (lf 11275206684) (lf 31338296188937) (lf 31338296188937)) (node (lf 864792845495992488) (lf 918839882334961728) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709958062288) (lf 118753161773088) (lf 123709958062288) (lf 123709958062288)) (lf 3375413)) (node (node (lf 303139) (lf 7084369466302363254814) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 1062934733338279944) (lf 106115624304824) (lf 106115624304824)) (lf 1071986469458493610) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 8265096195010743402526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 936833944174329870) (lf 7047094345) (lf 7047094345)) (lf 61030076637231)) (node (node (lf 7453250302387237781643) (lf 10939383880) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 7527136367765052981292) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307530389) (lf 5534689829625983565832) (lf 119311307530389) (lf 119311307530389)) (lf 860249)) (node (node (lf 30238650343447) (lf 864774696573861912) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 98963563282484) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728667) (lf 747678904554356756) (lf 1728667) (lf 1728667)) (lf 3375385)) (node (node (lf 972878684850667656) (lf 918839882200645660) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1400987) (lf 138546787237960) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 1108019656671526944) (lf 7315693605) (lf 7315693605)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 89620399128600) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 95668786544686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052440094493458444) (lf 1062934734277804054) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 7584194609)) (node (node (lf 1171471) (lf 1008889885857382424) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 9298113870836938735660) (lf 131404458746023) (lf 131404458746023)) (node (lf 5973401623) (lf 1062924286098145288) (lf 5973401623) (lf 5973401623)) (lf 1139544861982818492)) (node (node (lf 118209782161559) (lf 83570400542744) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 864791188845625398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 8560262109091584475156) (lf 16980386013) (lf 16980386013)) (lf 3522847)) (node (node (lf 85837127663780156267462668) (lf 7516831772) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091061) (lf 1008922871206674510) (lf 16980091061) (lf 16980091061)) (node (lf 909415) (lf 1062963868517138480) (lf 909415) (lf 909415)) (lf 3408207))) (node (node (node (lf 2617434119) (lf 94569275613228) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 1008911880922333248) (lf 3154485291) (lf 3154485291)) (node (lf 7449731087) (lf 1044925283906158628) (lf 7449731087) (lf 7449731087)) (lf 68727329169461)) (node (node (lf 14026907785) (lf 783718704340123672) (lf 14026907785) (lf 14026907785)) (node (lf 12282405043) (lf 7822284274044454305838) (lf 12282405043) (lf 12282405043)) (node (lf 6510288983) (lf 8781713103371979554824) (lf 6510288983) (lf 6510288983)) (lf 7584096321)) (node (node (lf 48929945346069) (lf 918821190502694940) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543129) (lf 8265105215404137693238) (lf 4362543129) (lf 4362543129)) (node (lf 1826975) (lf 8781695096670051434518) (lf 1826975) (lf 1826975)) (lf 3457325)) (node (node (lf 35736342749213) (lf 7527046288075924013086) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564855) (lf 698136016694919176) (lf 1564855) (lf 1564855)) (node (lf 128108541542568) (lf 8707908156658962727000) (lf 128108541542568) (lf 128108541542568)) (lf 3359067))) (node (node (node (lf 1188989885655097348) (lf 95668451000366) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 59926672416781) (lf 1008923975550238806) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 134150821412912) (lf 5839167571) (lf 5839167571)) (lf 16577650871)) (node (node (lf 46731190542357) (lf 7822203197156533583896) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 8265105211006091182126) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159866687640) (lf 8781587004781436207116) (lf 123159866687640) (lf 123159866687640)) (lf 3326217)) (node (node (lf 84628054252200188107210772) (lf 918828887084204060) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 864792845361676440) (lf 1008911876090347584) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 13060808272824844976162) (lf 134148203610144) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3506485)) (node (node (lf 1400995) (lf 864777994706092062) (lf 1400995) (lf 1400995)) (node (lf 15369674957) (lf 698136016963354636) (lf 15369674957) (lf 15369674957)) (lf 62129722466349) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 734173610880778264) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1008893185466564638) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028745) (lf 1071941932995690510) (lf 7047028745) (lf 7047028745)) (lf 16040911023)) (node (node (lf 24740957888517) (lf 1135030262339436640) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941189316623) (lf 954857684640268332) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237781) (lf 7969660047360073564168) (lf 121510599237781) (lf 121510599237781)) (lf 13872483031964266987576)) (node (node (lf 30238650327059) (lf 864774698855563288) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 918833287546896436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 1044916484389994516) (lf 6510321749) (lf 6510321749)) (lf 3490073)) (node (node (lf 221203) (lf 1008911876090232860) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 1135024762163740744) (lf 4362575917) (lf 4362575917)) (node (lf 1908965) (lf 7674674287159932289060) (lf 1908965) (lf 1908965)) (lf 3162439))) (node (node (node (lf 1155205) (lf 94568939094044) (lf 1155205) (lf 1155205)) (node (lf 101716168335497) (lf 819754099502661684) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027432139) (lf 114359611818016) (lf 14027432139) (lf 14027432139)) (lf 7583965233)) (node (node (lf 9961448981879698046982) (lf 6346391613663047041048) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1071961176664260750) (lf 9298167914032467279916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415315) (lf 9002749773083725561864) (lf 135804250415315) (lf 135804250415315)) (lf 16510730430)) (node (node (lf 118208171532423) (lf 954846691403137048) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 864791191529979958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 9076861015148939018260) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 86441664234464075638292494) (lf 1008923970718318620) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4362592311) (lf 123152819290190) (lf 4362592311) (lf 4362592311)) (node (lf 843815) (lf 1071975465952673840) (lf 843815) (lf 843815)) (lf 3539279))) (node (node (node (lf 10134560903) (lf 116559508168788) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 116559507521608) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 91269867372582) (lf 53331750412365) (lf 53331750412365)) (lf 139104664461493)) (node (node (lf 13959790728) (lf 92369177919512) (lf 13959790728) (lf 13959790728)) (node (lf 16308953267) (lf 9298023799943902789678) (lf 16308953267) (lf 16308953267)) (node (lf 6510288981) (lf 8707529812508821061644) (lf 6510288981) (lf 6510288981)) (lf 3293443)) (node (node (lf 31337759301641) (lf 86868935032860) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974297) (lf 1135007169977909302) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288929) (lf 972867685371379744) (lf 6510288929) (lf 6510288929)) (lf 3440943)) (node (node (lf 53330676293663) (lf 7084333437505344225310) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 738675560167014408) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 9076861052532334362712) (lf 7449976939) (lf 7449976939)) (lf 3318163))) (node (node (node (lf 11342520453) (lf 98966985883700) (lf 11342520453) (lf 11342520453)) (node (lf 90673421238059478307651596) (lf 6641611587432091074604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309215443) (lf 972891879123910736) (lf 16309215443) (lf 16309215443)) (lf 7986913385)) (node (node (lf 83418980732527781374738436) (lf 6715425574329711493144) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 1135002771931398190) (lf 134702591025301) (lf 134702591025301)) (node (lf 1007709) (lf 666610812324053006) (lf 1007709) (lf 1007709)) (lf 3522827)) (node (node (lf 84122774184073) (lf 1135001672419213340) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 954868681635692608) (lf 516147) (lf 516147)) (node (lf 1876131) (lf 1107986671322202144) (lf 1876131) (lf 1876131)) (lf 3424567)) (node (node (lf 10773348923200854310916) (lf 864777997390446622) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14228750468) (lf 747682759690207244) (lf 14228750468) (lf 14228750468)) (lf 139104127639725) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 1134993975838048286) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912860233) (lf 1062934733606715404) (lf 6912860233) (lf 6912860233)) (lf 1135037413930598572)) (node (node (lf 1006739467) (lf 1135006073083625524) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 8264952087519248678956) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308438262711230546) (lf 1062977065811017832) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 7986683961)) (node (node (lf 810731505810817156) (lf 9297969744653746339864) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 8265006135112823734324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608356753915930) (lf 8781388847497343172622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162383)) (node (node (lf 101715094446217) (lf 1008905279020367900) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 1008911877164236864) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 1108004263508508704) (lf 1925283) (lf 1925283)) (lf 3359035))) (node (node (node (lf 872488965) (lf 783715955561054232) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 94569274867756) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302231115) (lf 1062934734143586324) (lf 5302231115) (lf 5302231115)) (lf 7584211049)) (node (node (lf 9887797121271134789636) (lf 810731499300290584) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 61026049777679) (lf 7822338316140471222316) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832803989) (lf 7969669054559328321544) (lf 14832803989) (lf 14832803989)) (lf 8389566573)) (node (node (lf 84022336846697872777953286) (lf 83570400493592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 8265096207105371308084) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389369941) (lf 8707601874500905631764) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 18143888187405) (lf 123151745351708) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094009373) (lf 112157702864972) (lf 4094009373) (lf 4094009373)) (node (lf 2007269) (lf 9002947946860493013028) (lf 2007269) (lf 2007269)) (lf 3342663))) (node (node (node (lf 1006706695) (lf 123156241842204) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 1135006073419169844) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906513101) (lf 135250333057056) (lf 15906513101) (lf 15906513101)) (lf 1108019665060905138)) (node (node (lf 10671480967) (lf 7526983234382605828120) (lf 10671480967) (lf 10671480967)) (node (lf 1369129474381430828) (lf 7084369475098456277038) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108004270019068054) (lf 7969822176946659196936) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1024097)) (node (node (lf 7896026202252887867526) (lf 1008889886931681304) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 100063074910262) (lf 3825655861) (lf 3825655861)) (node (lf 6376054815) (lf 1062931982679539734) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 122606218043535) (lf 774711505488019486) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 1008922872280514644) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 1108015258624950320) (lf 16040911015) (lf 16040911015)) (lf 3424597))) (node (node (node (lf 747680011046158471) (lf 783720904101576748) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 26941055131685) (lf 1008918477992099916) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 1071947981182058534) (lf 62127843418185) (lf 62127843418185)) (lf 1135041811574325428)) (node (node (lf 14161191059) (lf 7895981166252251250712) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 9298077843139431333934) (lf 64324987412517) (lf 64324987412517)) (node (lf 103971162662587912732344344) (lf 7674584201973245181964) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3547567)) (node (node (lf 31337759285257) (lf 11274879004) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 1008911876090298432) (lf 106115288703129) (lf 106115288703129)) (node (lf 1013431976714764496) (lf 1071947978161569824) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211569)) (node (node (lf 10625612834976808796184) (lf 7896017198347805163550) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 96716463925156082222497824) (lf 936833943771676680) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726059) (lf 9076897092324469669996) (lf 15906726059) (lf 15906726059)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 9298077834343338311710) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1468229559387750406) (lf 85221680873486) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 1135037413527748780)) (node (node (lf 11476787339) (lf 1008911880586788928) (lf 11476787339) (lf 11476787339)) (node (lf 1062944631225090188) (lf 8264961094718503436332) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262711230484) (lf 1108015258624950299) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 7852597337)) (node (node (lf 954862087250813060) (lf 819738702581776408) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499191) (lf 98961281581108) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 7969669061156398088212) (lf 1827027) (lf 1827027)) (lf 3277077)) (node (node (lf 828746454143238280) (lf 100063074762780) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 1135019264605519944) (lf 1564827) (lf 1564827)) (node (lf 7315726437) (lf 1099008059235991584) (lf 7315726437) (lf 7315726437)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 954852741401444376) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 94569275195436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128656552321162) (lf 85222217875478) (lf 128656552321162) (lf 128656552321162)) (lf 62129856716849)) (node (node (lf 13758472325) (lf 83568118431768) (lf 13758472325) (lf 13758472325)) (node (lf 91277957943849737030778894) (lf 94565516820524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5973401683) (lf 828737101985218568) (lf 5973401683) (lf 5973401683)) (lf 139104597409980)) (node (node (lf 100615985504407) (lf 918817894384107544) (lf 100615985504407) (lf 100615985504407)) (node (lf 100617327796375) (lf 1008905280094470196) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369885) (lf 1062930883168043028) (lf 8389369885) (lf 8389369885)) (lf 3440927)) (node (node (lf 85835946946058649289785356) (lf 112157702848540) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559213) (lf 9298122895628379537484) (lf 12953559213) (lf 12953559213)) (node (lf 7449944167) (lf 9076861023945032040484) (lf 7449944167) (lf 7449944167)) (lf 3457357))) (node (node (node (lf 1543626759) (lf 774708756708950046) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962468488) (lf 105564391145536) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465227) (lf 936838887815544859) (lf 5436465227) (lf 5436465227)) (lf 8389566517)) (node (node (lf 9597722761) (lf 8264852997332330070040) (lf 9597722761) (lf 9597722761)) (node (lf 1466419) (lf 864786790799114286) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 8707836055084459556872) (lf 5973401685) (lf 5973401685)) (lf 925793)) (node (node (lf 18143619768341) (lf 774706000279355420) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737953542169) (lf 1008906378532208694) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101321375) (lf 9076626829067826954262) (lf 15101321375) (lf 15101321375)) (lf 3326247)) (node (node (lf 999903581552459918) (lf 92369580523550) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581247) (lf 1135024762163953750) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040712) (lf 8781695128555888640080) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473751))) (node (node (node (lf 1188989884648439812) (lf 94568939372588) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 33538393350181) (lf 11275206734) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206733) (lf 127553751547952) (lf 15101206733) (lf 15101206733)) (lf 16577880247)) (node (node (lf 1220629) (lf 6715398552731947221016) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 8265096203806836424750) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709622493337) (lf 1044912086343614476) (lf 123709622493337) (lf 123709622493337)) (lf 3227913)) (node (node (lf 48930482233353) (lf 783720896249823260) (lf 48930482233353) (lf 48930482233353)) (node (lf 864792845495992472) (lf 8265060184905422045248) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709823844560) (lf 127550328537120) (lf 123709823844560) (lf 123709823844560)) (lf 3391797)) (node (node (lf 319523) (lf 819741998432305182) (lf 319523) (lf 319523)) (node (lf 12953567420) (lf 1071941932593037320) (lf 12953567420) (lf 12953567420)) (lf 1941613) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 954849989938020382) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 972862741193359374) (lf 5436416009) (lf 5436416009)) (lf 61029808201775)) (node (node (lf 1155085) (lf 1135023665269669972) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8265006130714777223212) (lf 1433647) (lf 1433647)) (node (lf 16443416787) (lf 666607513789169672) (lf 16443416787) (lf 16443416787)) (lf 860217)) (node (node (lf 47830836387863) (lf 7822284261949826400280) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 1135006070465953844) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 81367081943060) (lf 1663131) (lf 1663131)) (lf 3408153)) (node (node (lf 972878684850651272) (lf 105558351282204) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 855787295240175770) (lf 116555749425224) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7852564517) (lf 7674593222366639472676) (lf 7852564517) (lf 7852564517)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 1134996726496591896) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 963865989043896366) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124497688531386380) (lf 90170355646496) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7584161873)) (node (node (lf 43432789794827) (lf 83570400133144) (lf 43432789794827) (lf 43432789794827)) (node (lf 131403384938639) (lf 8265105209906579554348) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151127) (lf 1107960283042938888) (lf 5839151127) (lf 5839151127)) (lf 16577847519)) (node (node (lf 100615985488019) (lf 1134990677303214104) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 7527136373262611120182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 9002983966861419020308) (lf 14832804045) (lf 14832804045)) (lf 3178785)) (node (node (lf 1302559) (lf 138546787237916) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 116555749425230) (lf 16980091053) (lf 16980091053)) (node (lf 7449927719) (lf 1071971067906097200) (lf 7449927719) (lf 7449927719)) (lf 3440975))) (node (node (node (lf 188423) (lf 98967322124340) (lf 188423) (lf 188423)) (node (lf 3154468875) (lf 105564391473216) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644900102929465358) (lf 1062939682415673380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664576213)) (node (node (lf 9530605704) (lf 819747501359153176) (lf 9530605704) (lf 9530605704)) (node (lf 12148170899) (lf 7896071250339426730030) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 9003074032256896827400) (lf 53332287348761) (lf 53332287348761)) (lf 3162371)) (node (node (lf 18143619768329) (lf 86866653331484) (lf 18143619768329) (lf 18143619768329)) (node (lf 11511056563710617616408) (lf 963870383332311094) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1843297) (lf 9076861016248450646038) (lf 1843297) (lf 1843297)) (lf 3522861)) (node (node (lf 53328528793629) (lf 8264916051025648255006) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819226783) (lf 698139315229851656) (lf 12819226783) (lf 12819226783)) (node (lf 128108541542568) (lf 8781695132953935151192) (lf 128108541542568) (lf 128108541542568)) (lf 3473755))) (node (node (node (lf 10268778631) (lf 819754099167117364) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 123156577517664) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 135250333057072) (lf 14430150867) (lf 14430150867)) (lf 135805189939383)) (node (node (lf 46732801155093) (lf 8264925054926368129048) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 963865985285799982) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159866671256) (lf 8707836057283482812428) (lf 123159866671256) (lf 123159866671256)) (lf 3391755)) (node (node (lf 84628054252196339615170568) (lf 94563234840604) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516157) (lf 105560633098304) (lf 516157) (lf 516157)) (node (lf 1892581) (lf 135247849455648) (lf 1892581) (lf 1892581)) (lf 3522869)) (node (node (lf 1466531) (lf 864777995108745246) (lf 1466531) (lf 1466531)) (node (lf 14295867525) (lf 698139315498287116) (lf 14295867525) (lf 14295867525)) (lf 68726792233005) (lf 3162479)))) (node (node (node (node (lf 1335435) (lf 92369177567256) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 9298167906335885885470) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333810761) (lf 738675560972320788) (lf 57730333810761) (lf 57730333810761)) (lf 131407344877742)) (node (node (lf 42334217805837) (lf 138549404860528) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060967) (lf 963864884029227052) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443449557) (lf 8559955857719852957704) (lf 16443449557) (lf 16443449557)) (lf 1024123)) (node (node (lf 47830836371475) (lf 9298023787849274884120) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104703966975552176150) (lf 9298077846437966217268) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321741) (lf 1062930883167911956) (lf 6510321741) (lf 6510321741)) (lf 3375389)) (node (node (lf 221195) (lf 105560632983580) (lf 221195) (lf 221195)) (node (lf 4362575901) (lf 123152819290184) (lf 4362575901) (lf 4362575901)) (node (lf 15638241445) (lf 7969930278730879074340) (lf 15638241445) (lf 15638241445)) (lf 3211591))) (node (node (node (lf 11074183301) (lf 95668450738204) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 98967321378868) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724082829) (lf 118757658394656) (lf 114912724082829) (lf 114912724082829)) (lf 111225344864161882050265136)) (node (node (lf 9961593105863866925062) (lf 6420178589958019465240) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622125) (lf 1135001672419770412) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804250415255) (lf 972852292208689160) (lf 135804250415255) (lf 135804250415255)) (lf 16510599358)) (node (node (lf 118209782210711) (lf 9298113859841822457880) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 9298023804341949300790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338135) (lf 82466593570838) (lf 6510338135) (lf 6510338135)) (lf 3227941)) (node (node (lf 86441664369572614550798358) (lf 117655261069340) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592303) (lf 1135030259721961550) (lf 4362592303) (lf 4362592303)) (node (lf 16040927463) (lf 1062977062656868400) (lf 16040927463) (lf 16040927463)) (lf 3178833))) (node (node (node (lf 11208302727) (lf 117659019796566) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 117659019165768) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 936839992360697894) (lf 62127843434573) (lf 62127843434573)) (lf 139104664330421)) (node (node (lf 1204243) (lf 1008898685709058072) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 1008901980485648430) (lf 16308920467) (lf 16308920467)) (node (lf 5973385289) (lf 738667307118886924) (lf 5973385289) (lf 5973385289)) (lf 3326211)) (node (node (lf 48929945346057) (lf 1134993975837704220) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719529) (lf 918839882200711232) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510223393) (lf 1062939679260966944) (lf 6510223393) (lf 6510223393)) (lf 3457327)) (node (node (lf 35736342732825) (lf 8264925058224903012382) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221944865) (lf 747682759421771784) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315742795) (lf 8781713156148537688168) (lf 7315742795) (lf 7315742795)) (lf 3375457))) (node (node (node (lf 92919001325701) (lf 954862087988478004) (lf 92919001325701) (lf 92919001325701)) (node (lf 90673421238057828838834188) (lf 8264925065921484406828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1089988771796639890) (lf 1044949473161969744) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7986913337)) (node (node (lf 83418980840614172431630340) (lf 7084360455804573614104) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 7084369478396991160372) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007711) (lf 9002677718788222386190) (lf 1007711) (lf 1007711)) (lf 3178765)) (node (node (lf 101715094462613) (lf 1008901980485435420) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007679) (lf 9298113881832055013440) (lf 1007679) (lf 1007679)) (node (lf 1925351) (lf 1044949469739221024) (lf 1925351) (lf 1925351)) (lf 3473719)) (node (node (lf 10773348927598900822020) (lf 9298023791147809767454) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15302492292) (lf 85221546786828) (lf 15302492292) (lf 15302492292)) (lf 139104127590605) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 918821190637289502) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302198279) (lf 1071941932861472780) (lf 5302198279) (lf 5302198279)) (lf 1067481769849749676)) (node (node (lf 80396297311661228071944203) (lf 1008906383028650038) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130303739076749) (lf 810742498443296812) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200349672429731860) (lf 1071984265065775208) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 958569)) (node (node (lf 954846693886673028) (lf 7084369463003828371480) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002839869819446395028) (lf 864790092018352180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 8560262105793049591822) (lf 1827037) (lf 1827037)) (lf 3244303)) (node (node (lf 119307280490633) (lf 98963563118620) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548443) (lf 9298167925027583557696) (lf 1548443) (lf 1548443)) (node (lf 1990819) (lf 1062977062656868384) (lf 1990819) (lf 1990819)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 810737553325326360) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 918828893258481708) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302214667) (lf 1098963531162615828) (lf 5302214667) (lf 5302214667)) (lf 62129856913489)) (node (node (lf 11610988683) (lf 864774695634042904) (lf 11610988683) (lf 11610988683)) (node (lf 91276186993368266130636814) (lf 8265060173910305767468) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16443416725) (lf 8559964864919107715080) (lf 16443416725) (lf 16443416725)) (lf 114852565098911132447113276)) (node (node (lf 84023517438318590189256710) (lf 1134990677303164952) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 954862084565925940) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 9002749779680795328532) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 51129505521685) (lf 7516782620) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389107757) (lf 8265096220299510841420) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 9076734923155465437220) (lf 16443547813) (lf 16443547813)) (lf 3375437))) (node (node (node (lf 1543577607) (lf 10939662364) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 100066833006646) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432077) (lf 135248185573408) (lf 14027432077) (lf 14027432077)) (lf 2007157)) (node (node (lf 11745222791) (lf 711652309242986520) (lf 11745222791) (lf 11745222791)) (node (lf 1369155862660497452) (lf 819750794525327406) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1108007568621101206) (lf 7969930263337716285448) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 1024065)) (node (node (lf 7896026205551489900678) (lf 9298167903037351002136) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558553) (lf 1135007169977581622) (lf 35737953558553) (lf 35737953558553)) (node (lf 6375989279) (lf 1107967979624333334) (lf 6375989279) (lf 6375989279)) (lf 3227943)) (node (node (lf 855771350710796430) (lf 783718704742776862) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 1135023662652325972) (lf 12953575607) (lf 12953575607)) (node (lf 16577781927) (lf 9076861034940148318264) (lf 16577781927) (lf 16577781927)) (lf 3539285))) (node (node (node (lf 1122313) (lf 810742501865848876) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 112161461239884) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 101165472088112) (lf 62128917192781) (lf 62128917192781)) (lf 2023543)) (node (node (lf 12013723795) (lf 8264916047727113371672) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 1008901980485697582) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509781) (lf 8707601870102859120652) (lf 123709622509781) (lf 123709622509781)) (lf 3383707)) (node (node (lf 48929945329673) (lf 117659019165724) (lf 48929945329673) (lf 48929945329673)) (node (lf 101716973658265) (lf 105560633049152) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709958095064) (lf 1107976775717404704) (lf 123709958095064) (lf 123709958095064)) (lf 3244337)) (node (node (lf 10625756950164884652056) (lf 8264952079822667284510) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115624304824) (lf 972862740790706184) (lf 106115624304824) (lf 106115624304824)) (lf 16040943819) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 1008893184392675358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1468229559387799558) (lf 747682759824424974) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 1957999)) (node (node (lf 13624270987) (lf 105564055928896) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674252) (lf 819749697698054188) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564368595) (lf 1108015261108060268) (lf 14564368595) (lf 14564368595)) (lf 7852597305)) (node (node (lf 1237015) (lf 864774696171208728) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 954862082686779444) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 9002686729286012026900) (lf 1826971) (lf 1826971)) (lf 3162391)) (node (node (lf 972861642219094152) (lf 1135007169977434140) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 123151745400904) (lf 1466539) (lf 1466539)) (node (lf 7852597349) (lf 1108015258624950304) (lf 7852597349) (lf 7852597349)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 963859940656201752) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 1135001675372658732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 936833944711200790) (lf 1679437) (lf 1679437)) (lf 7584194665)) (node (node (lf 13758734477) (lf 954846689523630104) (lf 13758734477) (lf 13758734477)) (node (lf 131403384971431) (lf 8265096202707324796972) (lf 131403384971431) (lf 131403384971431)) (node (lf 6376071255) (lf 972852292208558088) (lf 6376071255) (lf 6376071255)) (lf 139104597278908)) (node (node (lf 118208171548823) (lf 9298077831044803428376) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418967) (lf 9298167918430513791028) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305045) (lf 1098959680723877908) (lf 15101305045) (lf 15101305045)) (lf 3473695)) (node (node (lf 85837127663781805736280084) (lf 1135019264605519900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 1008918474234003532) (lf 16980123837) (lf 16980123837)) (node (lf 860263) (lf 9076861025044543668262) (lf 860263) (lf 860263)) (lf 3539277))) (node (node (node (lf 2617368583) (lf 810737553727979550) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962452104) (lf 918839888374759488) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7449747535) (lf 936838892849070116) (lf 7449747535) (lf 7449747535)) (lf 7852564533)) (node (node (lf 14026924173) (lf 711652311524687896) (lf 14026924173) (lf 14026924173)) (node (lf 3691421747) (lf 7527136368864564609070) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 8707908112678497615880) (lf 48934106603545) (lf 48934106603545)) (lf 925761)) (node (node (lf 13745439023113) (lf 864777994168942620) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 100063074959414) (lf 4362543157) (lf 4362543157)) (node (lf 1827031) (lf 8560262110191096102934) (lf 1827031) (lf 1827031)) (lf 3375405)) (node (node (lf 8191210140077751713934) (lf 1008898686111711262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 1135030259722092640) (lf 12819292335) (lf 12819292335)) (node (lf 15638249700) (lf 8781713142954398154832) (lf 15638249700) (lf 15638249700)) (lf 3490135))) (node (node (node (lf 9740205143286557491204) (lf 94568939651116) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 116559507750996) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034097868) (lf 129752774836272) (lf 15034097868) (lf 15034097868)) (lf 16577781975)) (node (node (lf 15944596496403) (lf 7084333434206809341976) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337380) (lf 954858786031042606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008925627905638552) (lf 1098955282677366796) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260681)) (node (node (lf 48932092911641) (lf 810742494416699420) (lf 48932092911641) (lf 48932092911641)) (node (lf 833265998702641304) (lf 918839884616663104) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 843877) (lf 129749620228128) (lf 843877) (lf 843877)) (lf 3424565)) (node (node (lf 1351843) (lf 8264961087021922041886) (lf 1351843) (lf 1351843)) (node (lf 12953567416) (lf 1098963530357309448) (lf 12953567416) (lf 12953567416)) (lf 68727060930637) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 30239724199943) (lf 8265105202209998159902) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159881) (lf 1044920335231418382) (lf 7047159881) (lf 7047159881)) (lf 110620845065368920025317422)) (node (node (lf 24740957888523) (lf 123152819290147) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189349415) (lf 864785693971841068) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916693) (lf 666607514862911496) (lf 14295916693) (lf 14295916693)) (lf 729145)) (node (node (lf 47830433718279) (lf 7896071238244798824472) (lf 47830433718279) (lf 47830433718279)) (node (lf 93694038668630720082395158) (lf 7896125296833490157620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999920077649821850) (lf 828743699054985236) (lf 999920077649821850) (lf 999920077649821850)) (lf 3424537)) (node (node (lf 237595) (lf 954868679756480540) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 1135023662652096584) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 936838887815643172) (lf 15906709733) (lf 15906709733)) (lf 3440961))) (node (node (node (lf 1122437) (lf 89620801110044) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 1008901985317683246) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 10402267168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584161841)) (node (node (lf 43433863536651) (lf 1134990677302804504) (lf 43433863536651) (lf 43433863536651)) (node (lf 855780147877691534) (lf 963864885774172204) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7986667543) (lf 738665108900970504) (lf 7986667543) (lf 7986667543)) (lf 16577847487)) (node (node (lf 118208171532435) (lf 7896161310237346398232) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 864791189248278582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353237) (lf 9003056024455457079316) (lf 16980353237) (lf 16980353237)) (lf 3244321)) (node (node (lf 18144022421519) (lf 1008922871206674460) (lf 18144022421519) (lf 18144022421519)) (node (lf 1135012671898681516) (lf 1008923970718318670) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 974951) (lf 1044953867785797680) (lf 974951) (lf 974951)) (lf 3457359))) (node (node (node (lf 319495) (lf 100066833752118) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 1135012670488936512) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 1071946881670430756) (lf 1712209) (lf 1712209)) (lf 139104664576181)) (node (node (lf 13959807116) (lf 864783497632940056) (lf 13959807116) (lf 13959807116)) (node (lf 16308936883) (lf 8265006131814288850990) (lf 16308936883) (lf 16308936883)) (node (lf 5973401673) (lf 9076861008551869251592) (lf 5973401673) (lf 5973401673)) (lf 3195139)) (node (node (lf 31338296188951) (lf 963857187447488540) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288719541) (lf 1008906379606097974) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332555735073) (lf 90163174998048) (lf 53332555735073) (lf 53332555735073)) (lf 3359023)) (node (node (lf 35736342749209) (lf 774706004842872862) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564847) (lf 698140414741495816) (lf 1564847) (lf 1564847)) (node (lf 15638249640) (lf 8781713147352444665944) (lf 15638249640) (lf 15638249640)) (lf 3490139))) (node (node (node (lf 11342520455) (lf 98966985834548) (lf 11342520455) (lf 11342520455)) (node (lf 90671650296583557193433100) (lf 1135030262674980960) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16309199059) (lf 1044936276874952760) (lf 16309199059) (lf 16309199059)) (lf 1112522164304265398)) (node (node (lf 46732801187861) (lf 783709905562746904) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1008901981559586862) (lf 101716973625493) (lf 101716973625493)) (node (lf 761939) (lf 9003074034455920082956) (lf 761939) (lf 761939)) (lf 3457291)) (node (node (lf 84628054252200188107210760) (lf 1008900880973791260) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499763) (lf 1135012667535769664) (lf 499763) (lf 499763)) (node (lf 1925349) (lf 972878680487821344) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 1351717) (lf 7896071241543333707806) (lf 1351717) (lf 1351717)) (node (lf 15369674885) (lf 85221546655756) (lf 15369674885) (lf 15369674885)) (lf 110016382146554406048989228) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 92369916723224) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1134993975838375966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 85222083657748) (lf 48933703852041) (lf 48933703852041)) (lf 62129856946281)) (node (node (lf 9887652997285959254020) (lf 711652306021744664) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 1008900880974020652) (lf 61026184060943) (lf 61026184060943)) (node (lf 14564368533) (lf 8781316786604770230280) (lf 14564368533) (lf 14564368533)) (lf 1007731)) (node (node (lf 47832446984211) (lf 954846689523990552) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407757334) (lf 963869282075787316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 1098959680723746836) (lf 8389402717) (lf 8389402717)) (lf 3391773)) (node (node (lf 1302683) (lf 1135012667535654940) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1135030259721961544) (lf 4094074925) (lf 4094074925)) (node (lf 16443613413) (lf 8560226089090658467876) (lf 16443613413) (lf 16443613413)) (lf 3227975))) (node (node (node (lf 1220741) (lf 98966985670684) (lf 1220741) (lf 1220741)) (node (lf 128104447402121) (lf 954862088324022324) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980237) (lf 127553751547936) (lf 13758980237) (lf 13758980237)) (lf 1990771)) (node (node (lf 9961593105864873598982) (lf 6641539518842936737816) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 62125695688749) (lf 810743595270570030) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568621101266) (lf 1044909887320358920) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 15973728446)) (node (node (lf 6715326495144419672198) (lf 8265105198911463276568) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 918834384642572342) (lf 1515577) (lf 1515577)) (node (lf 6510338127) (lf 828744798566613014) (lf 6510338127) (lf 6510338127)) (lf 3260709)) (node (node (lf 86441664369572614550798350) (lf 123152819290140) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362592287) (lf 138546787516494) (lf 4362592287) (lf 4362592287)) (node (lf 16577798375) (lf 1071984262045827120) (lf 16577798375) (lf 16577798375)) (lf 3244369))) (node (node (node (lf 10134610055) (lf 123156577935456) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 123156577386568) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412361) (lf 972868789379727398) (lf 53331750412361) (lf 53331750412361)) (lf 1135041812513980596)) (node (node (lf 1543675923) (lf 92369178198040) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 95665028399150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385241) (lf 76969035431948) (lf 5973385241) (lf 5973385241)) (lf 3449251)) (node (node (lf 18143619751945) (lf 94569274638364) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719513) (lf 105558351347776) (lf 106115288719513) (lf 106115288719513)) (node (lf 106389051217826615441096736) (lf 1098968476816801824) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3506479)) (node (node (lf 53328528777241) (lf 783713204097630238) (lf 53328528777241) (lf 53328528777241)) (node (lf 35737953509409) (lf 74770012135432) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315742763) (lf 9003074085033454960744) (lf 7315742763) (lf 7315742763)) (lf 3408225))) (node (node (node (lf 11342651529) (lf 963869287243235380) (lf 11342651529) (lf 11342651529)) (node (lf 95119232770189) (lf 783720900679024684) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1062963871671484496) (lf 1744981) (lf 1744981)) (lf 974953)) (node (node (lf 117108257235091) (lf 810731500642664472) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 819754093060210740) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 78068547059726) (lf 680011) (lf 680011)) (lf 3195149)) (node (node (lf 101715094462601) (lf 95665028186140) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558540946620442) (lf 8265105220901695832128) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990887) (lf 1107999865461932064) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 99517413531813) (lf 86866653675550) (lf 99517413531813) (lf 99517413531813)) (node (lf 15302557828) (lf 936833944040112140) (lf 15302557828) (lf 15302557828)) (lf 139104127590573) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p24181 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bdc03686f10fb61da43a586f30f221e9437588090dae019c2db8d491d9e369c1198d9503da16ec10e840d0436365c08f829505360a740058d031b46020c35b86b50396032a2dbc6e9100e16dc6cd81830bba3bf46ca85df8b82393a2eec6f10fb61da43a586f30f221e9437588090dae1f9462685bf1e0212f46ca8677028a07b42dd8e9b0c7e03742b9840d0436365c00585db0bba177c2a1829b08aa1ecc06d880d012a1bd404345b79e0a369c2db8e810cfa36546d285991e0f17042e74f058b7e12f433b8f038c823bfe3458da4846717040f88231046608f414a8d971dfe366a780c5c103e2393c1988d9b04660a546cb8eff8c660f841644ef78046009c77b4efd8b761bcc3c887a5081a12ac0a18efb87b2154c35e4ef980e201b40a780231def348c24f859b07fd3a5e0f6815b061e3a5c0384ed98096367434b8d9b1db236540f885c1047a393c1188d49065205746d380711d0e3baa76ccd9d1db616fc0258ed900e21bcc37887910fb61e943a58ef10c823bd63448da49de70a6c10d4ef183da16ec10e840d061a12ac33b4eef852a032a76dcd9d0096369c775879b100e1ba476d4eed8f463b7c10d4eeb8b6e12c42064ee987b23b9e2a981ca9dcb00342d2849d07fd3b8e3438da49dc319dc2e184389dbf1f6c3a54edd8296062c0c28d9d1a4612cc06f8126800f018c6ca85bb00be340c0018001000e0a6c764821b036a1d343c887a5081a12ac25881430656369a76dc0711db305b46ac44c7853a086a262c4c50a1a131a261c4e908ea130a76bc6410b4a162276ac1571ab13b4e2d2849d1d053b460aa8d58861700a40128ce4824f1034093830b0f4124860ae84b312413b3e2db84b708193b363ed86f08677060402d808086730ce41c4833a9d9716642ea4e7783d639da760c1ed1d813b260f6829b043602ec763c7471d8b1ffc3834ec38022003409f4ec18b62014c10e4ebf83da037c0a8830f043a3af6094874906171fdc388430786160e0c1834ebb8a5e15242b24eb98b36173a6bbc3d30d7919960a38d1702ce35da0a3c16502e234620a1c147002e050a330c0e30209183633285790cc1182630685770c113ade1c086be9d6b20443a9c7fd0ea51d563cc87549d67094c1554eb18b52084a757c4970a2d3ab632085a50cbd3aae1e883d504653aa61e783329d4f038c0a04db58f221fc20fdc1eb005a09d40fd4db38c82198a6d8cdb31b6a187c6d84e0d87960fb22b6c19f1c1a145a2b5c56d0a0e15aa3c7c37f0f321e3a3bdc8050ef53a9623b86449d4707cc12c80209d13012c7444ea199e60da40824e9f8622087274ec3c907cd3a6e2dd840a9d1b00a47464e9983e217142c44e97843a3a566f886e89d270e1c28b4e918476171402e822e9d1f020402c80d69d1b07ac20a804903f63a2e036873b8e76202437547678ffe1d9a3b1c8070ec53a167408e8500d91ef673f87bc9d13102c0368e878f363a1640386e88f8b20143e24e83806e0ffa740c1ed0e861e6c10e8669081917462de85d090070d2c6bd46df8dbe200a73fc8070f3539f60f581fa92a326444a881d7115139ee2de85ce9cf31c0439e4e7785ce164401781fc9ceb1974357410781c6041a739c3d9039539c62a983d90d7d37e61e88df89cdf153c33986bc9cdb06641e18113037939ae0cc83c5017206fa734c6590caa16220e5c19f0395399e1e6854b0d7a170c1d7853309f31ac42f0810c8873152c7324435886a13e421c4e65879a1afa731c4b90f961cb2730c9451cbf1b0c4a34e5d8a721ac2086c6af0d6219042cf858882130424008810c87e307bc01a85a705f2090410843ef87e20e041f74e5b807e0fea72cc6eb0db3002c36c86d69caf179c2164717900a1c5a72ac3d70d81394e2cd83f89ca3167411c85d29c9f07c4193823d046139362c881fa89470f4c35d4495892a128c28b4e4b85b60e52724c2d30669391e01f84a70215391607181448f031fdc3c04e4383de01040104e4188ea145a71fc8090e151fd640387f49837306c28b4e3d8b5201041fe4e3b90121cea71cc6410ced38de01e82ff0215024e0d180929c6b15042a38aaa9c53006c0a447299c521ca2719c6e10e5d38c62d186069c5f08cc2e285c70d8138b60f882329c57038c09f4e29902e1f72713c25705751c063ff87009c4b0ebc1f647f38e9e1ec640b87b08e1b1fdc38647758ffe1fca372c6e50ee9388e1d986b08f93205c3e447b78e3e1f7a370c6e10f6d1d4640687508f9f1f8c3e747cb8dbe1f2a3dac77b100a1ed2710c76f100a1c8270fc76f100a203a70ec6df0ef60c6a70dc257057117662df85ce8baf175c2ba85d890271b8c40947fb8dc21fea70cc36519e1385e0f981f50729385612b828e9c270eec6fd4e118f2a1c7e406871e9c1f07fc1d882889c1b03a40e5476d901a1db2705c2cf05e1382626684730911381e19f831a9c0b11cc25c4e0385a6380612b83b1072937fe0cb852d035d37f61a9834f11fd1b9e37387c9097137ee167831a9bf3067c09681ca9bef16642e74df58b4a0ffa6f9c7391be3201c3a147618dca1d823aec7fd0eb91d5e40b87569bdf038c01041cd833e07326f6c475095137ae3c98de9902e1ca2398c7e30e6133ce1b18cf187560f9a392c3b105151b8e371872499d733c4675862319e5379e2c1857d033e072c097812d0ced) (q (ReplayFast.packedGroup 6 0x166465c85bb1b3e19e46d38339096e3afc2078d23030e00cc1198d0308a639ec6d14233861e367c2e78d590b0216f40ab8da302520a7406e823311d919e62ec8d9e8b33367c03382490bad13960028d9f08323c2465c42f5893e1a0a118c8170f0a0dfa098cd9f024f170475c40078b323bfa002c2311b3e1cd4002805d1b2a01646818d97053616ec02d8d49008635640038d9d02b2049a003cd971a0635646a481b7053616ec00381ed048e313c098814d1a463c4410f830d06de0dc417a83e1879a0fb2098c8c3148e23c2003c3e11db900166cf82310e6a32e46728d950b7604c40028d9700be340c021806b0e86201c374806d1dee001c6ce406b83da3bca002ccb91a923b446728d491b2a1cd402186790b763674259840d0f36201c3e886e9197200140358315004e369c69184e51ab119e665c8ef7008601bc37986f10f221f6c3d2874b008635246728d950b76103403281310b6e048c06288c28263052c6728d950b7632e439a80430d6a060c098817d1b3a348c013806b0de61e443d2840d0cf23bd235ac14b19ca36542dd8cb90e6a010c6a486b51b3a12cc206879b100e1f446ac818f1b4213966ce855b09ca1a2423f8da50b320bec6d946b582963bdc0358d490b761bcc37887910fb61e943a58ecf081a369c25585bf0d6a16dc18686770af2175235acd490de61e443d28ecf1b4e16ec20686f10fb61d2c6ac81ed06d216dc10d8d9702460a746d186b70d6a072c1f189f2948f0f540e347359d2e017402d8d491b363b546ca8d9b1a920c3c39a8a469e3316cc229840a9d2f3a5c02f80d89e2f160c30e4e979a9232e46cd80431e2e16ec74b4f1799ca365278ac30f0b6d339603080d892cb0f34679433182f60202119c0c3004108c61198cb91b3e0cc4118814b048e02040188ce50066348c6ac81a512c93a1602b85b68e0f15342b442319b3e08cc65c8231066119e625584b11b4e120e2df8e38824f014425981b7081a049c3cf80090ffe1c1c05d4231848e08c46a4817f010200cc018879c8463091c1188d950b76015c33c8ce509060204019879d9a4633946ac81a51151120e0c5818500f236746918d590966037c01581a5081a1e74404870b01f611fc2418da50b320ffa33cc031019a02046ac8d03036e3b72118c1f10b8208c476583290cf10cc66cd83311d0a052c04080331a4605846ac4e85847e36547428d9a9e27127c0834e8580ae052c76a8d491ab205840b78d231b3a038c78985b700e60c347428da69e2716ec02b8f118e9a1e443d2840d09563c3624f84f09e17102c342c0bd1d8a1e7a198cd9b06623c2c6a48f0d0d093c3e2bb861c8d0b1a1403c88d89e1b08fc6ca8ce51b2e366c03d807f1e1a340c6ac83df121e3c3c1c4838103860f1c4848e2b068a0c0447f4f0f9b36365c6ac83df121e33cc4548661034a348a786c5bb00ae07b414d808504363b243a2874d036a20243c886d70f4a10342558ea70282348c06e802b0015291e6ac8d9b1b2e0f7c5238f0f14993c2e2eb8735821e366c11f8d95061e365c6cd807f1212356478783df121d0cc60188d9b06621cd46a48f0b0d090b2610d82c90ec71d8c3a1468586761a146ce8da70d2216fc7658da49e1701fc6cd8d971ab20f7c6ca890f019a340c14d88f107920f9c1c282b68e6b36542dd80571b360c3c2db874d0e861e4440387a50e6a103425584b31b3a3c3478583d3148d3c366ac8d9b1b2e0f7c7864f0f878e0ccc1c183e69e1b01fc06684f31a0615540db81e8866300c40f8823f0b8208c47868d490662369c342c33b0d0a3672786c5c1047e07c4118822f079e3c2e6ac810f189e033468181c7036e2732784c5c1047e1e82782c8070e1d3c0e25e832b028501ce0f680729e0311e428b4efd8b02008277cc3151d9e16dc76fcedf0f453b6e01d8eda9d0b12f40a242339b3e3a141194ef18b821752775ce8700013a7e0258eea9d0b15bc0258e851d3d3b6e22483fc9d3f162c2e74e858b8216fc6ca8da71db63bdc7424e4f83e208c23d0c59b0ba919f633e8d9a800b012c259840d0f361e8440387f70dd21c4400246799b4a19e46d34e459a4616e60af8d58800b01ac002812880e716e474f40718bc2181a000c071000201ca3f2c5e10c391a5e0be8e44861716f430e42339b3e0c2c119463f812a036a185c5970d2e366c7278d950c7e008c013830b1dee348c6ce84490802129c77a463f8b7607b40258ef904360a540368e890dd61bcc37488090f22201c3f287a51d02369c2df8ef10b0618fc2b986130c3a368a77cc04b0e9a1d0c3c888070f4a1ba4206807100da136477b8d9c9c9f012c0f885c11c9e08f46a482310652369c76786810f36367440386e91df11a5e02586971b3a3bdc03686f30de21ba43c887db100e1e943a58efd1b2a16ec7408da70b7e3c0c7784efd8b2e3c1a76cc29d1b2d36863408da68f071c7c395467d8d2e36721f0c1b71ab108ce6d08d9f00963b6477b806d0de61bc43c887db0f4a1d2c119830d0b6e36541f08d9b06520c9c6d38ecf1a910f860258d9f1dee01b437987910f4a19f46a48ecf02b61bc43ed82330f06369c6cf830d07c2365a341c03f07fd0f8634583e11b4a0d542cc864105c21274331467d80963bdc03686f10fb61d2c119830d0b6e36543b48f010bbb1a0c6d345b783da16ec10e42338096) (ReplayFast.packedGroup 6 0x27326d1c0371b43166c1fe415782ae236a3d2c29b0f49367e1e581c6971f162c1fe49ff971e27fc6cec54d0391366e06f802b010a1b626cbc4a71be936562de87a0887f022c21f8e5688d711ac6274d058b5e102a17ac04f05e924862d8821a8f7b16bc31c840b08d71ef42354917809e0a6c10d8ec7017d205e2cb85ce8e9b1d34627480d8b420ff2404cd950b760a6c3a648078806245a402c54d03991ffe228844f1a091e9605e8ec704351d363d2874d04351ff62e2822e8fd322d40f0891a81f705ec07d47e7809e3b22385c19f0e15171e2d985c68fc7106449047db83e238ba3ecc04505e91f56024806a8fa7015c77c47bf83d639320a3c16b028d1ee67338438835f065c0d741b9833206e20dfc199037d1a9e34e86a683f307ac0fc41fd83d607f20d8c197036106ce0cb81b2835b065c0d647998682384a0e0c199038106f60cc81bc837706640dd421b83da086a043c799010d1cce3cc87328e4f1e6439346f78fc61bda3c8c7e30f711c6e3f1871a8dbb1e4436e46db8fb61b6a3d1c7db0f451c0e3ed87028dab1ff436a47ad8ffa1eb2070c80501c11dbe402876e8df3203437c47a9901a1ea23c3c8170f0d1dde40b87768f1b1ffc3df47378ffe1cda37fc8090dfd002e403800a8ae71fa42b9478b8fce15ca282c7d90a091e263ea85048f0f1f4c282437f8f1a0dfa384c78906fd1bee3c5837e8df31e1c1bf40e18e120382043c6fb010d1bde37c80868dab1bdc043400b8daa002a36dc6db00151b7636e800a9b2b16ec02b8451081535660288f189a93139c75d4d2388323a7a681c1f11d5533960f78eb0997307c474841fb8b2607ea627c0571d3531362a58eb695ff151c7354a478b823942075c1a101d509860f98260845f07c4117421383de084a108c1ef042108360f7820c841f07bc107422d83e208b216fc1f505bd082e0f7820a8393067c0e441cf833e073a0e3c19f038d177e03185de92130f4c73748f1888e0ff23fbc38f07160cd23ebc475097d0a4e0608020851b0a341c282928f3b14141bf879d0fad1fc62f086028fa3168476d47c3879e380a3cec7e30f191e6e131809e8f0b06dc45c474d8f221d3207dc033020d001600286931b3a00147718ed301f51d0e3f787118c6e1732387c03706751c2e0f88eab038d1bd640687c28de338441f244a5894a3aba36bc6250b9908760f6821c8b8f07b478c82a51dd903ee07d8d968b6f170c3f240fb81f61a4c00244c7804e059c0374493896610321b8c1ed098d0bd62d8806a81f7367465c804b000a106c2d780fb0b8e124c6ca870b1b360dc4255840d0f461e6c17a87db100e1d2c37485b7061a0dbc7688d49097a369c33d8da505f6348c013806c86e31c2c6cd84931b2a171c65c80fb0dae35241b88e450b8e3c321b8c005083600040258005083616bc37886e90fb6201c3a58e810b6e01ac6d3830d1a061e141b7837103861bce1d583ec89271c2c6cd8cb90dae124c6a446d799723b442e38cb9000a106c07d88d88b8f32e40258005083616bc626814b05ea103420585430e221bac37986f110121e443ed86d70fe21d2c2e38d9503da086c035829d052e1c2c6cd81890306348c6a4802701be036c0058095084e115404387b3101a1bd22e3c0050b5e1034255870b1b36060c6a484b71b4e171c194870f1c7217342c78da48e23052c002841b00011c3e31b80048e171a5400245b98bc6145a07dc0050b92093c07d8d49049632e4249c04b000a106c2d783270306018c249870b095610343cd88070dd216e4691806d00463c4a385c183028a038c72244938096001420d85af064e060c0318c4f05ea242420684ab0cd2124c27984f1028a050c6d3852f002203a42a685c70cee145c2bc879d087e0ff207dccb91da203ea272c6f31b6a173207dccb9000a1724127824b01f60c3427245dd9b6a1bca272c047000a16bc20d82f51d9e10346d384ab0b8e38e4771449383123c3217ac00508363baa07dc4931a46037c0138047000a16bc20d82f500de0d9c1b483610dd61bcc3748d5916662bfc4048791100e1c2c3d2870f1d9e10340928da70956074c2e38e3901f619446d2449383120bd60238005083624241948da71dd63b3a10fc18505e904a62498516800f14d42544005800a32e400388ed1b3d001e0948005197201746ca85bb00b2340c02d8d490086367c6cd8f150e9a1e443d280070b7a16fc6d18da708a612dc20740079b36367c00385cf1b3d00160948043000a367c20c8d9d1dee08cc69185dd0b5617042de8d951b4607b43a18d9682633b7c2074129800a367c09887d11b3a10642728cb91b2a091c01b87a103da015c2dd80810b7a16fc0a5817f030a368c6d38d491a4612c406f831502521c443fb87491db2087a382c8070e091f466cf87d111db091c2eb47d19b2e367c65c804b1dee08cc69185dd0b5617042de8d951b4607b43a1c29d04361d0c40386e91ab2057c034467d8096053c06f867c8ec71d8c163478583063c0a39ac01b019519f618a84b71d7a16da2eeceb91b3d04c6098867c859307b41644599830e0bd601980808467166c17a41818e86201c3748068826304c42cc8cb90466366c2ee8181097a13c427986b58a5e1a0e2a585688467367c2cd82328cf3002409242338262365402b8d9b1b2e352478a87490fee1c443a687910f4a))) (q (ReplayFast.packedGroup 6 0x36b469d859d0466376c0b887110dd2000420f88f11ba11c4673f87108e7f00d466b8dc51bc6011439f86eb0dd238ec6f885b51b5e17045238dad0e9337dc3868de48e2301346ac45b58b6a1f52386c2e90e1902f601a8cd71b8a378c14f8045004a021439f86e90e0a1c4405e473f806a335c034817102ca376c1198d3a8e23114c6f1470d8b2a07f2316c4290bd5166616983368ab31cfc07e44f39d9a01a2026c03b00991346386874882d705ac6c7433b8a661ac2187c06d1d2a086a164c5b3030f113c74441578b3a1752098c15f1b1d03ee01a8cd702b6053c6e382f71a75013601a8cd7082a3a5a01ac035006203ec0988dc7031601342d785bb1bc236bc123805d0101013601a803101f604c46e3818b1b8a01346f0824701a60334040833b1ba234246c7805d1aaa11440db89171b5d013601a8dc509a2013402e80591b5e342417a8df10fd605440698dd080a71fac388404d806a00c407d81311b8e062c6e280810476034c0668daf1ba234242098808806b00d40988dc7047636bc6e281871aaa014c1238de10b6209046d68cf9005a09bc3df87391be201ac6848e3b0fda13440ab4035830e355467c8dc5059237440688d091b1e02140db803500ba36bc2dd87e6806b0b246e880fb0262371c0c58d8f01a234240c38d5519f2371410f80811a7600d40268dac8593115c07d81311b8e062c01b8e8e830f33e407d870f0262371c6e28241048e08ec6d68de11b5e16442d8863b0e7238ec6f887ed05ea34240abc0d11ba2054631c84130b9904c60ab81311c9a0cfc07d859b04663c24741870f1a7636bc19c84ed1aaa054418788d482af39346e28245047e01fc6d68daf02ae34240668cf9051a09bc726859901f5055e3cf8dd113463714027829b1b1e0f7c31682c882631e7c6e880fb1c9a268c6e285591a1211440ab823f00fe36bc279804f00d612ac09841579b1e39343cf8dd101f61564684845113460cfc6e28c8f01ae00c419d8d5502ae06dc03a8187122e34ec6d788e50b821c2c6d68ecb05ce0c1c4e44559819a33e402c80fb1c9a37142ac824500fe36b4146826f0b3308cc6c78cf91a7605840d288a08ab333e43cf8dd101f637142cc85591b5a0a341378a251452117c51545599b1e33e469d81a51c9a0cfc07d8c8f11ca15646d78d5506720c3c4b0479f93fe378c6e2879f1b5e268c06980d119f23424042804f08a61e924ffcdc50f3e36bc72689a30b7a175c2e7824501a603442c58dad19f2342431d804f1be601aa3cfce4d047e17043cf49a3934616bc6f049a38b5616ec6d7823f0f3f3b2c3458de4817f02fc6c7463b805a09bc73e462d8c7637122acc035048a0cea268c0fb0b1e3b4c6f2441d8b4e08420e4c3b11c2903ee0e4841d01f636b401a8ddb1b8a323c122859d04220ec44728daf0b76015c2ac84111ba238f406880d308da342467c8e150ba60a6c04285bd1bc6114c05e8ae71d8a13443cf840e8ab303ec6d6841d048a00d42ce8211076237142ac8d0900b203340408d8f051e0e2c70c862d1b8e0f7c526462d99f2363c07d8dad1bb60bdc0bf8d3b1aaa13140d284b31345156664780fb1b5a23946d7841d048a00d42ce82110762371414d85591ba2034c70a8a308ab3323c07d8dad11ca36bc122859d1bb637142288d8f0ab211ac31685d30b7a378a472c245006a017473747bd8b3a083a20ec0fb1b5a376c70880fb1b5a00d46ed820f0b3a169c7018de08527380c6ed41c99bc203ec6d68ddb0d1a379434c83f11b8d05ee71d87ed0b9903ee6ed817b01a2374406681f7051a371467c826f0822363c2ac8059006e2a744358a9f1aaa289403f88e502c634ec1498d4901f505ee684841d1ba2034c67c80851b8a09bc01681f7051a07246aa805b006e376c02887bd1bc2368c21780a30dfa1c0c6f887411cfa07e42b7817b00d63a4404047bd8f7e16bc20b8739144a39fc03f840d09b2238a20ecd091bb610742ac8d8e883b01442288ddb1b8a10746f0841110123a4452c441d9bb6371420e87bc839334246ed81c91ba2363c22884110ab206dc08789fe953b043c6ed84c50966104454e48e59ba2104447141c9821e34240fb8ddb1b8a034c67c828d1b1e09bc0ac81b7009a34ec0e4807f030a371c1ef89c51b3e288a0e4c8bb11c607246ce855111ce1344472404d810a09bc016804d03d6037c0d2809f00161bf233cc04d0e0a3c1433c80ba9d4f14342b243718b760dc20bdc17b02fe371c1738d3a9d3f013c14d85b105913a6e2238dd09d2f37442cd88f09d2308fc6d74e11848209147084e818c723742737c5c10b3a39ae727822f04221f0c1074e678b520842728c5a9041d393634a8de09c8b1a3c6e34e398d0e3792708ce111bc11cfe386873e94930cfc19c830f149138be34a8dc69c271a3c6f24e118d32371a701c68d1bc91e363bc831a8e9b16ec02b829d089e1d32234c5af0826102c3cf8e7f0f1a1fac23447fd856a1714716429381c60a4c753449b856a1ff2094c49b0251124e06f81510249015602a84929beb0d7c1f3468580a2356414f86849b6b0b4c18049418afa180a05fc04d017d1e7627084d3128102fe0db80be83570f4c1ca41a9835206ac3ce4da78a661aaa190c321028920260278808823b047436c4da587b22e3e2a981cc88d311a42e6842f171d236646c8a5d022a) (q (ReplayFast.packedGroup 6 0x36bc01a8cd71a1201146468c91014233e420f8ddb0466127c6f084691b5a00a4151806d08423a6c72d42a38b2200a42d880450dd61ba471d8df10f7e07f43ec8921043a0b3c1cf82a1054608c43a7827a88d30abc01f841f1bb6127c2d483fe883f0abc01f8d970d123792050c2af007e02846f08d971bca129c0508de1055e00fc6cb8de50b1e02d46d785b1006a335c684849f07fe16a46d6841f0e8a1f546e2441f806a335c0128e3b0e1a07f46e382e103120422168c57f1e2d028615782331bb600d466b8419016a36bc2dd859b1a120214012803f01da07b40228c8d19220ff42178a290dd61ba437f86d91be239fc05180a104363a1402a840d074a0a8415182d1095a038438442fd85ce07e2157cd3b055e378417e8dc4865b16a44d142fd816a36bc01a8cd7004e342417dc04505ea1d2c76682b3883601b2157c04d050716f475c420b8b2a0bac03480bb8e7607f205bc03d083d02d605a8de1016e371c11e85d6816f00d466b816b016a378405b8dad1a1201342e280ba81f715440e640b7816a378405b804c817700d466b8029008a01a43758e3b0e9102de2ce82390ba102d601a8cd71a1201342e280bb122e02d40a580010dd2363c05b822f1c9e0a5418680fb1aaa042c71740fb836e19e205bc917006a335c68480b5029600043748e7f008a00342d7840b08a2374405b8029004a36b467c85a911e102de2d78917006a335c05a814b00021ba473f80631aaa01542348dda816b02ec01a8cd7009a171464780fb1a760bec6d680b500c6042c1178e4f1b8e0acc157832d02ca0e5401a8dc51b1e03541ef80390506235c1d5820a816b245c01a8cd71a12011407d8d3b004e01b437580bb009a35540a780df103a1b6446d80b5016e22e446982b3038d0bee48b803519ae34240228dc501f634ec013806d0dd638ec05d804d0b8a164473b81fd0f7e371c170810b1aaa053c46f82bf11a60dbc114870a8217018c1938e4e81f7245c05d803519ae342402685c5008a323c07d806301c608bc72782b3055e0c9c19683951b8e042c6d680290b2201b43758e3b0e1a07f46f282e11c8d042e01e82fd0cc103ee01a8cd71a12011448b8d55021603ec01f870b002e041207dcde50b1e0b8407d86eb1c7613cc0fe82fa89e7379401a8cd700520bee6d682f71c8903ee01a8cd700da000401480fb1b59042e6aa80bb006a335c6848045139236b4014859102160b8417d81fd1b8e1d040ad84f2821700fc3c28d55006a335c08584a11bb613143f149c9807a169c17f82108f0b005c385cd55017600d466b804d0b8a34246c7870b02aa1e123a1c93308b62512382c03b07f502ee01a8cd71b8a342405d8ddb08d200a40128dad19f208d471e8dc7088e3a046cf446988d2162c2c8858f139236b2234c03519ae106c2d78d09008a37140368ecd0e8502ee01a8cd7083616bc68480451b8a11a43748e7f00aa3554031840b08a2374420684ab0e0a1bac71d804d0b8a1a646e38235064e36b471681eb00521efc54e829504c633e401d84471ab2037400480bb036a05226cfc03519ae01143888dad008216a41ff849d1c25356636c8083016111a601a8cd700da0004014817108d236b254ec5910c75291e2d48041080123563b382c68e2316bc20d80290b22258236bc5e904c116b602686991bb6187425082938b0615dc331404d809a00d466b804b006a335c1498cf90e221fbc7668a46809b378c388804d1bc223546d685910b5a1b5a514c02513ff011403648d59bc601346f086251452376c46a8ecd0fde27fa514c8d50dd237c46f1803519ae28a46d7804906e23712514ca2911aa3b343f787111bc601346f085ad0b9a162c2c78699008237946e382f9046a084246ac03519ae012c388803519ae0a4c46a4a47804a01b2514c04d1bc2378c3148dc493ff1c446f1804d1bc216b42e6858b0b1e27266f2849d134701041ff496189ca01b248bc0350836335a388c03519ae013420d8de0852701346f0803519ae106c14945598ab207f2313c03500da335a098c0350262335a234c2351b8d0a4e6f1804d1bc216b401a8cd700961c4474480230526374431384688e23114c2278d09019e3742253c68d1bb50a4e01a8cd7005236b42d4879e830f129c14940bd8b361e7a026c0bd1b8a378c01a8cd7191e012c0c3804d083233e46ed8025046634ec48b86eb0dd238ec6f883711b5e170403088e51b5a09bc31d81f90b2a0b9c3884917846634ec01a8cd719f200940988068830f378c2d9803519ae012c6e2859b030e36bc14e874d043637443a58ecd0f3e2356036802519f1061e6f185b3006a335c02580bd191e01844728dad11aa00a40c38dd091cb010405f48d58b361e7c67c8dc5006a335c6d6802900da1bac71d828d04de18ec0fc8a250b2a08f46f28dc705ce34ec3d2c03f1b2d1e7e01d88f08e7f10dc3d687888e23371c6f2823d1d9516d62ca863a817f08e473740bd9b8a378c01a8cd71a120a7c05e8dc70e2237c438285b51b5e177c6aa8453017d1c4605e8dc70e2200d466b8dc5008a378c37486fd00da01a40268cf9010a1cfc69d814f1aaa16cc22985df0f4a36ba39fc04d19f21c442cd803f083e0ff46d6842f04de028a388c03519ae008c01480271b5a34ec20fc2430b3a0bdc10840bd806a335c6f180bd19f21cfc0118029004e) (ReplayFast.packedGroup 6 0x1ab4055841c8f0b04942b547818a9213ac2b34749884a115239bc10306091cd603080208e1b192c3268b0e8e13052c38483e10df51c2e71984548e130eb437dc9510df607740e988c28df7243c0e889f28def15346fc46ef83aa074c5b24697875e109a31ac3d50c6904960928689875a0f8233cc0f1035d190670f82f0894310e4297816b079a152c35e8ee10b863c5a249c5f513850496092847787560f82092c46d024a14cc1d786af0d62167c30385850f7110d604e8434884f0f241f644238922145a0bac119063505ae2a48426824b05d4236860902d6115c1e6854b0d7a12845d289b3024a2c8c5df85f5086a2ed4297856709ce124c3268ee10846190423b8c8b0a2d10d631383df0869189e1cf8523013a155e07b81b28943152c1e6817502d611b42508b4b135a2c6c5d882cf032e0e9429683450d3a19342ab87730ede1b8c40786a70c4e06cc135870907860f045058ae30c6b0324402462781e203dc4968ba90ba713b42d6c52f0acd155e1d282f101e224b4282ca67096b0da41f744a18a9605d422b84a1084a2c4c4c38b310a560e9404e85f5086e1eb440886a70c962c9c297856709ce100c59544a1884a05d422b839f0926270c295809d14f20fbc1b4894901e206cc39187ad0865126e21b83df0365124e2fa8529073e193435388110f5a10c2213c4e70acd05d60b5846d15522a3c5508abd150e14a416783a3145a0f342a586bd07de199c19f836911d225e432684e301e20bc43b9876d0dc61c6c40081af0d3607444eb81cb021e106c0ba43dd8ec21eea0b5c3c703d205ac1f683ef072e0eb41d7835f06ba28b423688df100a115c53383dd12d629b453c8a430a5603c404e84250bea06bc205c43707bf1eb439143dd92d6237c0e889d086ab341c6c081b71a9d0c4e2168516858b20443d6843683531c7c38a416b88da033c0d4816a84ab00fc40641e9878e079e1ab8cf083530f1c1f683ef07560eb41d7835f06ba18244b588df14c2290c5168a790c9a03c4271809d0bea33d467b8cdb094218320c3c5f514f105ae23683ef06ba299a0abc221056d04c61ae85d6824b2ab45d2809d136504760e889a681f30f1c6fa40a5809210642dd806f1d0e1032026c04500d1000639d8000806b013414180348143017c6f740878b76086a041ce8b0c7500d601a8cd70096126c6d68de1006a335c0418023004e34ec2d483ff093e061a041c03519ae378420d85af093636b40ab80a1009a189c37586e90dda37c473f8f050ece103409880f9021e01546ed8087124236bc03082b5046a047c6e28dc7061a1a3c6f285a7010606346c7803d05fe0f7c10982630589020e0508083036a124c0928d3b01ba0292041c823019622f4041811c82b71b5c1ca411f80c21ff2052c4a11c6d021e24d8dad1bc2055c6c780871b5e08d471740879bc216bc01a8cd70836189c3748e7f081a03e425a8df10262102c2a18ecd0fde1bb439b86eb0dfe0284059804d0c1e323464881ed1d0a0f041898123023e002c21382551b8a021c0d480a4810f109c04386f70f7614141bf84550aae0f740f440f99b1e02846f085af006a335c20d849b1b5a189c3748e7f081a12ac6aa8df102b636bc742830d12420a540f281b500be1bac37f8e3f0dda1cdc76687ef026205ac6e386971a7637140f38cf901f2022472140f999f200d466b8df112420a5c6aa85af083639fc20684ab1d0a0c34050805f1b8e1a5c69d83c103da102c0598c8d01ba002c21380870dee033c3e3877f1ba20c6c0a882cf0b1e03e407e81a7099a11cc24241e7834a02920f2c05f0e6a0522052c03519ae378420d85af093636b40f281e705820af42e680a50b1e134c2178de51bb61274523416b806a055c19f824c82b7028402f849b1b5a00d466b8de10836189c3748df10b5e39fc20681310dde1e0437687370dd61bfc0ab804d0ffa0ad411a8dc51b8e056c69d816b003604d4065416b893636b46f0868f1bca169c18680a100be07bc6c783df06aa0b840b58cf900720224010416b87be06940f281b50196003c041879b0425056e24d8dad1bc2055c11a8dc70d1e379402680a1056a171417f85ac826312ac24d8dad02ae00d466b85d302b63554098823502d504c601a81571b5e0934742830d0d2e04c20adc157006a335c0ad81191b8e3a1411a8dae8ba70284030805f1b5e355408c8e848937378424d8cf9006a335c025841b1b8a129e0148e8b1539126e01a8cd7009637840508dc5019e3a0438844698aa2072a20fc7fd056a04f4065429985561d7437d426d8b62164431c85cc82af055c6d6804d094e37842de826d0b2a11a2136c04d094e37846e280a1054636bc2dd803519ae012420f81571b5a00a424d8dd100da1ba46f8821b052e0a6473f840d1d0a1bac71d8e89089a07b40598c8d19223a340fe863b04da0af4167870906fe29343bd86f707de002c19f811f0635126e02685bd0ba6162c24d44f38a961af2253c1571b5a1644253849b1ba1129e20f863514c1126e20f803519ae055c6d68029009a02841518daf009201b406786eb1b8a33e471d863a883f00d466b841b1bc236540264157809a107c0ab8de088d33b2c6f2441f9c5e107c17c8e38883f16a4020821082d705ac6e34131826234ea157c6e10f11055e2de81568547018424d40b58b06198a050c2af016a)))) (q (q (ReplayFast.packedGroup 6 0x1cec0344001806e2f8401f8c1f18d6059c0208c49000207ea04fc86d070e0e4c147809f03f1101e0cf811d188107e60118041006e00fc60d8c5517d630940fc8023009601a40af8c40880b011c0a7806883f3301437586e91c7639fc73e81f9153a0bf42b7858b0b2a0b846428c791916101c2028c82880f0e1c24e83f91cba1832202c04b0832059c6918a25081a238c64783610956120a093c0850145027e1c38393051e21b4093809f006e315c5ed803f17aa2f64139819f023a069406a8e3912ea0a5415a8407080a2f7410d8df303f5027e04f812710da008c27282831805027e093886d00461da4025809f09ca305c71c8295056a31842dd821b0e8a38ec0fd804118a5139602586310b1a106c2d78960813f012c1398023010a1394020803f18a6308c0f581fb0e721cf43a0800b0e023b3404f80ef00d11396318858d083616bc2728a288ed30a0c093ce11052a21b409387691896315e01b8bd08ecb38ec3b24c4b8c4609cc16387651c7607ec5edc041006e2f6a3b4c03717d9049e1c9838d1c220ae414a886d004638dc60d87690b2639f439e8767058e18c43118127190d1da60118c1b18ae188c16387691d9a00fc60e8c4b009601a2625c1a1033e052c0b2814f189630a4193813e9c233844723c1a3033e032c06a4e4580920dc2708c03710d9288614e8a2098cb143c1c686be9837306c7088c04983709bc1398c54981f303c14f829b18c9303e28a850f0a16144c607829d183538e60d1819f0195387e0658c1090db0e1c1c9828f0342068c0cf8e1f18de2ff471b8c4904ea00840f8884d18b607ec39c85bb00ae37c410d8295019621b405c8c109c6f06840d18e429c3f387c0d081a31c6e09c41398e4317f138de1c38393051e387c0d081a3004218cc4374e1f9c3e06840d18c0518c600840f7857b0b02315471b87451c762a742e78c849c6f068c0cf85bb00ae01ac10d8eef1831387e0d081a303e20082708c27117f106ee08a81ba9aab14dc1d98e749a0f02740d84cf984420d841264ae388b6147404e81b107be2b8a17fc5e70a2d04ee2908678826f04dc09d802084270bfc1094ae38a3a29b2554c6570cb6162245ec3d10aa204f40e5457f8afe15d4331412d87a204b40e347cd8dc21f3237dc551025e072a09cc3d10272071a240c5e30859047608e84810df51bbe23984cf09110b1629482c515c5120608e8d5509021bba408c39b057a204245cc385070222f2109c5a704251c262a786bc890304746aa87091c22074c54883a511721464298853316ba2da434e85f509022aa43538d07101512060e98a91117214642988b5d0a662da42978b61090215aa408c25304f512062fa869d013a0e940cc845716be151c21284370f4e1ebc3d687870e4e20440d9848115c522e671b88b903a62a4429583a5033213b42758b6116c611cc2a28e1f16d21a742fa864b0d4e33e44054e1f95220274295842f16ce17cc2a58e031c3e115c5818b5f0c4e102e212840a9c6f074c5ae846d0d05384608e8e109bc319cc6f04e2f8cce1af2715c6cf17211fde11087f70571387e1d986b10d5e167c30386570afa178435f86b907a619da709c3d70d7d384640089909c0714cc3414df58d8e2e822dbc0cf0575047608e85b71be937de3268651172d37d625a8a609bdf0d7c1f74de58ca60bc26edc3af01f1371e1d786b08b6f04746aa8dc71bb61b0c25a8a63084e14cc35883cd0872152c2db86bc9bc70afc12985f3013a09ea6edc4b51bb5378609983369bb70ebc3618a6299db33b40d28d2a9ba311b42b54dc79b8e0ebc6cb4dc79b5e0da46e381d514bd371e36689a49b8b0da474e4daf879a0faa6cbc6c30d9a2e7a1eec0b905570aac1ee845490870f2470c482b874a189c3298727102a2b8a05ac59f016a181a3f1c32700c638aa08ecd551b2e047441581d110861ee43f1482b90561ee436189269b5b0eac213411d9aaa04744924d9f81722542398c731055508362d1820c9b2f365c45481d51245365e0e881d91349363e0e087318e621d7a6aacd55140535665718813036505ae297816a9aab35543618a049aab1e2c4f98d4f875e0f8269dc253057e09ea571c5f50a521a9a536c425086d299e23984cd097122262a485688e132224384878b8d9e280a36dc6db0f15293603c80da862711b418948898e121a244f943e786ba0f9a411c36507dd1c26384868915c6243c377899114da132c27584ed16c62d84239852714ce2da41da853311121e9c3e0854b0ad21ac4357845708da17b43238b5d16be12242128822911322243e48a4d1666342629983b50a960f4c35886bd0d7e17ec46d4d0789da2d842758b6308e615140cc8cf98f0e10945af4cf188da14c42b24c8d8156323266bc25707ae0aea536ca6d0ddd324629988b8991b029c0104ae383a620023e3c5a107fd1b9637287c6955b10942184aa98a5e14cc5b0864b16d129b645c853311ad299e3618b66949b132c27584ed16c62d842a281230cd238124e4c52f09da22e24d1c6c516d125461e18545024619a40e0831b12431dec39649178b4a0ff245ec2231179236e2e1810c91af2d9c469c6c316d122f606382b69173152c2b34823834a10da40ec7270f8d200636789a68ddf1bbc4c881db13491ff62a380b903811f8e36189a88fb30eb4213479b88ea130220ec28f0516) (q (ReplayFast.packedGroup 6 0xa4418482eb18de0adc14d8c1b14f5111e11980bd07260e1c223828f1ca1111e1c983870722090c147830519c91036223820b0002003404f8c7f00ee103405e88f10b52092a206c001088e01dc20644478166082c6318393071a067c63782b70536173c4e3420b880e0004021809f18fe01740318beb1866106c20c8c85190602f42cd85c104663b946028c25191600940a785d50472082c62a4001888e00022cbc5a512c1111e04f8c7f072606841c381a31c8600ec2238762813f067c620811d0b2e306422886850d2631541c38391033e104c2088c8519063b4c1198c8b0612309417589e310f606dc04f805b18651d8e14580b08ddb3a2c73e45978b2e301406686858d0a2faa349c4070d2610545f546938b2e301401c8413190a09143de80af1b451a1620a84068c77115c06c45cf836e31022cbc4070b9e2fac04a85968b9f115c28a850b012a112c0cf8c41023a368c2098c848b2f115c28a850b08961084642859b07fa0034000458b8b1627d40e889128b1707740e988c68adf003406544c780c2032a227ca5312d2074c4e7431594b228c405c89cc858f104c60b429d88a228ca077c00517c210345e9806101de0a740218beb17a209cc1418bdd17c22fb40d2c62303490a760778005081a2f4c0308bdd00be2f841c9838d0b2e0b1c5f682b9053a176418a42c78fde03ba0d2c29d0ec60dc2077c005081a2f4c0308bdd17c22f44163829d17da0a545f4805f17ae00341c98387033e2f64227828f17d609cc318811d082e2f9c5168979049609340d280ef17a9113e26385e10fa618742e18bf0858f2f4c0308bdd17c22fa42dd805f00860064006821b0e8e37c43b387eb058e2fac0638315098e113c2dd81510e9a163c5f68bef0bc2170c76b44c78826113e33e8be4862b2f5c5ee850f071a0e442898bf1067a132425b831515910b1e1398631058d103605980d48017057425980a4800b0004005830b00090c462bd80208617168401b856e82f72a742c8817a800b002c00281f1013d0bde54e826d91aa1cf20f5cc17053631820c0c5e10615027e0d081a3006e0082002c0050016027c1c981a1071a068c0c082b703d62fec5f98451053628cc439807b004107ae1c98181070e38dc14480050016027c1c68393056e06840d18037081a00842c2861d181e2194439826f0ffd06061c383931c6e0a24002800b013e00040c081eb0342068c01b802104da067c08e886b04de30d2136c3870722104c20887c718a6320424e849f04de3224611830905d6219a0f5c0010b2e0c442e7418183420e1c1c881a317f62fe401b802104da300c0c08411180208cc76987ef17ea302418481eb05d621ea136c5bb00ae068c0cf841305ee09b217ec5a1006e0ff217bc7eb1be23bbc10d40058342068c61d8e4317fe002c04f839303420e1c0d18289000a09bc17b82fd00fe00840cf884d1076074441042fd8342068c429802085ef00cc03d8c21034a257a0fcc1f905f907ae2278c068303067c08e8bf68017002c06d4099809206041b8400b8b16238c5f4809f18061a4c6438001072606841c3838d0346012c04c8295057207c42d08e43088a00841448c53007e09bc611800b12c2320420c84c70dda1d9c31582c681df068401e82f70312041204cc58b11c62fa43498c87144207c404f8c0300020e4c0d083870346067c2d08e43088a0084144803f0016258464084190d0a032c60b400b9846314c13781eb009600941c3839119120c242ca82eb041618ec541896f01de1ce404c800a94431a4c2c588e3190e027c601839303420e1c0d18c611c860a24629824b04de2882471c6930002165c1c9838d1c8e3c1c15c486d9cf2028a3f7c5971cf51a4e00086930905084e01e82128d270e4c1c38e370511162e000839303420e1c0d18c650b16390c14484828b17162c349841317c91a4e20d858a80d31bac034458b8342068c721858a89071684241458b813e18dc06d886d0d26000447180250b5e012c388806d18a23b343f785cd0b16163c62c8975888a258624e83f891c72fe4388c04b0e2121b60cf811d17b11a1604284530d09205e0288f0a8ed300fc3304483888a01c2159c5e11d31027e04f82b30d2631b204fc2b318da120c04f803708362f82102c2050511120e6358001090619f62d0856f888a0ff2241c2b318da2ff400081a1034631a401081ef03e2312462d802d0b2216c424184130b9a1fb471d81fd0f8e127c24e8c1f05d631ca241c2b318da172c04f42e7809605c403742b385661034173440f8dd201b2206c1a103463bf2188c393071a068c0cf85bd0b820ae406542e7902e0002159c0010b2e010401b803f0566173c60f8be107260e340d1819f0b5616f42e085bf18e2316c15c8c75009219f4616840d09560b9c0c18ec3061a3a143a587a3081e114c70f42e798ea316c60f8c49070e0e341c88c670602092419a82e7062228ea206c1a1071a0e440cf81410292060c19a42b3807e307c01b8be1004631ac0b38eb90b8216fc62d8c750962029204fc19f023a30da039c59b1de10006436809f18de2ff40008041006e008c0398c6d189207ec3a08ecd17c2012c1594073808231246378bfd03f61ce46f8803f183e00dc5f0819f1d7217042df804b18b631d4742867d00e60c346168c6703063b0a000c03717c231ac20c800083f3) (ReplayFast.packedGroup 6 0x5ca135c26b0461192648c86cf12890f9e3678a1a878f0f1c1f345738c92193c2b94c5181ee19441784c3b8c8e30ea625c34916011d4e1a783e48e6b34ec3a9873484ef0b8c13b450f8a1e055a2d3c0b3056d143e1c7850e8563169c390408d85620232624c35d07dd1dce7388efb1bce009238dc71b0ee50dfe132837e98830b641ca4c3f8b3a084261dc1f705dd30ce07b8de498630e8429380f7035d20161e18804985f043c2618b789243048c2a2831b124206f2615c01504c1309671082f0981314b41d48c090629308e1cd827890e71864439403d876600f43594c218766197429b86b297db0f541f64ac9959230820f3c3cf03cd2b265648bec98432b2459c4c1b87760f9260cc1190226285a60bc5830afa19da182c1f303e20ae2107c301060a083a60ac73100c60ada398c2bb056e171472746d797b61cc2046c08d0dad2f0626f8bc0982714e472e85f911b505d633481748553085415448e38e5a169e38b8172860b0c042d383048e63238c5c3427b874e09ec75a86a687a30b4c1e846db84a61cc210cc909179100f618185a30079085e10c82170db5304622a84ff09711cc63088730981f17b472e4c0d8cd211cc26681230971302e72c806e98131c9c5fb4c078cd20ee623981a98a8a0ee20bcc1a902f1300e2938c02980b149c1ce8c0381e606ba600c05900ba0ada46dcefb11b639c25ffc0f30ddd2ff61d48dfe97f7153c7094bf985a60cca5fbc8150d4d2fd60e5805f03990a966b18cff054a35c25f8c0f317e12fce23e851697e320743774bef8eee1c725f6c34b12312fae15d82b70b8a0174727461f9b7636dc30f8db897bb0f5c5ee44cf899e38125f3c11306351f6e2a983d90fb52f9637881ac97c307fc1464bdd8c3618644f14bdb8d8e1b3c5e74bd98a1213025ebc1f513e9204e409831497ab096c1ca4bd38c222dca16ac1a105aa38025e8c90916fd204640887538ea61c8a5c7c5531bf12b8e2a38e6c95930d4c1a4890a8fb71f6c0308b8e94f71e4c52ccde915fe2eea51dc5751e1d28d608c8172946724fc09188cc9463072c2b681449453242c5a9811513dd288616b8644807b0c0c182803d041d226644c858893eb0b5401049e38762380470b82d70b111cc657f83c50e6121ae338886a885310a4215826092eb07fc125496f85ae0e524b0c5790aea19da3ffc7ff0611257e6f583e4880300ec20048f180360512471c6c317092366046826091ab3bec0128e709127154c1ec86c090e7186c2c4486b8cda1622432c3bf037d213630c862c87a30f441ca4805824615140de42a98c1e0aa23ffc38f05211f4e12b828a8ecf1d8c3e946d58a721d9a33cc3a515c50b9e20c82e6883f018c20f41518b5e05420d1c595034510161e98de08277077c09d41bb8a8a06ea190c0270809066e1d0867880d7039c190404f809e01aa070c19b01c106760ce86d48fdf0e9439a431587520c52043c057010d1fae1d78dae8fc705f43f14617879620122edc4530c4616cc14f85db0c2d1f9e0208e5086770ebc19d47d5808233923e9c5531ce23bec6fc85c30ced1d9e222843b1d261ac23b1c3cb0df508961eb861b044a386a39ac52b1a0d1a4e29586f11a0d1a162a684ed0acd19f671e87d10511180629280f3075206ba287c2211d51111e2a58d768773398c0de438d87160e04145431d823a0f6418e431f8a8a04540de4157879e055a18ec1cd0239022615c82bb01121cd218ac52d03610c463008e5c858f151c35e86b90772183c38581be853b0f640e3420b8b3e0aca0fec31f06f60c720f5cd030395068e17581fc81df16844ba40cb80be032a000c44700021a4a018c36904910006105838d07260004077867d00ba0adc03b803118d6305462f830b05360a7463d4031800200c433e805d00ee016c185850f0a2603bc260838d07260adc2088311185e12cc51a4031806203bc0cf81eb000a034c08e8c0d187611440d141eb8726143c1c68513033e017402d807700ea0adc2608a3111b230b4615829b181503be223800101de00040f5867c834706840d18893004107ae0f5868500b2067c18a8c1308260b1a18ac1eb0d0a1d8c1c6805d0726016415b805b0086067c18a80010826317461785a11d061f440f682f5093e2ffc3a28d9b18411d8e1c6805d0726016415b819f18d23044209831580ee0c52342c30b00010b1e08e8c0c83d71a142238c6d17d207ac0698c3f000a300c02e805900b6318460b8c310b7602140db87e683d71a142238be918da00041c9838d18fa19f402e80590ec60b1c15b81eb08a201dc519476380ba01646308809182d171e02b85c686230c4463446858d0a1d8c03b85d68ec7111c349c00101df1f440774685800219f63e880048b9f088c15b45c183c2076c44f455983aa229a223c4470fa20002223c005001a019c000867d01b510362dd87d4880f111471e431198ba0a6c609403980720c42105c05904150c462d18287041d082e0668004806300340188004813f06840d18310804b170c30e4001813e31fc000800d080e082c60c805900be2fac619841b0832321464180bd0b3608cc7728c0507fe30946458447004a11fc06f814f18aa0e462ca82eb0ab1082e1058c63080e0004006809f18fe0e4c1c3838d072202cc2068c3300b62fac20d8419190a320c05e82331dca3094645844718aa))) (q (ReplayFast.packedGroup 6 0x2276367889c9daf219c32688709dab209c32688349da3219c41080f110753b3e32688629d971b0c4384833906617c441a4ec99aae35741378d6e9aaf09d41398d569d8f221432888949d8b192c43e4c55859e315275fc86b09453af63378e9c98cf0d046334ebb88ba1d2203ec07d04020922494c2211c911d0e2aa89290e8624b2494c46308ce24a2159c2bb05660ada75bc3cb1c4937ee09183450cd20f0c6fd4c07899a301a316c54d1d1d0f5612f862c838f0f5406481c69d6b1b4459d4eb189f21af2050c0c101413abe3628b5a9c4f19bc3358588902f095c71382b71c2a205c1444eab89be0d4c6f04ea98a960f3435e47698ed212a274ec54f0d713a6e29985669d2f075c1df88e391c606f2723c3b30d5d1f9e2a585330d7a13e435f470b8e162bfa17cc52701ee391a142c7d50fce0be4126428185020a141ca4e9384e6028a27cc5c309f1082e10585e10caa182a748c5490fad3a3e298846d0ad131be2a08c6f0abd3a260d5867698b7178c045842c951300dc1fd4a839512316c54185ef150d316e2fa85f116352a2658e8a890be62cc2036c04900d925364a68c5b12ed37de2d789168ddb1054376470d9bee1c3458a4d59875202746ac4301871e0e141804e6780821f9c0e48e6685ef09bc17b40ad815202b240bc5a30565000e40b80031d1131d663a8872929b3a3c4a681df11753a3e0ea81d911413a3603f836704993a2e064812c8f571f143d54e878aa20732740c54b0d711ad635a84f09cf70f4c35f429b81660a6a152c5531cc90a6e14d82a486af0d5c3f54e79874a300a73bc06b072939d61e686ba9cdf192c67b495f92be323a0e6c0c903991cd61d287348f6f14843db4179980603cc0bc47b783be1eda731c72915fd1ede2af87b702751ca6394855e9cb30f4c2a981cb1df60cac1f74e51878a358a726c0f102e5382629386511c11391e618881d0911390e04a8a6d88ba29b271cc0c91b491bee1ec86fa92430b3c1a28669124138de39b811c81f70f2c07d45d5848e1752710c26f1811387e2a785169b1b192c6c641cd87aa0732708c7210f8a121a706c3d90de50cc62c983309c0b07640ea88b49bff26b450581d316dd37e62ba857d0c0d087e02e821e8ddb012c01486ec922f16442e647378a9a159a259c65d0e6d12c625984b11a8d1d9648b84a88b83164c3b245658a5e1592227c5c1089d05462c881509b9329d42e58a5e9a0b14cc6f645dd8fce02bc71e45b18b6218e42ee430f80920c3a028c05108a234122eec5cd0bba37226f9cdf303ae07444cd4df393f207744ac4ded875e1aba3b2c2711cf90b2e73e8765059537ae2d2860283d70c9c0f54de78b7a17141254de5877e0e6416783e503721e4a6f0c0f30562300a36dc0b90db51d1e2a683cb03951cee0898e6d0686238a198c2710e75016e1d88e0117aa1872019c05b00660cc2093c04f024e1c043a3406d805201b26e4c04900d936ee31a861c9b732ac42fa8ba88f3715243cd4d9b925a23a404e88b4945f17cc5174d778f6e157a301c52f09ce37b22dcc5a10b72180a6b2cbfd0f0606f26b1c19b0f060c7a39bc2d306b61cda691c3d70d7518b62fc862c9a0f17f432c86b28e1702e43854c0d8a8a3032173c02905cd323e0eb8c8e98c30f0c630484d84be2132342c52f0d09068e01781a29a070eb4706413b874204ea182c393000217b41c3828e81130c140444a49821e2922349c3a50d2533961d281b0998f005400680b0991f0efc18f4401889210023ffc7ff07f5322e1d986b2991311e40a443d1833e0f42643c39d036132162f68000990738f41fc8e5b0b4a0c1a63fc0f302e51ffe02087fe98fb0ecc55486b298f70ff40098588815b02b401049638af61614305451f828603aa24cc51f0a4214744d744238932108a2e0c5c103b607844a545c18b82272a4a7cdc90836331a2e0c1d512c515662e085590b8223040ef894e8b83078c2e0455983b2156263cc5a107f110062d0840098eb0f4c336833498e3001428b493789c224da637c729037924de26984db126d06ae16981aa8fff0ec401d803f0ffd31b61c7838506112f8e6f48e6c93eb385c4fa839485370a7c14d8d6486330eec18c48f189c223c25efcbe317be08c2478c4db12290e9e00a88f0858b17d41d382c498d71e0c40241b9878a06640dc4c618a8a048c0e042df87b20b7a39ac09d0be61cd20e7c19f01ce073a2cfc59f0c0d316e4ea81d111cd306629b8e690d5d0dde26f81730e261c543bb871f06360ddc6014a298ca2316a150c4d9022a238c18f41b99bd21ddc11881b905420c5a197c32f145128ce1e18c608e7701bc39d8e7c81cf039c1ca432f983228ca0adc01b05b2056a073c32f01cd31a62a786be982703cc59242df833e385c60940e781ce190c16f4921878624822abc3a10a4e155a629c0f118a5319e1678c5a8c8319041724c63997a105c65f46ef81ea1bba630c72d0ef60e8a5f3c253073e1be21d1c2cf06862f9a172c3a30d4d09e63a886f905ca09e262fc3b5072931763128d6c98b70e846128c3098af17ec2ff886a91b70f640cf8e1711b61ac262ac3430635236e2fd88da946b136451a44c38ce6130a330c6611a2d312e62a8c4b160931561a78345167119867618660866b0b6c19a42ef859e0bba188c3b50621314e07a89b6984b03dc612464f822a) (q (ReplayFast.packedGroup 6 0x380c6488e8f0d720c4c21684bb003e1abc76d86aa85c714cc1c38c850d61004e2c285810af6161c36786d11132152c2bd80131d1e0ff2165c54b0d7d099633f8d78803f007c2c3856708462fca0fac39d0a5606ba0f9c47305f107be30882aa83630d6449441a79d9233846ab8cdd04e2337a0bcc2bd07c905be0918c0682db0af43494161822600c209fc4d91d2d00c626f8de080331b1c44e4007879a004c0f9801903ea007400383af072a000400285ed1cba02c2003c57b0b0e058401883ef0596001c1d5813f0cbe0b8c1ed85810af607bc0b681b1019a17540f8883302de3b640788edf108d05be18a8d2e82db0b8c76a816d0d4a07bc442884904ca03c4297817903a2214430b854d01a215a209fc3ef059605841b481a710c5001e16583ef006205842bd801303e600642c381f5003a0e54289800501620bac171865f027e062c00383fe827f07bc305857b0b0e197c1718019033e007c0b78641027e181476a464186ba204a305cc3504e230da302c60504e230740a68c288c0b307c0a68c2c85d7004c00c836306ca0202171c013003e061408242cb9d9621ba132c1ef110a212444d80f103be05e20d8c1b104ea09cc6cc41b199d209c4677403182c20fb41f783ab0062218c42981a78be22182018c57b0026007c2c3803106ba3a8432f83db03de069c0d88ed104ca35cc1388d5e84cb07bc165826519750b2e1388cc304cb057c41941b19a4e34bc65085930c6609c401482ca834f006400f81ef1dae3b54352888510921944078889502f220840e8889b10a205ac0a2874682f334541388d1082df007c009810503de31cc6138c5904e23b420b6cec70c9a3b120b0c0011c2e05e40b783ab072e05840188855006220e476783ef06be00c419f886310ae14b416786a71016203c3bb876f1866216c0b6884b03aa37ec42f816b10b905b62c3876682c305bc1f783ab0b0a15ec009801f0b0e04140b0865f034e20fc40c816d10720d740d8862d0c1634e40af8cd48363210440c8019003e04fc41b81131952057c68741a78756058400f8013020a05bc1f7833f072e0064175835d05c619040d381b1106a3b54414852d0d4e0b3c405880f0eee1dbc619882d02d6051441787471bf6206a0d8c5850af61814078857b0b0e197c009801d1a7234b40d8826f04c919062bd85870cbe007c00981050b0a006400e888510ce209c0e8884f0e8e18b40a2860b016221e4301809d1cde21f2171c01f002604142c2857b03de007417181d10c82213c433862d0c1602c443c809d19cd0b8e0f7857b0b0e197c2c28ed505c519062bd85870cbe07bc0788d271a4a06c44b142eb8756215443188530f1e207a0b0c16f07de0cfc1d58397104a0d74175888110620584422889b110e03c429682cf0c81209642f883903be207a410ced503be05b20bcc5810af60fbc2ea817885d70bac0ef86c510910bae362883482f3000470b83ab072e0fbc0bc82eb067e16142c0857b0b0e197c409818502fe062c6f7883910c6215c29682cf0c9a1a9c405880f0eee1dbc619885b18f6001c2868475039621746fd884a9027004c00c80808f1f0744078852d0c9a212c6ac862d10b10bae1d5885482f3000470b83ab02de0fbc19f83db0b0a16042bd8013003e01fc1ae8ea102f220fc433882710ee07440ef884f1102185c316887b019a0344305887908b202744418dbb19d505e62bd85870cbe000470b83970b0a07bc0d3817905d63b540b681b101e2182c69242eb8b0a15ec0f782e38c0a36aa0d3c83b10e23b44434852d059e193432041798b0a15ec009801d02f23b5417581a704de05b40d8860b04cb02c466d41b183a2077c0b0862d0c9a21420d3c6871a5505e62bd85870cbe000470b83970b0a05e43028dc282f315ec2c3865f03e207cc132826f02f2033415b831505c606c440c8835105220940cb81a70d3a0f043c78bf6862b34dc6948cfd0c6e3a7a0d8c0f1107a0afc42341798b0a15ec3028cf682df0eac2bd858703de06c40b7883910aa218c429865f0c9a20820b7c3ef1932019c1d5839707b615ec009801f0b0e07bc19f824706d20d74750865f10262214433882710ea21dc271817910fa20840b783150e421c5c0bb81190d8a1a1c43f888109ce3602410cd731c42357a409c57b0b0e197c0f78813104235cc68f8d5f01e209bc6048834904307c40f78ed501e234546898d111a3609bc31b8cd91d3e033467d48139da20b9668f86871a3506c61d581f10026007c0f781b110ce214c41d824900623a84172882083630eac1cb81f10026007c0f781b1049200c41ae8ea1193205bc4094c9990921b0c42348139936204c64c4c9b906a0b94442416f8b0a15ec0f7816e993314b42c085870d4e3b54172864b0d8a21f444088159d5205ac33b42e58b0a15ec07886051a3906c61d5839710722154431852d03621c9c40a864d05c906c6431852d0b0a15ec0f781b102df1814764403183e207bc018416d8c9a21220b0c8810c9a226a0a3c14702c605b40b78c98828f051c66281611935051e0a3815f1a61324e6498ca502aa057c6864ca59926326c0a68ca49927058c0b6815919251ae62c285810d7a3b7435c4edf909217c441d4edd87ae1872189c585003a15841894e978a8a045474b473f8332151c39f4edb876a181a39fc4250e7d3b6644285f11105) (ReplayFast.packedGroup 6 0x3b4c6c9801d1ac209043c7402f8016362c0138d85003a358401c83f1005d00e60218d8a805f1a346c94027996a00bc6b3800b1b163484013801d1ac2106c01c8d7f0b62163c2c68d93006a0a1414380da8073002c6c58d21004e00746b08407007100be0058d8b1a42009c017803989ca00d2017c01d1ac2000c680800b1b1600bc6c882a3046a1a546bd402f8016362c00e8d611a4200bc2038d7e805f009c164401d800634040058d8b1a4200bc0048d67003a32d401c80350b4201143f68e3b153a1efc0d18ce304c6364c2248401019e082c6bf82c91b21011665a8d8b083605440258d7f094e033c6714039996a362c01786310b8238ec3f6841b1bed00766c5801d1c761fb40a88052803b2a744054003800635840048d670016362c690802f00720a5414f8d91003a00d431885c11c761fb40268045196901360058d8b197235ec2d78917082e015a022c00b1b16000c6b086310e2100760018d610012359c0058d8b1a4200bc01c829f1b22171414a85910b421f446718085153a09bc00e8741085e3b341fe800d006e08bc7168cb5049e0c841938d468073013465a8045007200d43e88ce30836129a026c03700a2013467140518b22021417b826f003a18c4217880d006901363e88035007318c4016c5c104e209b2001c00b1b1634842d480030056009c6718cb5005a359c17a874b0f4601443cf8d7e805b16a402080b3188a08dc02e80391cd600d42e286311b22114c02640038b520104059800b1b1631140018cb5005a08dc02e8e6b0b8a36442298629009b0a7c11b85dd01ae0c2c7338ae8805b000c65a85a90016362c6b382f50e8a1d2c37f87a300a235fc1858e3d0f3e00d42178ce3010a3a4a001c00b1b1634840168165029e35ec6a3800305f6359a001c327046a018c1168e4f052a16ac2e2841b0006114c6c840438d323612016c04d0dd239fc71e84e500a200d42228d7e801735d40058d011a4200b46bf80bd19c600ac0218d67009238f40398d608093010c6b380bd19c602142cd842f088a00d474986fd0e061fd43a085db1b22174411c81fb1ac1010e05e8ce30b7600246b084071c7a00d42178273024d00b60058457005a166c31d823f1de100b66ba8d670012358406c80d7048a1772005cd210016017c02c80611a8e32d46b3806d1ac235d401380df029e010c006832d08fe00b46bd82430f4230fc2de82e11b2203f42688370805b009c016400b814635840058d85065a12746c985d704861a2c6bd402d81060264016400b9aea028c6b080ef196a31144728d671a42059c01380490996166c6218c470016029420c8d47095612bc256806f0dd237c472280871d0a364414a830d03ca070c0e280dd1afe174471e8243088610ec0ca85d481bb012403786e91cfe313c6f88e85061a021c14a81e5038a070c14b81ed008202cc22b844d02e2090c0ca814501ba036c6058095087e06742ea85190f1105c63de8c3f0762036c060827f13e903be62288e51ace09140688d751afe10442e38d951b21028e690806d1ace35d40518d7f017a338c039c26f005e3c2465a804b00e608f46bd808303f1028e0368d6708ae35d47848cb501b61f4401a859304e21bb2041c17102ca36141198d2080db00246ba40579b0a3b4c3478d9280a703446bf404f99c61f4401a402d85063642004c05700a601b40048cb5082a10646bf8d85017a338c13782831b220dc40d28745006a38ec07785b51b25002603680530b76015c01b8da30b360ffc217847f005a35fc2088d851da608cc6c98d21005e068c39c873d1be21c04027821d1a02033402c8ce304de028c004839102960204123880280db01b465a87ff081d01b602985bb00ae00a40368d7f02f6338c041830f0b26108414a803503023642036c02900a616ec02b874d1b2201b42de86eb0dd238ec6f885c1043600d414a87e482f700a40bd86e913fe20220bdc5bb1be2013c404405380ae362c2c8881302f632d401485b10106014c6bf417b9b16204c2dd87ff1afe10340bd8631061600d2409cd8b0836104c65a840f805a35fa206cd8b00a6106c0168cb480a7338c02b8053196a103c6f8840d1013033c680440f8052103a029c5910b76014c6f880cd05ea34023ffc8091a021ffc405c0cd19c51ffe3a68d910b761ffc1418d8a8fff18e40bd402d8b76034c0688ce31a0209bc016804f024e1d142178e3b1b461efc6c545c78e9a171c6bf80d11a0110860368e951c890b2621082c88f1f1a3c6bd46998d3235ea3b3c08b087a395a36dc48f0a2d1ae6008800d02891a960d08c8d060908a61e78257056e08a41da86a5191a068462046a5876a0f3c12b83051c96205a261c54f098505be1e1816e8cbf03dc7044641857e1b6a261c1330985185e2738e908c17077460244b3876612ca10fc23b043d014620980508c0b14e468344418882316a13cc39f04f1085e0f682168bab2fd4518415b8342056a2c3c2151491161663c87fe82eb0d2c0ba4581869628d2041c02d01050e8e1e183a28af70ed446d45138a9e39541ea8e2687cb153c71386bc862b153c189c3af079a0bae7588e6481433b9c0508da4803f0f5c1ca4019803e00643618890803f0064447401d805a21b473e40138026007444783cd00260074712888e803b1b34009801d1a9e223200ec5850af6007429982e30a96))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec637444589a212b41488445093908fe270823e888b138428e8909078a1504637855f02261f746f4844489a30a4425344c9846e244a23dc521132511164f58aff166d0f9615e88e885e7355458342918da20f92053cefb0cd619bc73883d9033e0ed4053857b053e1ab422285370bd20a4c5ea82f305210f9623d8404814f02ac05383e488f711ec24844c58d9a2b62258c3b30cb61ab223dc49d095a3bec738866f0fca08b423d86cd16e911ee4788e710c1e242428e853f0abe1f743f087b10e2e11ec059829d021e1b344ce8b3b16f60d2c63f44af8082072a256c6d1093a077c24f44a78d9a27ea24fc6cd13391276366891a892f094c15f82aa89231b345b7448d827a19cc0fd448b9c7a19f414544858d8a2efa23dc53f0e91113636686c51291112636286cd15f511160128708888708d4598443b8d9a1b144e18afb12922d6c21d8b30887f1b343628a7888770f0405643318fca0cc2180c3011c1d0cc6198861c8843096c01741698cca32546568169195d103e2ba8940881b36c42068dcb0c52373a206c6230c623732204c28f0b460a22203c6c516ed0b1e21280b9058d101636886cd0d8a2e22200c4db16f50ffe2a785fb0bfe2f7402a8e5487e30fe42d2858487cb010477443918a72012a1b8c04500b90cb6196828c85f70ed4284847b0d5e0bec358412f825e15442604335806e00fc0c7433184b60a3a00fc257003d0c865ee8088862b179c189c08f0859028e18a80a306250c560518353069e23ea189c90706a22bf2187c64b09110bee2ff866285b30b6462f42f98d9a256a17ac6c50d9a287a175c6cd14310ba649b8bc1127d0b9e36789bc859708841b0833485930d340788be484ef1d441cc83bd04a609dc5f342a38c223aca14fc5ff0bf60082143c2970da60a1a14bc6cd17010a1e3688b80850b184475d427f859e0d14514427389da1592138c6cf179909b6296819a848f25bc7444245926e13bc6b542438d8a09063668bcc847f044c63742378a8e08da11cc3b500a108de30880b915fe38cc75d4235946639b20a2c0630289016e2e1802500b60b4c60b42339d3a3af4101422f80a612fa114c54f045108b62a784750a6e1aac358865904530e041c3805f05fe1afa10fc5a507f1087629b802f0d55086e29b86af0d560e0c2fe85f90086015c752804484230f4c33686c0841711ec51042038d7e31941c080290a2e178c35841fb88ea154c26441f981e20d44705405987b201620f8c0c50182006209cc0c5027101b629b806c83db09bc17641c5821e3ba20e1c4f11921069625e8ea8834702642cb86aa833b3ba425e8efa82f71b0c09240b78ca202da0b8c46d1a9105962a58e8e82a3108c355413783a605ba093c921131904361fc8c790b4a1aaa083c4310f56121207ece711df6170c6dd85e11ce2179c2c183d91dd23bec2a6819f0a66324417f86ab0ada12f4248847c81df0e741a686f10335037e1eb805081bb194417c40cd85a60d6c20240bb8f921f0205bc48b09ee1232056c19b17de3152052c3cf0fed028e1a4834b068a23f2050c53301321ac43558381076616946d984f28133111463c406f879a0ebc29c806e810f0974049408587ae386a041c083010a22a407b891e810b03c407a89a08107260c47f80f3161d001e003822880e7001c352406f800e0baa036c00706250186003831480bf001c1f2405d800e144a02cc0070141015e0038ebe80ab001c7134053800e13e2028c0070fcd013e00380ac809b001c63a404b800e31f2024c0071831011e0038c56808b001c4394043800e21aa020c007026d00e60038aa8806b001c6464033800e3422017c0071cd100ae00387b88053001c0864021800e162200cc0070041004e1c186a90c89001e00980190d12001a013c1d71cd9007604e88110fdd002e1eb82ca8013080c3e94003804e32d40058d8b00063c246b340039aea000c0058d8b046636140138cb5003a00cc25884c51a8e00246b080b70b0e35ea00ec00b1b16009c65a82450039009e001800b1b1608cc0138d61016e36146bd87a50d22364a013c0030016362c1198d850832012c015802900da359c0138d470962057403786eb0dd238ec73f8055081216cc6c8802f1a0211446bf80491ae900be15a8d750302170401a402780da359c001800b1b1608cc6c285df1af6009c3d28d928057000c0058d8b007e3682013c59500520b9c17480ba803b01b46b0400b80061e946c9868f00061e946c9800b1ac20cb424f8026801735ec00187a51b26163c01f801d001601b46b3823b1aea32d4014802b093e396c3e3842f006a170431882710e7a38ec3ba87ed0bee15c42e6402b803a08ec65a80291aea002c0018d850056351c023815d094e0cc4027402b81c61f8c0be8063064e05142a8802b092e12fa015c03f020d002e00e800b0476106c65a401d803a32d420d806d1ace07c400187a51b2600fc015802f093e396c1ff87c714b615d42bb84f50a62192c3288a6318fa28f2017c0030f4a009c6c9402b8312009e3468d84803b000c10f800b80da359a001cd75004e000c680800b1b1603446bf86390826002c6c58027005e3b4c6c9858f0b5e173400e8d610b52009c0178e8308fe000c6808059008234843f68e3f00720844040870f05c2052c0668d4719c6037c01580fc8073002c6c58027005e) (q (ReplayFast.packedGroup 6 0x15b43f7809d0e461eb4536893488c7116c36386c31235116e4a486cf12390aa60a18662839b016c03681cd03be125c15482a50b61073602d81cd01f50df608a8374839b353c0e68efb1dd201b472c85e8839b07341d5805b1b5e0d8c3628a68867b0d0c1ba41cd80da016c0e6833c86eb19940cd41cd89aa12642d885b3022a1b1458e81cd03350cf63628bac860713dc37342b18b260982154c1e303be264a148c3d30d820aa419e4281984219742f28303050238c2121c7831cf1073607883510561016e368805a82f30e6c1de8178828b0d34726405b8d9a016c121851d00da26745c08a9703be14f426a829080b71b341ba8243039a01b44ce8b8103be13545c0857b0a6e2dec2398e711df60f644ce819f01ba2c1c0a2805a85231fbc38f87df05210dd620282438486073403682a59a060a92121c24303be0bae366857084871b3403682eb06ea14f426a851d0b1a15c43f7871f0fbe090c2af4375979a26f455b85f50cf22ee2175cd0303990a46222855e8487116c24241cd848607342ac84a700da1b344ce8b81088a045426a8541033214742af87b718de1f74583837d1aaa16a20e6c1cd03be076417c41cd80da0a44366868905d60dd422d85410b1e07346aa83570cfa1cac38f85130fde05bc2d741cd8a3207321bac11509aa15041d7851d0abe31bc29f837508c60f1c4b544638a3a157c3ef871f0cda300c3f78d550b5d0bae03686890d9a150428e89bd156e1e743f7871f0fbe161c2af429185d61b34148895b09aa14f428e855f0f6e1f7c4f486f51aaa118a0e6c45b08ce1c8438b81cd01e22c8a121c5c1080a1a240368491048519b628e855f0fbe1c7c3db87ef150d12462c682f50cda12422b8c6c51385124608a84d50a7a14742af8c6f0fbe0f0c38f87ef0ae207a4366849088cf119c22d851d0b1e066c591467d9cda2d3a336c45b08ce1212248c71f0d8a1242332c0f105610e9e1ca826111b20e9a331c0a306da34fa329c3510399193e32986ee8c8b0d1c0fe463b86b22fe231cc2c112f1118e4ad8463142918761458c3b0d6505161ec819f04ae0b5406487c3053a051415b43a7874e0a722fbc3c1063517a635c896107f9161e22d85868b5314f428e8b7b08e61e1c2128b748b2702342c942a58aa60f645fa8ee91b4a067c1d782a50fd6023473b4593982e224a2c3c4671771146619f87ea89232cc409d89c288c711cc0798486847f194437741cd89aa0764327406d839a01b407dc6d1092101b603681cd01f63a1c24b406d80da07342c3406d81f63a1c0e6823f08c61b142d489090d9a2ec42c983c300d908fe0e6823f0d9a282a11fc1cd0a32242411f85928bbf1b444ce45dd8da22dd22edc6d1152d17562d0822c87ff17cc5c4425f862a097c21641cd87fe15440e680fa8983178c30343ff89820ffc2e644c187fe13040ed849d01f61a5c22644c187fe13042e3c6cd0da2246a260c74301f6153c2a0851d089a242419080610a12171c38e871f1bd21f7c2af84cb0982043c0de83c30ba31b3448645c78d9a16ae47487ef1169110e4eb85f5143d0a4622d829084bf097c15c443b8186031c00c43ff887603ec2aa84f906421b341ff841d8da227ea1ffc55912120ffc2a0851d0da2156422285aa87ff1504366853e86430f5c2a78e130c32017c35e866b0c36095c1da81c9053e002420e41c9876a0f5c12b82d50392142c00083050bda02ac39286b30112081c32b804483930f5c12b83ff03921c940558207064110ee07d843b0d2e0bd221dc0fb088610ea29fc7dd0fbe37a438f8e6d0a25110e34b80fa887707641e4854f12121af43338dad08850a462338a1081f703ec148843b1a9e16c40ef8586892f125c46281d51155125e0ef81d912a503ee1488d4f08920a446a782910b8e10ec45e80fb01661a2422681df0d8a270c4c789b512f6119c1e0853f084a184424b45c78522353c2e345cd8d9a233a2e3c5c70522173421d427b84a60afc13d45cd8aaa1a241f0894d07561734468889f118e22fc04e842508b6193416245cd83aa1b1445b45c78522353c21d85c183b2077c362895c87bb0afc12983c5084a18441ee45bd913e234445f882b119116ee366897e8b6b1b344ef443b8522146421d45b38d8a28322d8c6c5135d16be3668ab0892717cc24945ab89c2157a21dc43b1a9e0a422d4c6cd1359161e366892c80db15042a7806d09c21b3408985871751164e3668b4a8b23044c1a588e28b1f116c23389b28b1303c439d4587869603cc471443b8522153c1e689090d7a199c2c482f51ce6043c36285870875163636286cd15791626148854f079a1af43338909089a110c36285878d9a259453c44438a821b14366844316b5161622d8d768b0701ec12545718d8a263a28cc51900c21262231ca0b08c6281a2b6c5ef0be623aa2b2c5ef0be62762289c98d0fde2a3a104c035053e0a3c146825b1d46082401042db85b60a7a203c3511c990bee368840682d311d417d40ef83ba03ba0a3c14702d107e61d081f885970f3c16544f9880a1b5a0d8c3cf036113d61a08de489cb074472844d183a2358a148c6d1052111ee1d980390d5d0a461488445888a2dbc22d8b74888b118c2338b6a85231b442228291095a2b3c47789db0a3a2424562823f878608fa222c6d1121213441e284ad093a111459a84e10226) (ReplayFast.packedGroup 6 0xed402a8b7f03de080e00f82250c860a7a0f7c54315ae01f430889f9017211547198c60836f0e84628418d8742155c3288c24808f266c29583b5170a0f4c5c7800713f22b5c1e28b730c22151c05c8ebb0f661eec38f87330ec20704087804714a62b5c4fc8b7301720f1403f8361031a03b40db809503660de41d082ad160a085431d41b7851e03541c78259098e0cca023c3d3008e294c1b08339066e089c16d40c589f22e1454a85f3018a38e41eb89f904122ce41e1899b040614ac1d28b73084a11742a38a6d08ce1e9c3d787b10eee1f2439381ef03662dfc076854f17f61af4307861b0c32199c22a8055036e17545bc8627160a0ecc01c84b10b460c2418382cd1c0d08265c28a950be62dcc4cd82030a560e9453687af0eaa294c1eb807f044233e41b0824903ee167413e804d04a20ae20f7cdfb181a10d2062ca9515ae094c5c282bf04122ce41e080c513f21bec6d28b7f016607bc5b940c5952a2e140628ad684132a545c28ad7171e27e4062c3cf16e501f66d28ee9171e1f6c06280c1025601f20dec0750031017e02f8bda82d325f44bb83cf1361017e02f86cf137e05a471c8a1b03a6001c0de8b5682d3007412689bf003a06d40e9816880fb01f400c4073876a1872003c3d704ae0ed400380c700e60b6472582090456186c04242ef81720a1202fc01d0d9e2eec1778e3914362ae402f89be85df2eec55c89bf00be093650d81f58aa60f643b9405f83a6017a0dfc07f01a901a636c8068837b0c842138bc882d3286c5dd83b515ee2bfc05c872b0e3e0bbc0fa809501da29d41808b2d069e30c40df8bc516ae14dc16789510d621abc5e485fb005e153c0b484e9037906fe1da8c31178a14dc53a86b10d5e01fc1b085fb0bfe195402b8e99030209320dec22f1d79017e3f7871d1bd22bfc57b83d70a8e0efc0de810f037e02cc39187ad013a143c5ab880517922fec30c805f0baa2f142198b9c8a1f29d41b0850e8a2727542338a0e84f72aac5db827b16991326260873508ce2b9a260caab046e29f2180c1ff06ce0c02257c3b5045a17ec02444a785861a4a24bc4e90fad10d65bc8d551609109e0b7892107c32f146aa8b2c858b03745e2427b98d61fba101ca95013a266a06ec473099a037205ac7d90c11007610180b507ba0074162874704f63aa425e878484f73adc13d8d031d6e0f82162c689084e24b409288e91266380c6a48425129224ec6cd864b058a116408e4427884e00ac1f0c3e102d60eac3618434840702d434480b507ba080c223c63508723aa42e182d11cb219da21ac935129222dc475893d120a11742b68434840702d41ee8203125a109e015827b8d8624ba101c497094e05ec35185290d3a1a0c297827b084e0eac10184af088e1b0c474882b120512be45a88b1115e22b42b6847308ba1cfa253c6c31b35125e0158943126a100c493427b84f6111e361893a84f7192c13d86c311d220ac23b890284f7228c29488b5114215b413d430f88e60c3a101c5bd117502d624b83dd003a02d4101891b07b208e42234497803a0f7405a820307b208e4367845b8d8e2522223c6c31239080e2238203119d111e36186cf12222474453852b076a14cc4608e0301be115c35888ef122617b405c84250c22151c22a87b30f522ab205ac3dd088e02d422d83dd088e1b0c05ac497016a252224bc6cf123a02d631a80b483df150c212845d03dd111e223845b0d86111a22dc6c71235111e00e8447122223140e988aa8867148c21284590865111e1ee801d08b6125c46788bb0be6380c22384570766231c08e88bf113e10d4464816b0806232a24bc2030d9e23842f98e03088e115c1d98913023a23f44538435122a05ac403444781be02d622380b487cb125c1f2891a892f0b0415f88e08407246c0e988b4816b152c2998c9105c6080c05a84238d7e1af416885c3004a125c33b42038a9614cc64883b31aaa1abc35884f10cb637e40388e810976080a05ac3810d5e1ac405a84230cb2130224bc4bb05fd111e1e9854b0a66324402882e3189a111c48485c309e200943f285e702a112461d98050890b154425743dd8c9225146a78e5e879f11742a383dc863314bc254401d863200744958945079e24c445984671a06239a233c52b0be602743f783df14d9118e0b7893e879f0074466846306320ebc4958945126208dc21388f48633192400ec46300560072144c2890c563172144cd710c6e362200ec46305120f3c48d88e9125a14cc18c88f7057a0ef445a801d0d2617b41a786b10766240a18cc92d01be0f5c1c283b3126613cc48185ab0cce0d3c38e8de90eee0c6431a88ce86330efc2a381bf11be02cc0ab82b7121a08541678318879f1b3c48888e10be6229c29587ef013a1c8c3d68a6d12250bbe2958c8685130a2423388de85130f3c2318467125a23dc45a852b12360ed429986af0c8e00cc48683490af6233c028838b116a0a24395848485130e7438f876d190e02547078289120607dc177446788ce1b3c48843cf88c60ed406f4009876a17fc00442d984ae0f3c16c446788c60ed406f853308ce15ec36784c91181119e36788ee88c7398423184670922118c344849708cd12663068d8c892f1b0c09288e90bea1a0c45a8d9b0a5e3024325893a89231b0c496448595fe24ca233c949125e22dc295868911d6))) (q (ReplayFast.packedGroup 6 0x8d2076c91913f22ce41a18113133603c41b686610cc5010e0138043160a0ebc1e38a408087012c013804301da0ebc1e389cf0a720ebc1e38061022229cc0628a6a82230ebc1e388dc81db24644fc8b7317a203162a3835101e20e7c08a84d905420dd40b9837b09ee1c4c38a87191bd21f2438f876d0ff606ec25c81ad05da0bc4228845304de09d433d863c815b19045b9404b804e0f740258a95154e275454289771c6a14ac3f5819b067e1c746f48e6d151a242455a811509b20dd2025c3dd004e012c08880ed018a0f3408b80ad028a0d0c5a4414581e20e940568ba31692151c1e182cf1cda1cac38f876d04fa07b40d640ad8a56119c13d8b4d0a9e0f0c0898e2f0159045e2898a0882232c642338b2081db009c06283af078e29942338a6a818b2db42338b7280970f740138959130a010c4cd89ab13160f3402589b10a8e08d43338e750d7a18642838dc70b3e37b2052c6671a45010e013899b075e0f1c4b4402780861b3c0138baf014a2d5c06283d7137e074c2138bc90a9e017463486bd165a186402a827f0baa2f12052c6cf00860294062ce39143502963678027175e010c53a8221018a00f403f8361009b33e4124859d014a01344268056818b1b3c0138baf008625140628085027e03cc5e2808984ee086c2fc85fd0caa011402b40438d9e010c5ab8ab915ee02241de839b069226fc076894503ba05e43ca871f04fa39e41f040ed8d9e2ae457b804316ae09341a489bf03a60ab40bc40438d9e03b450d8af701122ae40138baf053e2e3c4a289bf03ba0d4c0bc87950e3e39e45e2848d179213643cb86df0e2e1e4c3ab81970aa60c3412983bd0736225c59680f1041605145dd80430136025c087811702220b3414e82910db21b7405986670e8a3acc1538ec10c2618542b9869a81db1b3c55c8af701da25140eb835314f605e2076c6cf15722bdc12980890736009c5d78539137e074c15983b309660d6c5e2852705961c743a781af01da36d435881f704190b2e36789bf03a6296457b42b38d9e2bdc0448ab9137e074c1de839b165a1d4c3678af7137e0ab60e98a7a84fb065c13e429f87660b7a13ec0f1059e010a0ccc19913cd00f629c835b05a600e4645803d040606c201cc3b307ae196c01c42798cbe1b940db421987660862106c5ed184502962fe8203041a0b2c1b08045014909de426821b043a196430d805684230b44108422b88960fd4215801884171c7c67281ad09f609da02ec05d0bf217f41b880550cae082a02ec539191621341c8865b0c360172021c76d0e3e06bc0d682ed05e213ec13a826904f100e632b8043008a39241ea822b0071012630c861b009109662a28547176d010e29c805307aa010a128ca370c8229aa103cb01100a2ca20ffc207100a07fa112caed0c822eca10cc3d30a720d6c2cc82030d61081e5798641176d080e2fc85fd008504fe1a9813e840327bc2c08a1683ff2b2c3208b4c83332b043208b2082d317f41c840bf88ca10c2025c4c902d1009e02586cf16ae0eec55c839b004e286c1ed842f0012052c56489bf03ba1fbc349871d01121ddc57b8efb0192199c14e810f18aa2cb46aa80311789012e01383db085e002448486cf1572286c5e4839b06a613644df852b03ba1fbc38f879502f22bdc064829d021e0dd46f083e0804f0f6c21780090096075c3678ab916ae2eec2a380270e561c7c3f789be8097012c1ed842f0012075c48486cf15722cb45e4839b06a6355408a84d9178a37844df404b87b610bc004814b05c202fc1b68399069a0efc0eb8199018a14ac078819b18721c746f481ff0096129c5ab41ff9c6a009c54641ef96a62b8c5db40bf877e0f6c2178009017e031636789be817f14ac268808481130b0415e8ab8810b1b3c10c407d871201ce1c782d70565017e4ac898b136e05bc4dd400980122ebc3678b6c809714ac04e8ce50e421dbc3718341059e0bb41bf8692801313e400e805f018a00245294047876a095c1458e1507ae0b5410380890c3618645ee850b009500261018b8516e611740238b3913360ed4039825707ae08943e98e15001207fc1008095160a312c167818d16f214dc3598655005e01142f58cd7010a16dc28a80c7017e1032039c203170a2dcc22e8425008e2ce44cd83b515ae184403e833f06ce2c141d082cf04a2089c5bf86fb0cde27e42a380b908aa1ecc3b681b716f214dc359842100e501f65c28b7315ae18441e0807f08ba109403e81ef13f22dfc2a380b908aa1ecc3dd87a90e660704087819309d22de45b2846f0c7e10ca101c20314a5082605980b91b4a27e2101c5ed170a2dcc22e8425008e2ce44cd852b0002082419f8367160a0b3c101825115ae38e44fc825906422dfa12cc2cf1bf625443bc80b30f52390c0df4251859e0f04308822716fe153c37d89f90a8e02e422a87b30f761db439981b7185e0702113c669044d080e2ff85fb076a199c02a8b7f044e080c56b42278a860f043088d9f13f2369477480b3021e11543da831a841317b400085ff0bf62e145b9845d084a011c59c899b0a560ed4104822704ae38e41eb801f044a0b3414f89e305ba312c19089f916722dfc334812312a2353405985cf0291089e03f8b8516e611742128ad700fa18444fc8547017211543d987a914da025423780da841317b400085ff0bf6) (q (ReplayFast.packedGroup 6 0x52c27781791a61012601c800902960db41a68021076a06d40eb8043009214dc35884af1d7a19bc0c08265000500e600480210072017c5c28ad7160a2db45b989f90c22266c29588bd04122dfc2a18ebb0f661bd411f8b790a6e15ea02fc039001200843678085165a286c4df857b03ba14dc1624039801206d401c8b8515ae2db45b98df3046d00e61df80090d9e02145d78b2d007226fa024c14b0212012468b8c131309002602f8d4f0011017e1888020809b074c06e40498212314c68b4043865e0aa201cc52b09a100c6027822a804f03c40b9804d06e9008601080271a9e2e12010cd4f007200c4010814b0012009c0ad4039804e008401c86fb028900e60138ad717a6009c4fc803916722a5456b80310042052c00483c1057e0ecc5b980b905461d5c3fc8b650b961184607863c807300c41d980210296002429c8027008627e401c83d10bca388a021c027006200840a5800915ae0f1454a82bf019a086412c8b73021e02e46c782a28063010c71c802700860f5c5b980310c1e04446348b7e8063009c582804916720b3c4fc83c3008600840a5800918962dcc2a38a9513360e940cb803100d2113c03f811116fe017c5bc81b7031a1dac04a82670f6206fc06d82310166115c281845480d3009c582804916720b3c4fc83c3008600840a5800918962dcc2a38a9513360e944458031015a02cc4a88b7f00be2de407b8651036e06343b5809b012e37a40e081210236113c0a5807f00d22f7c64b8cc304d2084c65b40ad804e2c140248b39059e27e41e180430042052c0048c4b16e62a544cd83a5032e03145bf805f16f206dc0c6876b0ee202543fd81bf06d62d946e485d718ee1184135863c8093010c010814b001200c4024844e8087009c54a802115ae010c15f8b050df62e3c6d28ee916e62dfc59c80b3021e312c1e082cf054619a470e875a8087009c56b89f9078a2a5412982bf160a266c1d2819700862ce41678b730a8e184405c82990a060aac2308b648087009c56b89f9078a2a5415f80211336065c01883d3008604cc261867316f203dc293865116e602e415187590dea113c03f8361066e064c16684cb17ce14042444043804e0512010c043004e2a5471c8da513362b5c0598b73057e184407083b300422ce41e08eb30eb21d4405682df16d902b61d28de28043009c02180e116e636940598e3915ae266c54a8021117a2db45bf85430159038671c8ad716e6184454a8253057e266c1d281971dd2043c6d280b312322c1407880ed16720f041a182cf1d660a643ac875b09f6140434f86a10e3e1db43bd80e1036607e417683170136025c2ca821681db22f40a240c582222dca056c3a50be6027414287f31a75010e01380311be62462020c4751c3d00c601880271a9e2a52018cd4f006100e61e8812d1d162362018c043007200c40a5829f001100c60138919008600e44cd83a51c7236947748ad70182043c129873516da008456480ad006201041fa8b78815b2b5c59c83c11592266c0cb83d912320ecc0cf8b7f16e6136408c85431bc22de461085f9015a0b341d340ad8cd2046426c81750ef21dfc37c87cf0a0212e2010c0270a720f642a983b3033e0f442148ee90422145c09e813508fa308430285f90406008444985c51c920d6452940438072010c71c81f50071010e0218eb70071010e021803906da3ba41958efa808700e471c8042809b0c0c3894043804e2b5c15f802712322c141a88d688073010c0138a95007202b40218027152a1a5c0218a850072009c54a89d5009a14e43f5835f151a24840308ab4809b010c4ea84c1154d010e021804d0072009c05689f88087013401c80431086009c0a58009007a017459c8b7f02de35545bc40ad86ca1faa026c039004e01344fc83af015a27746e289ce815b0ebc4f382bf139e0da46b483c7068a27ba026c03900861a5c0a5802700122c144cd804d1672248413f8b7f16f2017e274847507e6153c1b8866b097d01360138a5302960024024c36100fe088402640438072010c25a82508087009c0568ad68073009c0218039152a275447383cd12ee355455780f300922a341e1811302de2ad42a786bd0cce0d2c1bb40498766012201cc043007203146aa805f119a25645098e7901e61c8438b82010a9e01bc08b405f808603146aa803901da017c2a7806f0fd60cfc1b18969074a06b42338b4d02c22eca0d6cb49174e0666089834b0061017e0218039018a03b46aa805f0d2e07fc121822482f3136417440ed9aaa007448589390a72018423140c58086009c0768ad7018a2db40adc05d028b2dcc5bf811188062d92062c027018903b601380ad13f100e602183570086009c4fc80ed16e6190456b8a530a7206c41ac82030072322a076c02716da03165b984671335012e0ad8c2b0281010e013804b0a72010c54a89d511ce2a140378ded12ee14ec32380c5151a06b473640c5875e01261e38a2a8087012c29c80270086031458289e712022c041d780611bda044c0cc81431652081c323872d0dbe0d2c26c816f0cd22c9434d80490c6e18946a540c58a7203b40308ded0c8e0314466895913de03c40fc871b0401031629c8ded0c8e01bc29d8061022205140f680c502f107b60f78b53035b1cac3b681f882f32d344908bb6828b24fc490890a8223262c45989bb0cd2) (ReplayFast.packedGroup 6 0x274403084e514710186017805b006212ac1528025075e0f1c02589d10f3a039c29088f712660414492404b8d9a25aa018c025005e016c029844d05d61124035852109ca396417a402580b6014c0188061004a012c09a81270d9a135429089e91646041458941278d9a240a025c6cd130d00c602d802f095604e41528127028a04ec07880310e421c5c329804a828b173407c85d0824f051417c86cd024d051636680e68273113406182eb0063077c018413583be04d2018c5210061016e366805a81f30754490405b805e016c07c83af096a10fa02dc02f00b607d41e68e19096a290c25a89d11242292a02dc02f00b607540fa8d4f05e9016e0178d4f05d500be36686d1005d00c626a8160805f05d402d8053028a14f448d8b07133a2b6426a812d0a421edc272816108ae27ec59d819f0a7226742a98efb1ce204e4338820301ba1aac09e802f006211e417f417580b612b20aec7e903be078c4ce405b8da21b342ee805b133a2b640ae8b3b171e27ec2698521020a2d9a0aec05b028a07d44fd88050e5a1f2c091853d0cd2299c49082f30279016e29e855b0aba05d436981e103b6016c0128efb1ce236947748b8f0cce183c059810f136626340ae879882eb1b344ce81f5016d05ce1778e33012d009e1a8802681ef03dc708862682d303c407a899682c3046419e415d8efa1dfc37087cf1821056e1ef8432828b0bec20186d1134504f63668b7a826b014c09a81d5114904d60298025117d02de0ea805a815703dc05b407d97d60352023c3d701560b54023843b0bda17fc03e80011c01039e70280e6806314d401840bf8a4602fa02fcc9300bd04ce292830e818f151c3854065818e0192097c52717fd0366292864e815702ac06c405385c2014a070c2e101c104b60a581cc822f03445f540cd8bea0ffa064c9fd17122ddc3208ada816313a423a812e815b0f047594075859e0d1413c4073815a032202dc95b03c227ea02bc085198e38a4058404f815201d4063804f149a006200dc05700361a242e3401b8036015c2aa81cd062213e200fc3d705aa0ec4057805b060a007a02dc3b104ae02bc05480d9051e1024039801880370b846d6801a80af015c02d81cd089901b60e685c680b7015c0368d55126e016c0e681170b9a15043a1855f0fbe1c7c36680cc80af016c170801b0aaa04b46d685c709f2035c1d98d551cba14e408d85f908f6017430d84ef048a360c02b862b0286350c08a811316a904b609684e1089904b66aa805d126d030e3668eae81530974061842b0152024a039c0c700e504866008080823715d42bb816880cb01dc1118064822f148428e88aa8223187c08886230c52374a088cdd70c62375206cc2570762081202dc2e11c72006a029c025003611dc2ac401b88ee006a025c6cd13e1006e20285c700360c4402d401b880a0094070806100a635542aa811100360f940e6853909aa0f4c1d984ab09de036461e81ab0d62080c2fc804b0d7504466aa84ab0286155449b84ef1a86045409186d1120d03662558555126e13bc1228d43022a0f92029c02501ad006e1e982d3076612ac2aa8245186e14dc61081ab0bca23641308cff002a006c0a080d900a6080c14d83290501036669e84b70005016e02d80fa81af1b3420e407581b2035c03a804e820b150457f845f0e5103b603c81bc81c311dc07040e7919e077c4ad40e180c2009414386cd083a1b442aa84f91aaa2dec28d84db133a075407085410bba111473140e18aaa13e46aa8b7b133a07541d98539062239742fc85dd0bb611ec57f8ebd0e5606042e2871f1cf2246c7468a5480c3039c030882301c1018603080e78d9a2b0a030c02501c201843628d4f11f1018622485b51aaa07642dd81cd0a420c4429c80611bda191c3668aef14fe2bd45f88e7881c31b4426240c992da0b0c4bf40c5857e0a8a012c1f5004a0314070806d01ce0a9406440e78d92240c02d8b1a81c30094062855300de01aa062c0250da20162035c6c50d9a2cc202cc6cd160d00960fa86d100b201ac1d8802480d7031403640599c1a12741ec80e701c20eac67981e91b4a03041ec855317ea3ba435c806b00b22f5c10740e181c20732073ce0d00da03862aa829f09f103362d5892c804b0f640cf8e711df600942e1825b048d032658e805b1209031605783b11df639c42e18330817301ec06d40ad857a18e2053c5850fdd01ae0cf806b05620e52046c3bf011901a60cf83d91ce23bec6d280691dd1026e16783c117ce1e3204bc3c50ff902360eb895e810b0044006814880d30234073405f9a32342c0ae8c948093332420b894e808700fc1fe4021801e15ba004c021062200246aa802107e2002201cc00d0209002601086890072012400480431c7237ca021c03907ae008412b83b5008603242a981cf1df5010e01c80090296008419080428093001c01040398072012456b8b6d0012008459c8b85133614ac0a5836d00be37cc58282cf06862dcc212845d044e029c5bf405f960a266c07883a1059e0f041a1814b076a06bc13f871d0e422de43bb876f0a6e05d40fc8b7f0c8e11d435985fb0bfe015402f81fb021e1da4265837480bf27e40898c390371012601c804900122b045808b2d130a07741a382c102960db46b44049807200240a5836d069a008402483e70af614dc0848c53014e)))) (q (q (ReplayFast.packedGroup 6 0x1b1c583874700d6240c4c380f308fe0424351860d09be192c0d28d34835700244f48685027901ae0d5806a8013261c00481d11206074c58381ab896a290a0d1c16b164d056e23a85330a920b8c11685d50a2e178c02a849680d71b1c583400980122c1c0ad8a8700d62cac5918403162501ae09e816b0d8e01ac598415b80122c1c4c3813d0346240c025854902d63a3c5938b1b164602743f7815b1625068e4c3813d0296068c595854902d63a3c5938109163603cc04e870519b1068e0048b07077e261c09e831f0e561c7c3f7816516350026344813d024a152c01586831d1e2cc42978609150612645934007800e002200ec007003906760038bda8327001c235418d800e2be20c0c007179d05e600389c082eb001c5a14173800e2d620b4c007179105860038a1a82bb001c5b24145800e2e1209ec007165904ee0038b2e8273001c4a24135800e251a096c0071245049e0038aba8247001c55c411b800e29da082c00712ed03f600389a481f7001c53a40f9800e297a07bc0071779039e0038bba81c3001c57b40d7800e2eba064c007137d031e0038b568187001c50e40bf800e2e7a05cc007162102de0038adc815f001c54f40ad8206197425440a7933a075c4ad40978d6a15aa04ac6c70d9e270a01ec007012e2e1c04a8adb0c6a27f401e80a7170613ac48e84e716fa132c4848b77167a151c1e1859101e6267a04ac095012f001c5c3803d014e2e0c275891d133e07440ce89fc812b001c5bb80970f5a2e1c01e80a71706139c5be8b69015a2a6405b8095015e10cc5b840ad97122ddc30880970eba0a540538b8301920afc45e8da5167a02cc05640b7800e2ddc04b87ad17122e1c01e80a71706139c5be8b69133e02dc2368b711212109405f8b3d0bda09fc06140b7933e2e245b48b7708c2029c5c185cb016e27f46d283d91afa030424280b90bad02de0038b87007a029c5c184e716fa149c275891d01e618445b4846109962bfc063872b09fe1bd4243409796ee001c3978b87007a029c5c184eb123a02dc4fe80970226242459e40b7807a029c0ce8b82807b00f40538b82807b001c5c3854916d202dc5be856709ba00f2061cb0917c2295a05bc00702d62e1a055c54702e500f60038b870a6214bc523870518f20a340038b87133e14c45b88a99007a027467a40a796ee100c5b440a5873a1bc430540a387ae13ca034c425055e3aea025c0070146012c00486c71795012e051804b04c60294034805d076d02960528e03192211b426584ed05ce029c3678bab1786189c40e80aa814f27945958b1f162e074c23340a58d8e09c2051c06d00df001c00484f880db012c131806d00d203f41db406d8d9e0136025804d00da1b1c0518a1f1c06324423684cb09da282c50a852b00dd028e0e980dd13922ed42018b9480df11cc07b406d9366100c4d3404d8d8e2cc42998e03192211b427681a280971b3c025804d0d8e2f32026c6c700962efc2018ba08097012c0038009009a01ae00383b50012037c1da85330d621abc2fd857f00521f947404061942a074c4dc404b80961b3c543404b80960176003800900b718d40fa4059800e3244004404b80961b3c4eb404b800e0024025804d89da3242025c6cf156e2ac40268978808f011c538864d147d011e3258651148900f65c48a990be62dc2018cdb90be217bc552402f821e026a012c5f10bde2a4a00dc36f07dd004e1a083991835001e00380130062006c0358025096a049c096806f0a9e00f200dc0131a9e004c01283cd096a006c017844d05d6153c061813b0d7a0b3c1a1871d0cce1ddc1d182f51d0e3ba4224810f0bed01161e58468807b1b3459540319b5a0382017c9090035009621f8d4f0025006e36280070481004e368855509f2001c14b80250026016402e80e08027009400382970aaa13e407d806d0df6035c00d85410d9a177c00980e1039235542ee85db080200c2012c007052e2424017804501ae150401285c70d9a13842ef85891d690096012802f000e0a5c484854f0aaa13e436685df1d6a09fc09e8475045a13a401e84be808b155427c80250a720b8400382971212153c0cf8efb07b21bec2e3836d014600f4116810911e205a46988423097a071a01ec5fd0bf20152017c007052e1b342ef815d0df602da012c007052e24242a7855509f201b437d801b0d9a177c75a827f027a14dc23a85d509d208a411782328037035c0ea849e800f1b340038025005e38e402280e7003600f2022c007004a210c01ec69700d500be003855509f2004c01e8d55005d00f60ae801a805f012c26980250aaa13e40038013008e176c1d985df0bba14f471c80d7016e00c407d811b0a7200f43578eb50cae0f0c0918045014a0ee2009c6d1160d001e3668025000e38e41eb8013005e039c34b8025089a04e417a813b0e3a10fc6f483c7044206ec1c285a680a7037449d402f804a37bc34b80c301f20bd2009c025000e1a5c17540078d9a009471c80d70aaa13e429e85dd0bbe07540178eb5000e176c009808901f6134c01840138bba155427c83d70a7a134c01880fb0a72012c0f986470d561abc2fe820309461af4022850d0025012e368813c80631484053402f81f2177a012c05b00a600bc0128031075e0f1c02586cd1485012e366802f00b6009401884ab054a0ebc1e3804b0a42) (q (ReplayFast.packedGroup 6 0x2d9c5ca83bb0149035e64f8625193902ee05c864d017d02c6695815f197d02b60568413199502b62088049809210644a740ab92aa075c4ca40a78a123a9a04ac05d124902266a28cb3029e3472039c1dd012901b605381dd03a227ea02fcc9300be01b40a781671a8501b66578153194501360268b9880cf2d9c5ae8acd16be02ac4f94051933a01444de405381e207446b2402780a62dbc033801d01ae00ac7548bb10cce009c3a3810f00da002409287850d062e9425e852f17562ea42a180d90176133a036c05308ee2dba013c0d700a62dbc4d68ea90cce00ac5d88067003a282c0e8806d001209b438e877707462d2c4848bab0a8a0454013406d80ce007406b805316de26b450581d100562ec41d481250d0607a42978b4b03322ea2029c067003a035c04484cb135a01b45d484e717560d4c0298a0b00e63a5a029c06701ae0734029406d88fe01b44d68067003a0e740ee80d70d8e2ec40e68909141606645a5408981ae324402940738d8e06dc5d8406d809a2eaa033c06d00ce01cc5d8406781ae14145b78067009a06f45d540738a0a1b1c5b7406d8a0a2dbc06b806d00120f4c248805280db0b84036850516dd01b61ed804b01ae13ac2a486c71d362ec2035c39d0591019e5b78b4b00ce00240358dff0162012a035c6c71762035c3428a0b1242056c5d5406796de3554029c6c71761014602880c9009a014c342895a80a7013425583db036a06740a8853309da01b42598103015a3084286827319e20c2c4068085031d01360a8806b09560f6c033805300da01340398137011212441e98403169d0226039806b00a6013409b83db095601b40b286c716b60d6c64140738112019a029c06700d60144029807301e602262018bb480e712ac278854b19e20072033c07300ce014602888b480cf01ac03981b50956074c1ce8053011224ec26c8353022a323c04680f10d8e1cb40048bc70e2e1dec36f8491037605dc1e983d70c8e019c5a88aef0cd20af4322869b14de05b410a81c68113074c09b80dd01e6243400483d30922116a029c39d03a604fc49d8053026e13342938009121a06bc1e9872109221f14099894880e701ac25583db00da01345ca8137168a0f4c2488df480d70544039805b02a201cc50a84cd08e60f6c255806d0a961b1c50f853303760ecc74786470d62280c5088a0b0bda01aa039c15100e6233c50a895b09b207040ee860b01e6069406e872107a600243e284910266287a039c4ab0112070c03940898112052c0e281c0811300742368e0308b501360a8819d192205440ce8533036a12ac265808908ae11b427889b9009a26b44d98473076606ec21286b10c8e17b40834089833a380c0a8405182a2052c028898d12b6075c490816f001202546aa89b880a3052c02840738d8e2f1a028c95b027e13641a983d3012a1244028800901ea26e2028c52f07a6152c0eb8115077e0b8c02882390d7a39ec1cb83850cce02340d4807308e202244b58517062a055a0cec6c713850546003819c8297052c00386c70301052e0a584ab02a202520e4c0070301071e2e48974804f136401341bd8a9213ac74d41bb8a66391a093c0d11b490316003812b03761b0c07b813502e613e477d866707b2001c71c8d031b4a3ba40c681270166043c1e080c50eb61dec62a811b19e604ea0ddc0071cb213e2095ce3903e901a66318419083636da02ec1c90a9a06ec0de8da501661b3c5af8611039e1bec02e8b6316d2150c34e81c71322065c296812b16ba01a423985d316c104ae2a683d917ea3ba409580351b4a0304076846d01b5071e0e481bd0d9e2d7c0e786fb16c6150c0dd86f716660f043088da501662a440e38eb30ebe1e4475d862d16b9073e0e481bd0d9e234c0e6cee919223bec25e81519b4a0f6431a854d033e14cc0288e031922313423688d509e20c542f081508393001c6cb41c785820afc54841bd8c6a111c46a862d02d606f200dc6f3003506fe63c832c837706fc0dd816b088d06fe36181bb1d6e016c31a8af111f2260429380f30c6a06ec75b898115d618b46818ae51502117421283a5013a17cc24d41bb837618d43678ad115aa100c56641bb8d9e3694060819f0a9a18d445e83d90376016c0df81c715a614bc6a4847509ce11b470f85b9159a395c21684bf09c604442bb85d8838f18d400e817111e507060ee839d1d5506fe31a862d08fe23540dec57707f106ee2998423192106e60038126820b04144b886cf12f104164bc810500561b0c4bd40138226075c00984f50f2613f45f1403180622aca0dbc0f11aaa00220d9c9730be226ba0d8c56513a617c450641ad8886282a0d5c979092626b20d2c115023227c20d1cd2d1ade057c660416d93ae2ac40b78ab6820f148c083406b884a148c22c8106801300244f4806b166204f475b8b06827b04f400489e902da240c0358b310a66068c59584eb0e6d068e0b6890307b612ac025416d82da2c9c00489e909be0d4c0d18987073a07146f041a383ba261a0b6c13d001227a40b6862d163505b600489e9027a18d456183bd0356240c0358b3106a60f6411c8987150e07740b6406b930e04f43638b0700d614bc097c1250d0501ae09e800913d21b1c583852d0752068c595806b12061a8c593864b025e1f1440786a70d1218b454141a3827a068c09e800913d2) (ReplayFast.packedGroup 6 0x740b2804c80d7000c026804b0136230c0158a0504da18044f08a01001607a4250402b80560132001c04d0056023438e8de9009a000c297806b0d8604ba035ca05172601340098aff0161000e046806b00061c8438b83cd012a2c545cb83ab03d2137c1f5806f067e027204ac09502f6013204ac04d011a01ac3908717009615ac26584f1121201bc1a58095013b026c5028b97022631fa04ac06b009a012c2b584f1121201bc1a58ea9097a199c04680030d86025423b89e0812b1c743bb8de91cda044c2a38d41032607f2046c04d00eb1d1c7548075097a01742b540758096025c02ec05d024901ae02589270d862492001c04d0e421c5c0018075005601aa03ac0030e421c5c026804b013614b4361892517320d4426c840706fa043c3a38a0280d70134025809b124e2e6c26c8407021e04543a38a04800701342a4809b0e421dbc025800300de09fc03a806b03f2249448f86c31a9211d436a892680d7013404d827f00d501d6037804b013600740fc806b8c8e1934682816b172d000e026854905c2012c035808302123a3c00e83511a2e04c468d867f0d0e000c68f8675052618341d78533005101ae0b5804c80b71c3468f405582ca0072026c09b009a02e4025812d000e02fc13687210ede041c03780bb03f101364b280f880970fbc1b48365147a0fbc1af806f06d2012c04d804d14b609fc03a811d0ec62972026c52f09da1a140b58e37139a248452e404b896a03e2019c16502b9004e36780b51bea004c299804d00661e04492403380260134484806f069200cc02d83db0149004e6fa80330096016c05a854b0ba635546fe805508ae11b456f8925039a04f4501802717220e640468013058e033c5cc4055816a380c6fa40339bea00cc70180b48067012c02d80b508ae11b456f802717220af42a58aa11bea08e429983b500660f64358806f140617fc2fd82c700aa01345cc8d55124204f2025ce2b0136035c06483d7016a031c1df809507b611b4035809d004e2e34161853309222c2c06c8b8b0a4e03bc00e8781009503661eb80b50a961afc30c86bd0b86032404a826309060872035c0b5019211b404d80d707ae152c06383bf012a016c06c852b0a4e009c5c68b8b058612442e98b0b00d6007206cc09b0d9e031c2a3805b012a339438e8de910ca02cc39187ad016a032423680d708ae0f5c2a58ba1004e14cc06f8491084a10dc35f86bd070a04f42f685c30c321aac10e8a610c8e2e540ab8c6700dd035e0648457016a025402d86cb0a5a11b40138b910bea1fbc04e840a81931b1c06440cf8ce601ba064c6cf016a380c5d040c7816a18d43c54095812a02d41eb82390d9e37d204ac6cf1541016e02d809503ba026a04ac0950239016e08e805b016b001c36380be81632b840058b68815b01745b3405f80be0072054c9f703a2266204dc09b135203f4400802b1321026e36189a680df026c5a3806f0d8e2cca04dc09b023a01745a2409b968a01744f681751682152c7478b3f046e2b1c06f83b51312119c545406f968a017408e817500162b1c04d8b3f00ba01ba04dc16502e901f61e5854d033e14c45f6842280df27b411b8b4080a70ff46f583fa8093020c5fe8b14803f095c00f83b10915011e5ec8780808b072402380c7009204e4022816102260f0c03e80e70a8e014c064404580de01146818122808b01bc0648197008e031c024813900fa0d0c77d86670392011471c869d0136038203ec00908ee01ba022c0490272011c063810f022604640b0804502d1013e1ed804a8093001c02484f906d203ea024c3ef00dd011e0a88145000e03d40c0401b80921054056400b81120f243ec83ef07da0e0c1c2800b06d2006c023804f01fe040421d8731198e01f2027c3c907de0fb41c1800b0036396c023c3ef07920fb41c1800b00360e141b486f30fb23894044804f030630542b580cf0c6a27243ea86090bae011c08e81a71449011e306860901e6011c6ef84171bb1013e1f783c907da0e0c005801b070a0da4044804f022e063c27584ed07f22584279404f87de0f241f683830016006c2b584ed03161c1406d401b88da3a3c027856b0a1a060c0c480ea80170f241f68089003622e400583830c6a02c405a80a90a6211b474780191112143428f40b5816202241fe83fb0af215d440a40b181120f2400d800b07da0e1c1f787d91c4a18d4007807b1d8600ec06d80d508da049400e860900be158c2b080b5091e145c18a825f047a02c406c811d051102d604483c9003601ec01d80db001618d4761846d003a017c2cb87d91c4a182409280d50de61f547298583023e02c406c81328163049405a80b1029a055406b40d988360362058c125016a02c43158d52824300dc090400b8792022400d83c90de6042429783ed070e0e141f7800b0a961a0c7478129062a0adc15d823b0ece0352099c083023a0b92044c3c9020e0fb41c2813307de0ca415b82b9070e0cac62487d91bde38940f386730a963a3c18a81290a963a3c00e860901e6025c09285d701a2068c04486371aa205546674129821204a42d641339d52041e00380f507de0d7408d40b59ada02d43198d86816b0f24712846d0169040e299800681eb0fbc1ae86c301f503ce07980f5145e29a207ac5f10bde289a079c027030e28b206cc62f0c4a334a052cb45134e))) (q (q (ReplayFast.packedGroup 6 0x114382803500aa02ac01d80d30072022c00b80130c62029405c80a700d9005e0698045017a1c143cf8577008e00d402a80491962332c5f4816302b2327465384a501c6029c05a8143028200ac0f48016809301ac6408d8102be34cc05484a4807f0a2c6634039807232fc0358db6807301bc0348cbc806b01140578008805b01fc05b80af012d00ae046802b00f9007e02081dd00a1004e03780828013024c0098e3d0072093c125836706c20da401f805d0012396c021817d01ae03fc2bc8575019e013c33b8025051a0e3401a806514761aea004c093002638f401c824b049e0d841b4803f06ce007c0958e3d0496018c0118053001e00ec06a84c7052a0022011c08502920fec02d80488013018c02e8e3d00a6008c01d80d5023e015c02f821f00b2002401680611ab601ac655406180c219440018da880c301845bd405980ba0444318862300d6334202bc077017e0164756403f812617b4406809d0132095402580010022003419a8e2d1c7201dc0a480b5092900e604980c3006600e475b86971bb602ec064805704aa007a01cc0c3012600cc0098039011601740078335007600fc04e80990b42120c06a81950216181c2f28d5506d62e3c19282b9019500e604980c3006617b406b81950112308410f803881130dac484804f0111035e3d280068187035c03380a90185035e0498609018f03cc02e405783ca015c06a40938152030c0638a888037024c00d407580ea006a067c79b00350126024801a80ef01dc00d40cd82ca006a029c0530035002e005801a819306f400d4097812e006a063ccf100350316740801a8143028400d40c38ba6006a060c737003502fe30b801a81770cec00d40b9824a006a05bcd49003502d62a4801a8167158400d40b189ce006a057c4ed003502b6275801a815714bc00d40a98a96006a053c54d003502962b3801a8147158c00d407f8ad6006a00fc191031e01fc00f409d9bf200cc207404b8bc6012a04dc16b0035010604a8e71003636940608e391476067c04d852f1a9201042368e568137006c2a68e8f07f102565c0802b16e9001e6d3800681273a040518a3a811f00ac5c0408d8152075c0ee89568117203402e4089944629542f98a4e80bb0174034806f19990176667806b1ba5009e02e81d3004d00f62bb83f30859009e0d581050be606ca012c03d004a2a5c2f880cd004d020e0348cae80fb162c055407b8e0a2a2406d405580aa006a03cc4bb12c101de3018c890631011e045843d0859007e0c5817f0036011c00d801f00ee0d7c770843900160b4203bc01b1d52007e0c5801b0ad600dc068830b00fa007c00d818b030a01ec0698a8907fa38f414681a700921694288847901da024c636804f144501d601b8052809314bc3b2401f80ee062c03e804900ea23b400f80d1009e05fc04640758036152c03d8074803f01f400d854b00f6007c03ac27315110126024807900a1007e0c5817f0bae01dc0c280d301a2022400f8079010627ec03a8b808107074c4e840798106074c03c401f8bae012467680490bae02340e982c30582271400f89c6811b272c03a8a508113175c02880491296259c03ac07506a9020e0248a5480fb062c0bf801b008f1524023407b8036062c6e840798092274203bc01b02fe062c0c2854d03960e246ce807901a207c405380ea80071374001407589ae000a037c41b000501ae20c800280d3105c00140678e0a06fa01cc1031915005e00b803880bf000c7298068808b11b400dc01b008901760d881ac803301ec03b8018803b06540a3801c8067040c1da80330d5d016e07280e9009900ce003854b006501360c7805e806700cc74d800680971104216808f01a900ce003803308da165a024c5cb000500ce7018006805f0d842eb401b800e13e4361801b000e046a00dc0c5000e1b0c061847701ee151c0bc813b096a04d407881d100360d74017401b818a001c36180c3079a11dc0bc81d1027603c407b854707d20eb40dc801b011200be0b982350d021cea015c4030005006e07b86410319004e00d80038026000c46b8013000605742a5853305c600ac5ae802f023a38dc18e85691dd239c477d84cb01660c5422b810f0c1e199c25e8b5f0a2e2d8c212854308e211543e684b8805f026c009800300562d74295815d005e35545818033099613b4273890f16c60d441be80ad13e500be009800316c201240178b02809300cc00980030056057424883d707a60f6403789f302de2d8c275890f0226019a019c013000632440ae402f8026000c04d827f01ba01bc4848b628057004c01980038056000c04d811d07961bcc05c83ef067e340c0578007017e1a740cb8efb1cb238e4774866700de00bc05b402b800601d408e4003809a000c297802b00ba1c1a001c04d00561534001804b0136016c0358601009213c4678807c8093016c001809b00d61804015804900fb2e2c3f78d0315350126015804d117a01241d5854d00fa33c2035c04907560134015854d0096007467884f1117a01f202dc02b1d6e000c025809b124e2e5c73c8d03154501260158eb700961834041810900b500ae015808d0006026c024826d033614ac5c68c31172e0d44078806b009a004c05883c502e20a845cd404988ee01ac001804d0096026c024852f00162afc5868165025e08dc585408d8096) (ReplayFast.packedGroup 5 0x1340128021025600bc0114021808a010c001801307fa00340028017002200e402680ab00410096022804d000602ac01a80218182050200bc0ab01661b6a003c01301aa000c02283150042175c71e8025002e0ff4146800d000a02ac05484950a2e001c24780c6804b011418a800301560fdc51d843b0152068478040218506004c06a804500420ad471e824a8043004c06a8045147638f41fe8de7001a00ec010401f803e00246de401f801218ac6ee4003808a000c1fc4017808a1fc40198070801718dc3128dc080131884319862f1b7d000e2bb85750152000c00d86bf0702002408180288013004c05480030d7e0e04022800100360e2c2048609001239ec2bb807900560fea004ce531512016402f4003947638e40548013008a0fec050800f001a395c00280090a2e002c0518002801301141fd8011014238e42bc847d0016000c25d801a8007011454480671ca60264000802500be01741618631004e00c40018d8080030114000803707fa169409380470012015402080131c7a005c05c806d007d00060228e3d0082005c00080130092165c0258a3b07f2007c01f404b8026035400080451c7a011c02480b3009601042cb80070012015414680b9052a38e4079806d1ade33846ae82f71b0d012e125824f023e0c8c19486bc8093004c06a8047008a38f400080490496093c08f82b5064e28ec021804c8093011c020805d0026011471e828d0092087c00380f28093004c023804100ba00240228e3d051a02e4024801d06e6308407940498026011c020805d008a38f414680d701e5011e1418000808300042418045000200cc2d087f0802f011400b80410136396a020c041008a000400b82831c7a02e4009807500a60354026800f083e092c52a40418002005c0248055008a38f405c8041002602c4033809900da011a024c2830011005e05c8094800302e40008b75002e026c0474017802e002402a80b900020104009804500da38f40338099008f069c54b4025808a019c5448099004a0172000c001008a004c02380ab01520292023ce3d043e2a2402f809907c600fa000c017001201540228e3d0026028c2cb8001013602640868073007d000600980450b2e02cc05180170012015471e80b909e2014424781dd007e17b417e80010096145a01fc28d034e001c3638abc8077029c125824f03d638b2004c013008a002401a80ad07f20fec2bc8577002211f4015401f815e015405880b9003e01b201cc0b501563902015c0b30146003c006842d18e1005e75c85bf0189004e022879f0e0a38f401d87d10aee02ac02380130166123c28b8387072600fc04f4013817a)) (q (ReplayFast.packedGroup 2 0x15e42ba809b001228ec054801b0d6e029433b8007002e021c0d0839300320482003c045006e0ff40688003007a00540488157010100160038001000a166c2d08008800b001c00980d5000201141fe800f000a0c4c240857d1d72002600f800900150016009804507fa003400280110086000c01c8017003a) (ReplayFast.packedGroup 1 0x200b4066807a8003001406880030156000400980451b4600dc185803507fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24181 : (runProg 6 (evenMask 217) (s24181,get4 s24181 0) p24181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h60 h64 h72 h78 h80 h88 h98 h100 h103 h120 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,(R Z5270 u100 100),Z921,Z921⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6074,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,Z2780⟩,⟨⟨(R Z191 u100 100),Z4450,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1128,Z5429,Z1128,Z1128⟩,⟨Z2146,Z6630,Z2146,Z2146⟩,(R u64 (R u60 Z3058 60) 64)⟩,⟨⟨Z500,Z4986,Z500,Z500⟩,⟨Z1354,Z5593,Z1354,Z1354⟩,⟨(R u45 Z2307 45),(R Z7080 u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3375⟩,⟨⟨Z600,(R Z5113 u78 78),Z600,Z600⟩,⟨(R u93 Z1484 93),(R Z5739 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),(R Z7468 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3585⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4062,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z967,(R Z5313 u20 20),Z967,Z967⟩,⟨Z1837,Z6202,Z1837,Z1837⟩,(R u64 Z2842 64)⟩,⟨⟨(R Z269 u8 8),(R Z4906 u78 78),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1160,(R (R Z5469 u100 100) u120 120),Z1160,Z1160⟩,⟨Z2178,Z6761,Z2178,Z2178⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z529,(R Z5015 u100 100),Z529,Z529⟩,⟨Z1389,(R Z5627 u103 103),Z1389,Z1389⟩,⟨(R u45 Z2333 45),(R Z7200 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5150 u78 78) u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5784 u100 100) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7541,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4142 u78 78),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1029,(R Z5347 u20 20),Z1029,Z1029⟩,⟨Z1960,(R Z6330 u80 80),Z1960,Z1960⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z328 72),Z4926,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1210,Z5516,Z1210,Z1210⟩,⟨(R Z2237 u99 99),(R Z6824 u88 88),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z560,(R Z5043 u120 120),Z560,Z560⟩,⟨Z1414,(R (R Z5664 u100 100) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2386 45),(R Z7299 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3495⟩,⟨⟨Z750,(R Z5185 u78 78),Z750,Z750⟩,⟨(R u29 Z1564 29),Z5838,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2605 113),(R Z7678 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4298 u20 20) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1091,(R (R (R Z5378 u20 20) u100 100) u120 120),Z1091,Z1091⟩,⟨Z2036,Z6426,Z2036,Z2036⟩,(R Z2995 u124 124)⟩,⟨⟨Z429,Z4955,Z429,Z429⟩,⟨Z1307,(R Z5549 u100 100),Z1307,Z1307⟩,⟨(R u60 Z2261 60),(R Z6941 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3335⟩,⟨⟨Z577,(R (R Z5076 u20 20) u78 78),Z577,Z577⟩,⟨Z1447,(R Z5710 u100 100),Z1447,Z1447⟩,⟨Z2466,(R Z7409 u80 80),Z2466,Z2466⟩,Z3543⟩,⟨⟨Z793,(R Z5237 u100 100),Z793,Z793⟩,⟨(R u64 Z1624 64),(R Z5982 u88 88),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2708 113),Z7835,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z928,Z5280,Z928,Z928⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6090,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z221 65),(R Z4514 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),Z5441,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2159,Z6662,Z2159,Z2159⟩,(R u64 (R u60 Z3064 60) 64)⟩,⟨⟨(R Z508 u78 78),(R Z4992 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1358,Z5606,Z1358,Z1358⟩,⟨(R u109 Z2314 109),Z7165,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3405⟩,⟨⟨Z607,(R (R Z5128 u78 78) u100 100),Z607,Z607⟩,⟨(R u93 Z1489 93),(R Z5748 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7475 u80 80),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4074,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z979,(R (R Z5319 u20 20) u103 103),Z979,Z979⟩,⟨(R u109 Z1905 109),Z6238,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2847⟩,⟨⟨(R u72 Z277 72),(R (R Z4911 u78 78) u100 100),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1170,(R Z5477 u120 120),Z1170,Z1170⟩,⟨Z2185,Z6776,Z2185,Z2185⟩,Z3202⟩,⟨⟨Z536,(R Z5021 u103 103),Z536,Z536⟩,⟨Z1395,Z5638,Z1395,Z1395⟩,⟨(R u45 Z2337 45),Z7224,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3460⟩,⟨⟨Z685,(R (R Z5155 u78 78) u100 100),Z685,Z685⟩,⟨(R u29 Z1510 29),(R Z5798 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7549,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4182 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),(R Z5357 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u98 Z1969 98),(R Z6354 u88 88),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u72 Z334 72),Z4930,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5526,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2241 u99 99),Z6857,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u64 Z3278 64)⟩,⟨⟨Z564,(R Z5052 u120 120),Z564,Z564⟩,⟨(R u60 Z1420 60),Z5675,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2409 109),Z7312,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3503⟩,⟨⟨(R Z772 u80 80),(R Z5195 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5853 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,Z7797,Z2628,Z2628⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4322,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1101,(R Z5388 u20 20),Z1101,Z1101⟩,⟨(R Z2053 u8 8),(R Z6462 u88 88),(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u65 Z447 65),(R Z4962 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R (R Z5562 u103 103) u120 120),Z1322,Z1322⟩,⟨Z2272,Z6956,Z2272,Z2272⟩,Z3351⟩,⟨⟨Z581,(R (R Z5083 u20 20) u78 78),Z581,Z581⟩,⟨Z1456,(R Z5715 u100 100),Z1456,Z1456⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7423 u80 80) u88 88),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3550⟩,⟨⟨(R Z802 u8 8),(R Z5243 u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6006,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u113 Z2720 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,(R (R Z5288 u103 103) u120 120),Z933,Z933⟩,⟨(R u35 Z1823 35),(R Z6122 u88 88),(R u35 Z1823 35),(R u35 Z1823 35)⟩,Z2797⟩,⟨⟨(R u65 Z239 65),Z4546,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1146,(R Z5454 u100 100),Z1146,Z1146⟩,⟨Z2165,Z6683,Z2165,Z2165⟩,(R u60 Z3068 60)⟩,⟨⟨Z516,Z5003,Z516,Z516⟩,⟨Z1369,(R Z5612 u100 100),Z1369,Z1369⟩,⟨(R u109 Z2322 109),(R Z7188 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3427⟩,⟨⟨(R Z614 u80 80),(R (R Z5138 u78 78) u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),(R Z7484 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z986,(R (R Z5330 u20 20) u100 100),Z986,Z986⟩,⟨(R Z1945 u34 34),Z6270,(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2853⟩,⟨⟨(R Z298 u78 78),(R Z4915 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1190,(R Z5490 u120 120),Z1190,Z1190⟩,⟨(R u35 Z2197 35),(R Z6787 u80 80),(R u35 Z2197 35),(R u35 Z2197 35)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z546,(R Z5031 u103 103),Z546,Z546⟩,⟨Z1406,(R Z5648 u120 120),Z1406,Z1406⟩,⟨(R u109 Z2357 109),Z7241,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3465⟩,⟨⟨Z695,(R (R Z5167 u78 78) u103 103),Z695,Z695⟩,⟨(R u93 Z1531 93),(R Z5812 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2579 49),(R Z7661 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4246,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1042,(R Z5367 u20 20),Z1042,Z1042⟩,⟨(R u35 Z1984 35),Z6374,(R u35 Z1984 35),(R u35 Z1984 35)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u72 Z386 72),Z4935,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1266 29),(R Z5534 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2247,Z6870,Z2247,Z2247⟩,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z568,(R (R Z5063 u78 78) u100 100),Z568,Z568⟩,⟨(R u60 Z1429 60),(R Z5689 u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2421 109),Z7383,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3528⟩,⟨⟨Z778,(R (R Z5204 u20 20) u120 120),Z778,Z778⟩,⟨(R u93 Z1591 93),Z5954,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7810,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4362,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1108,(R Z5401 u20 20),Z1108,Z1108⟩,⟨Z2083,(R Z6478 u88 88),Z2083,Z2083⟩,(R u127 Z3043 127)⟩,⟨⟨Z471,(R Z4969 u100 100),Z471,Z471⟩,⟨Z1330,Z5570,Z1330,Z1330⟩,⟨(R (R Z2292 u100 100) u124 124),Z7011,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3357⟩,⟨⟨Z585,(R Z5091 u78 78),Z585,Z585⟩,⟨(R Z1464 u124 124),Z5723,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2495 49),(R (R Z7430 u80 80) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3568⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5254 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6022,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,Z2749,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4050 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R Z5299 u120 120),Z954,Z954⟩,⟨(R u35 Z1827 35),Z6150,(R u35 Z1827 35),(R u35 Z1827 35)⟩,(R u127 Z2828 127)⟩,⟨⟨Z256,(R Z4694 u120 120),Z256,Z256⟩,⟨Z1153,Z5462,Z1153,Z1153⟩,⟨Z2174,Z6753,Z2174,Z2174⟩,(R u60 Z3072 60)⟩,⟨⟨Z522,Z5007,Z522,Z522⟩,⟨Z1382,Z5620,Z1382,Z1382⟩,⟨Z2329,(R Z7195 u80 80),Z2329,Z2329⟩,Z3436⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5142 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z5775 u100 100) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2550 113),(R Z7509 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4126 u20 20) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,(R (R Z5336 u20 20) u120 120),Z1019,Z1019⟩,⟨(R Z1950 u34 34),(R Z6307 u80 80),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2859⟩,⟨⟨Z320,(R Z4921 u20 20),Z320,Z320⟩,⟨(R Z1196 u88 88),(R Z5499 u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2212,Z6798,Z2212,Z2212⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z555,Z5037,Z555,Z555⟩,⟨Z1410,Z5658,Z1410,Z1410⟩,⟨(R u109 Z2363 109),Z7284,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3488⟩,⟨⟨Z745,(R (R Z5174 u78 78) u120 120),Z745,Z745⟩,⟨Z1553,(R (R Z5824 u103 103) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2590 49),(R Z7668 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4278 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2031,Z6390,Z2031,Z2031⟩,Z2989⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z4942 u20 20) u100 100),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R Z5538 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2252 60),(R Z6902 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3320⟩,⟨⟨Z572,(R Z5068 u78 78),Z572,Z572⟩,⟨Z1441,Z5700,Z1441,Z1441⟩,⟨Z2453,(R Z7403 u80 80),Z2453,Z2453⟩,Z3538⟩,⟨⟨Z784,Z5220,Z784,Z784⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5970 u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7824,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4434,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1117,(R (R Z5413 u20 20) u120 120),Z1117,Z1117⟩,⟨(R u109 Z2116 109),Z6514,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u64 (R u60 Z3053 60) 64)⟩,⟨⟨Z480,Z4977,Z480,Z480⟩,⟨Z1348,Z5579,Z1348,Z1348⟩,⟨(R u45 Z2299 45),Z7029,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3368⟩,⟨⟨Z591,(R (R Z5098 u78 78) u120 120),Z591,Z591⟩,⟨(R u29 Z1470 29),Z5733,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2508 113),(R Z7438 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3574⟩,⟨⟨(R Z904 u20 20),Z5263,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z6046,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,Z2768,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R (R Z5273 u100 100) u120 120),Z922,Z922⟩,⟨(R u35 Z1770 35),Z6078,(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R Z2781 u120 120)⟩,⟨⟨Z194,(R Z4454 u120 120),Z194,Z194⟩,⟨Z1138,Z5434,Z1138,Z1138⟩,⟨Z2152,Z6634,Z2152,Z2152⟩,(R u64 (R u60 Z3059 60) 64)⟩,⟨⟨Z501,(R Z4987 u120 120),Z501,Z501⟩,⟨Z1355,(R Z5598 u100 100),Z1355,Z1355⟩,⟨(R u45 Z2309 45),Z7087,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3378⟩,⟨⟨Z601,(R (R Z5117 u78 78) u100 100),Z601,Z601⟩,⟨(R u93 Z1485 93),Z5741,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),(R Z7470 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3586⟩⟩,⟨⟨⟨Z35,Z4065,Z35,Z35⟩,⟨Z968,(R Z5316 u20 20),Z968,Z968⟩,⟨Z1871,Z6210,Z1871,Z1871⟩,Z2844⟩,⟨⟨(R Z270 u8 8),(R Z4907 u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1165,(R Z5471 u100 100),Z1165,Z1165⟩,⟨(R u98 Z2179 98),(R Z6764 u80 80),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3158⟩,⟨⟨Z531,(R Z5016 u100 100),Z531,Z531⟩,⟨Z1391,(R (R Z5628 u103 103) u120 120),Z1391,Z1391⟩,⟨(R u45 Z2334 45),Z7207,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5151 u78 78) u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5791 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2555 113),Z7542,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3649⟩⟩,⟨⟨⟨Z88,(R (R Z4150 u78 78) u100 100),Z88,Z88⟩,⟨Z1030,(R (R Z5348 u20 20) u120 120),Z1030,Z1030⟩,⟨(R u98 Z1961 98),(R Z6341 u80 80),(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 Z329 72),(R Z4927 u100 100),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1216,(R Z5517 u120 120),Z1216,Z1216⟩,⟨Z2238,(R Z6826 u88 88),Z2238,Z2238⟩,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨Z561,Z5045,Z561,Z561⟩,⟨Z1416,(R Z5667 u100 100),Z1416,Z1416⟩,⟨(R u45 Z2393 45),(R Z7300 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3498⟩,⟨⟨Z767,(R (R Z5188 u78 78) u120 120),Z767,Z767⟩,⟨(R u29 Z1565 29),(R Z5839 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2612 113),(R Z7679 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4306 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R (R Z5380 u20 20) u100 100),Z1095,Z1095⟩,⟨Z2038,Z6430,Z2038,Z2038⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z4956 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R Z5555 u120 120),Z1315,Z1315⟩,⟨(R u60 Z2262 60),(R Z6944 u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3337⟩,⟨⟨Z578,(R (R Z5077 u20 20) u78 78),Z578,Z578⟩,⟨Z1450,(R Z5711 u100 100),Z1450,Z1450⟩,⟨Z2472,(R (R Z7411 u80 80) u88 88),Z2472,Z2472⟩,Z3545⟩,⟨⟨Z796,(R Z5239 u103 103),Z796,Z796⟩,⟨(R u64 Z1626 64),(R Z5983 u88 88),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2713 113),Z7844,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3873,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z930,(R Z5281 u120 120),Z930,Z930⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6106,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,Z2785⟩,⟨⟨(R u65 Z227 65),Z4533,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1143 u88 88),(R Z5444 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2160 u34 34),Z6678,(R Z2160 u34 34),(R Z2160 u34 34)⟩,(R u64 (R u60 Z3065 60) 64)⟩,⟨⟨Z509,Z4997,Z509,Z509⟩,⟨Z1359,(R Z5608 u100 100),Z1359,Z1359⟩,⟨(R u109 Z2317 109),(R Z7173 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3413⟩,⟨⟨Z611,(R Z5133 u78 78),Z611,Z611⟩,⟨(R u93 Z1490 93),(R Z5754 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2522,(R Z7477 u80 80),Z2522,Z2522⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4082 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z5322 u20 20),Z980,Z980⟩,⟨(R u109 Z1906 109),Z6242,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u64 Z2849 64)⟩,⟨⟨(R u72 Z285 72),(R Z4912 u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1172,(R Z5483 u103 103),Z1172,Z1172⟩,⟨Z2189,(R Z6779 u80 80),Z2189,Z2189⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z539,Z5024,Z539,Z539⟩,⟨Z1396,(R Z5639 u120 120),Z1396,Z1396⟩,⟨(R u45 Z2338 45),(R Z7232 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3462⟩,⟨⟨Z686,(R Z5160 u78 78),Z686,Z686⟩,⟨(R u93 Z1527 93),(R Z5803 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2575,Z7558,Z2575,Z2575⟩,Z3674⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z4190 u20 20),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z1038 u88 88),(R (R Z5359 u20 20) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1974,Z6358,Z1974,Z1974⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z352 u103 103),Z4931,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5527,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,(R u64 Z3279 64)⟩,⟨⟨Z565,(R (R Z5057 u20 20) u78 78),Z565,Z565⟩,⟨(R u60 Z1423 60),(R Z5676 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7339 u88 88),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3505⟩,⟨⟨(R Z773 u80 80),(R Z5197 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z5855,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u60 Z2645 60),Z7803,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3719⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4330 u100 100),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1105,(R (R Z5392 u20 20) u103 103),Z1105,Z1105⟩,⟨(R Z2055 u8 8),(R Z6466 u88 88),(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u127 Z3037 127)⟩,⟨⟨Z455,Z4964,Z455,Z455⟩,⟨Z1327,(R Z5564 u103 103),Z1327,Z1327⟩,⟨Z2275,(R Z6974 u88 88),Z2275,Z2275⟩,Z3352⟩,⟨⟨Z582,(R (R (R Z5084 u20 20) u78 78) u120 120),Z582,Z582⟩,⟨(R Z1461 u124 124),(R Z5717 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7427 u80 80) u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5247,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6010,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R Z2731 u125 125),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z5293,Z934,Z934⟩,⟨(R u35 Z1824 35),Z6138,(R u35 Z1824 35),(R u35 Z1824 35)⟩,Z2803⟩,⟨⟨Z244,(R (R Z4558 u100 100) u103 103),Z244,Z244⟩,⟨(R Z1147 u88 88),Z5455,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2166,Z6748,Z2166,Z2166⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z518,(R Z5004 u103 103),Z518,Z518⟩,⟨Z1374,(R (R Z5613 u100 100) u120 120),Z1374,Z1374⟩,⟨(R u109 Z2324 109),(R Z7189 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3432⟩,⟨⟨(R Z616 u80 80),(R Z5139 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5766 u100 100) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),(R Z7486 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4106 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,(R (R Z5332 u20 20) u103 103),Z988,Z988⟩,⟨(R Z1946 u34 34),Z6274,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u64 Z2855 64)⟩,⟨⟨Z300,(R Z4916 u78 78),Z300,Z300⟩,⟨Z1192,Z5492,Z1192,Z1192⟩,⟨(R u35 Z2198 35),(R Z6788 u80 80),(R u35 Z2198 35),(R u35 Z2198 35)⟩,(R Z3209 u125 125)⟩,⟨⟨Z548,(R (R Z5032 u103 103) u120 120),Z548,Z548⟩,⟨Z1407,(R Z5653 u100 100),Z1407,Z1407⟩,⟨(R u109 Z2358 109),Z7272,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3467⟩,⟨⟨Z696,(R (R (R Z5168 u78 78) u103 103) u120 120),Z696,Z696⟩,⟨(R u93 Z1533 93),(R Z5818 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 (R u35 Z2587 35) 49),(R Z7662 u88 88),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4254 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),(R Z5368 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u35 Z1996 35),Z6378,(R u35 Z1996 35),(R u35 Z1996 35)⟩,Z2965⟩,⟨⟨(R u72 Z392 72),(R Z4938 u20 20),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1281 93),Z5535,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2248 60),Z6874,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u64 Z3284 64)⟩,⟨⟨Z569,(R Z5064 u78 78),Z569,Z569⟩,⟨(R u60 Z1432 60),Z5693,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7384,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3531⟩,⟨⟨Z780,Z5213,Z780,Z780⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5958,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2677 u100 100) u120 120),Z7818,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z4390 u103 103),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1111,(R Z5403 u20 20),Z1111,Z1111⟩,⟨(R u45 Z2084 45),(R Z6482 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3044 127)⟩,⟨⟨Z472,Z4972,Z472,Z472⟩,⟨Z1342,Z5572,Z1342,Z1342⟩,⟨(R (R Z2293 u100 100) u124 124),Z7012,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3359⟩,⟨⟨Z588,(R Z5093 u78 78),Z588,Z588⟩,⟨(R Z1465 u124 124),(R Z5727 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R (R Z7431 u80 80) u88 88),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5258 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1755 98),Z6030,(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2750,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4054,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z959 u20 20),(R Z5303 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u35 Z1828 35),Z6154,(R u35 Z1828 35),(R u35 Z1828 35)⟩,(R u127 Z2831 127)⟩,⟨⟨Z264,Z4702,Z264,Z264⟩,⟨Z1154,(R Z5466 u100 100),Z1154,Z1154⟩,⟨Z2175,Z6757,Z2175,Z2175⟩,(R u60 Z3076 60)⟩,⟨⟨Z524,(R Z5008 u120 120),Z524,Z524⟩,⟨Z1383,(R Z5621 u120 120),Z1383,Z1383⟩,⟨(R u45 Z2330 45),(R Z7196 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3437⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5143 u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5777 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7514,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4130 u78 78),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1023,(R Z5340 u20 20),Z1023,Z1023⟩,⟨(R u98 Z1951 98),(R Z6318 u80 80),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u64 Z2860 64)⟩,⟨⟨(R Z321 u8 8),Z4922,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1198 u88 88),Z5501,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2218,Z6803,Z2218,Z2218⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z556,(R Z5038 u120 120),Z556,Z556⟩,⟨Z1411,(R Z5659 u120 120),Z1411,Z1411⟩,⟨Z2382,Z7285,Z2382,Z2382⟩,Z3489⟩,⟨⟨Z746,(R Z5178 u78 78),Z746,Z746⟩,⟨(R u29 Z1554 29),(R (R Z5828 u103 103) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z7669 u88 88),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4286 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),(R (R Z5375 u20 20) u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2032,(R Z6402 u88 88),Z2032,Z2032⟩,Z2990⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z4944 u20 20) u103 103),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u93 Z1293 93),Z5540,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2254 60),Z6912,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3325⟩,⟨⟨Z573,(R (R Z5069 u78 78) u120 120),Z573,Z573⟩,⟨Z1442,(R Z5703 u120 120),Z1442,Z1442⟩,⟨(R u64 Z2454 64),(R Z7404 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3539⟩,⟨⟨Z787,Z5224,Z787,Z787⟩,⟨Z1606,Z5974,Z1606,Z1606⟩,⟨(R u49 Z2682 49),Z7825,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4438 u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1119,Z5418,Z1119,Z1119⟩,⟨(R u109 Z2121 109),Z6602,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z481,Z4979,Z481,Z481⟩,⟨Z1349,(R Z5582 u120 120),Z1349,Z1349⟩,⟨(R u45 Z2300 45),(R Z7038 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3370⟩,⟨⟨Z593,(R Z5100 u78 78),Z593,Z593⟩,⟨(R u29 Z1473 29),(R Z5734 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2510 113),(R Z7442 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3575⟩,⟨⟨(R Z906 u20 20),(R Z5264 u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),Z6050,(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,Z2769,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R Z5275 u100 100),Z926,Z926⟩,⟨(R u35 Z1771 35),Z6082,(R u35 Z1771 35),(R u35 Z1771 35)⟩,(R Z2782 u120 120)⟩,⟨⟨(R u1 Z195 1),Z4462,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1139,Z5438,Z1139,Z1139⟩,⟨(R Z2157 u34 34),Z6654,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z506 u78 78),Z4989,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1356,Z5603,Z1356,Z1356⟩,⟨(R u45 Z2312 45),Z7091,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3382⟩,⟨⟨Z605,(R Z5122 u78 78),Z605,Z605⟩,⟨(R u93 Z1486 93),(R Z5743 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),(R Z7472 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4066,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R (R Z5317 u20 20) u100 100),Z969,Z969⟩,⟨(R u45 Z1873 45),Z6214,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u64 Z2845 64)⟩,⟨⟨(R Z273 u8 8),(R Z4908 u78 78),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1167,Z5474,Z1167,Z1167⟩,⟨(R u98 Z2180 98),Z6772,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u64 Z3169 64)⟩,⟨⟨Z533,(R (R Z5017 u100 100) u120 120),Z533,Z533⟩,⟨Z1392,Z5633,Z1392,Z1392⟩,⟨(R u45 Z2335 45),Z7210,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3456⟩,⟨⟨Z682,(R (R Z5152 u78 78) u100 100),Z682,Z682⟩,⟨(R u29 Z1508 29),(R (R Z5792 u103 103) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7543,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4170 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R Z5350 u20 20),Z1031,Z1031⟩,⟨(R u98 Z1962 98),(R Z6342 u80 80),(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u72 Z331 72),Z4928,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5521,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2239 u99 99),Z6832,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨Z562,(R Z5047 u120 120),Z562,Z562⟩,⟨(R u60 Z1417 60),(R (R Z5668 u100 100) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2395 45),(R Z7302 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3500⟩,⟨⟨Z768,(R Z5193 u20 20),Z768,Z768⟩,⟨(R u29 Z1567 29),(R Z5843 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2614 113),(R Z7680 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3710⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4314,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1096,(R Z5385 u20 20),Z1096,Z1096⟩,⟨Z2042,Z6434,Z2042,Z2042⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z441 65),Z4960,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,Z5557,Z1316,Z1316⟩,⟨Z2264,Z6951,Z2264,Z2264⟩,Z3339⟩,⟨⟨Z579,(R (R (R Z5078 u20 20) u78 78) u100 100),Z579,Z579⟩,⟨Z1451,(R Z5712 u100 100),Z1451,Z1451⟩,⟨(R Z2483 u80 80),(R Z7419 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3546⟩,⟨⟨(R Z798 u8 8),Z5241,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1627,Z5998,Z1627,Z1627⟩,⟨(R u113 Z2714 113),Z7846,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,Z5283,Z931,Z931⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z6110 u80 80),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z232 65),Z4534,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),Z5449,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2162 u34 34),Z6681,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z511 u78 78),(R Z4998 u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1360,(R (R Z5609 u100 100) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2318 109),Z7181,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3417⟩,⟨⟨(R Z612 u80 80),(R (R Z5134 u78 78) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5759 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2523 49),(R Z7480 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4094,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R (R Z5323 u20 20) u120 120),Z983,Z983⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6246 u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2850⟩,⟨⟨(R u72 Z286 72),(R (R Z4913 u78 78) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1174,(R (R Z5484 u103 103) u120 120),Z1174,Z1174⟩,⟨(R u35 Z2191 35),(R Z6782 u80 80),(R u35 Z2191 35),(R u35 Z2191 35)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z544,(R Z5025 u120 120),Z544,Z544⟩,⟨Z1400,(R Z5643 u120 120),Z1400,Z1400⟩,⟨(R u45 Z2339 45),(R Z7233 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3463⟩,⟨⟨Z692,(R (R Z5161 u78 78) u120 120),Z692,Z692⟩,⟨(R u93 Z1528 93),Z5805,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2576 49),Z7559,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4194,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),(R (R Z5363 u20 20) u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u35 Z1978 35),Z6369,(R u35 Z1978 35),(R u35 Z1978 35)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u72 Z380 72),Z4932,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1254,(R Z5532 u100 100),Z1254,Z1254⟩,⟨(R u60 Z2245 60),Z6864,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z566,(R Z5058 u78 78),Z566,Z566⟩,⟨Z1425,(R Z5682 u103 103),Z1425,Z1425⟩,⟨(R u109 Z2412 109),Z7351,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3506⟩,⟨⟨(R Z774 u80 80),(R (R Z5198 u20 20) u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5858 u120 120),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2651 u20 20),Z7804,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3721⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4338 u103 103),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1106,(R (R (R Z5393 u20 20) u103 103) u120 120),Z1106,Z1106⟩,⟨(R u72 Z2071 72),(R Z6470 u88 88),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u127 Z3038 127)⟩,⟨⟨Z459,Z4967,Z459,Z459⟩,⟨Z1328,Z5567,Z1328,Z1328⟩,⟨Z2281,(R Z6976 u88 88),Z2281,Z2281⟩,Z3353⟩,⟨⟨Z583,(R Z5088 u78 78),Z583,Z583⟩,⟨(R Z1462 u124 124),Z5720,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z7428 u80 80) u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5248 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6014,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,Z2734,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,(R Z5294 u120 120),Z936,Z936⟩,⟨(R u35 Z1825 35),Z6142,(R u35 Z1825 35),(R u35 Z1825 35)⟩,Z2806⟩,⟨⟨Z247,Z4666,Z247,Z247⟩,⟨Z1148,Z5459,Z1148,Z1148⟩,⟨(R u98 Z2170 98),(R Z6749 u80 80),(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z519,Z5005,Z519,Z519⟩,⟨Z1380,(R Z5615 u100 100),Z1380,Z1380⟩,⟨(R u109 Z2326 109),(R (R Z7190 u80 80) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3433⟩,⟨⟨(R Z617 u80 80),(R (R Z5140 u78 78) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5770 u100 100) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2531 49),Z7493,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,(R Z5334 u20 20),Z1017,Z1017⟩,⟨(R Z1947 u34 34),(R Z6294 u80 80),(R Z1947 u34 34),(R Z1947 u34 34)⟩,(R u64 Z2857 64)⟩,⟨⟨Z315,(R (R Z4917 u78 78) u120 120),Z315,Z315⟩,⟨Z1193,Z5494,Z1193,Z1193⟩,⟨(R u35 Z2204 35),(R Z6791 u80 80),(R u35 Z2204 35),(R u35 Z2204 35)⟩,(R u127 Z3254 127)⟩,⟨⟨Z550,(R Z5034 u103 103),Z550,Z550⟩,⟨Z1408,Z5654,Z1408,Z1408⟩,⟨(R u109 Z2360 109),Z7275,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3469⟩,⟨⟨Z724,(R (R Z5170 u78 78) u103 103),Z724,Z724⟩,⟨(R u93 Z1535 93),(R (R Z5819 u103 103) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2588 49),(R Z7663 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R Z4262 u20 20),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u29 Z1056 29),(R (R Z5369 u20 20) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2001,Z6382,Z2001,Z2001⟩,Z2978⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4940 u20 20),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z5536,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2249,Z6875,Z2249,Z2249⟩,Z3317⟩,⟨⟨Z570,(R (R Z5065 u78 78) u103 103),Z570,Z570⟩,⟨(R Z1434 u20 20),(R Z5694 u120 120),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2435,Z7390,Z2435,Z2435⟩,Z3534⟩,⟨⟨Z781,Z5217,Z781,Z781⟩,⟨(R u93 Z1593 93),Z5962,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2678 u100 100) u124 124),Z7819,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4422,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1114,(R (R Z5408 u20 20) u120 120),Z1114,Z1114⟩,⟨(R u109 Z2110 109),(R Z6486 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3045⟩,⟨⟨Z475,Z4974,Z475,Z475⟩,⟨Z1345,(R Z5573 u120 120),Z1345,Z1345⟩,⟨(R (R Z2294 u100 100) u124 124),Z7017,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3363⟩,⟨⟨Z589,(R (R Z5094 u78 78) u103 103),Z589,Z589⟩,⟨(R u29 Z1468 29),(R (R Z5728 u103 103) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2506 113),(R (R Z7432 u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3570⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1756 98),Z6034,(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2754,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4057 u20 20),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z960 u20 20),Z5305,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1835,Z6178,Z1835,Z1835⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z267,(R Z4714 u120 120),Z267,Z267⟩,⟨Z1155,(R Z5467 u100 100),Z1155,Z1155⟩,⟨(R u98 Z2176 98),Z6758,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z525,Z5010,Z525,Z525⟩,⟨Z1384,Z5623,Z1384,Z1384⟩,⟨(R u45 Z2331 45),(R Z7197 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3451⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5144 u78 78) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5779 u100 100) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2552 113),Z7539,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4134 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,(R (R Z5342 u20 20) u100 100),Z1024,Z1024⟩,⟨Z1954,(R Z6322 u80 80),Z1954,Z1954⟩,Z2863⟩,⟨⟨(R Z323 u8 8),Z4923,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1203,(R Z5504 u120 120),Z1203,Z1203⟩,⟨Z2225,(R Z6822 u88 88),Z2225,Z2225⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z557,Z5040,Z557,Z557⟩,⟨Z1412,Z5661,Z1412,Z1412⟩,⟨(R u45 Z2383 45),(R (R Z7295 u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3491⟩,⟨⟨Z747,(R (R Z5179 u78 78) u120 120),Z747,Z747⟩,⟨(R u29 Z1555 29),(R Z5830 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2602 113),(R Z7673 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4290 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),(R (R Z5376 u20 20) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2033,Z6418,Z2033,Z2033⟩,Z2991⟩,⟨⟨Z406,(R Z4947 u20 20),Z406,Z406⟩,⟨(R u93 Z1299 93),(R Z5546 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 Z2256 60),(R Z6932 u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3327⟩,⟨⟨Z574,(R Z5071 u78 78),Z574,Z574⟩,⟨Z1444,(R Z5708 u100 100),Z1444,Z1444⟩,⟨(R u64 Z2455 64),(R Z7406 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3540⟩,⟨⟨Z789,Z5230,Z789,Z789⟩,⟨Z1620,Z5978,Z1620,Z1620⟩,⟨(R u49 Z2687 49),Z7833,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3758⟩⟩,⟨⟨⟨Z181,Z4442,Z181,Z181⟩,⟨Z1120,Z5426,Z1120,Z1120⟩,⟨(R Z2133 u97 97),Z6606,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u60 Z3056 60)⟩,⟨⟨Z483,Z4980,Z483,Z483⟩,⟨Z1350,Z5587,Z1350,Z1350⟩,⟨(R u45 Z2304 45),Z7050,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3372⟩,⟨⟨Z594,(R Z5110 u78 78),Z594,Z594⟩,⟨(R u29 Z1476 29),Z5736,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2511 113),(R Z7462 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3577⟩,⟨⟨(R Z907 u20 20),Z5266,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R Z6054 u88 88),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,Z2777,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,(R Z5277 u103 103),Z927,Z927⟩,⟨(R u35 Z1772 35),Z6086,(R u35 Z1772 35),(R u35 Z1772 35)⟩,(R Z2783 u120 120)⟩,⟨⟨Z218,Z4494,Z218,Z218⟩,⟨Z1140,(R Z5439 u120 120),Z1140,Z1140⟩,⟨(R Z2158 u34 34),Z6658,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u64 (R u60 Z3063 60) 64)⟩,⟨⟨(R Z507 u78 78),Z4991,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1357,(R Z5604 u120 120),Z1357,Z1357⟩,⟨(R u109 Z2313 109),Z7152,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3385⟩,⟨⟨Z606,(R (R Z5123 u78 78) u120 120),Z606,Z606⟩,⟨(R u93 Z1487 93),Z5745,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2519 113),(R Z7474 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4070,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R Z5318 u20 20),Z971,Z971⟩,⟨(R u45 Z1886 45),Z6222,(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z2846⟩,⟨⟨(R u72 Z276 72),(R Z4910 u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1169,Z5476,Z1169,Z1169⟩,⟨(R u98 Z2182 98),Z6773,(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z3183⟩,⟨⟨Z534,(R Z5019 u100 100),Z534,Z534⟩,⟨Z1394,(R Z5634 u120 120),Z1394,Z1394⟩,⟨(R u45 Z2336 45),Z7212,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3458⟩,⟨⟨Z684,(R (R (R Z5153 u78 78) u100 100) u120 120),Z684,Z684⟩,⟨(R u29 Z1509 29),Z5797,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),Z7544,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4174 u78 78) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1035,(R (R Z5353 u20 20) u100 100),Z1035,Z1035⟩,⟨(R u98 Z1963 98),(R Z6343 u80 80),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2946⟩,⟨⟨(R u72 Z332 72),(R Z4929 u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5522 u100 100),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2240 u99 99),Z6856,(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨Z563,Z5049,Z563,Z563⟩,⟨Z1419,(R Z5670 u100 100),Z1419,Z1419⟩,⟨(R u45 Z2397 45),(R Z7305 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3501⟩,⟨⟨(R Z771 u80 80),(R Z5194 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5848 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2616 113),Z7725,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3715⟩⟩,⟨⟨⟨Z141,Z4318,Z141,Z141⟩,⟨Z1098,(R (R Z5386 u20 20) u120 120),Z1098,Z1098⟩,⟨Z2044,(R Z6450 u88 88),Z2044,Z2044⟩,Z2999⟩,⟨⟨(R u65 Z446 65),Z4961,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,(R Z5561 u103 103),Z1321,Z1321⟩,⟨Z2269,Z6954,Z2269,Z2269⟩,Z3341⟩,⟨⟨Z580,(R (R Z5082 u20 20) u78 78),Z580,Z580⟩,⟨Z1453,(R (R Z5713 u100 100) u120 120),Z1453,Z1453⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7421 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3547⟩,⟨⟨(R Z799 u8 8),Z5242,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6002,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2719 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,(R Z5287 u103 103),Z932,Z932⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6118,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,Z2787⟩,⟨⟨(R u65 Z233 65),(R Z4538 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),(R Z5450 u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u98 Z2164 98),Z6682,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u60 Z3067 60)⟩,⟨⟨Z512,(R Z5002 u100 100),Z512,Z512⟩,⟨Z1368,(R Z5610 u100 100),Z1368,Z1368⟩,⟨(R u109 Z2321 109),Z7185,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3422⟩,⟨⟨(R Z613 u80 80),(R Z5136 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5763 u100 100) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2524 49),(R Z7481 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4098,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R Z5325 u20 20),Z985,Z985⟩,⟨Z1924,Z6262,Z1924,Z1924⟩,(R u64 Z2851 64)⟩,⟨⟨(R u72 Z289 72),(R Z4914 u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1187,Z5489,Z1187,Z1187⟩,⟨(R u35 Z2194 35),(R Z6786 u80 80),(R u35 Z2194 35),(R u35 Z2194 35)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z545,Z5027,Z545,Z545⟩,⟨Z1402,Z5645,Z1402,Z1402⟩,⟨(R u109 Z2356 109),(R Z7235 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3464⟩,⟨⟨Z694,(R Z5163 u78 78),Z694,Z694⟩,⟨(R u93 Z1530 93),(R Z5807 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z7625,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4202,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),(R Z5364 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u35 Z1983 35),Z6370,(R u35 Z1983 35),(R u35 Z1983 35)⟩,(R u60 Z2961 60)⟩,⟨⟨(R u72 Z383 72),(R Z4933 u120 120),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1255 29),Z5533,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2246,Z6869,Z2246,Z2246⟩,(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z567,(R Z5062 u78 78),Z567,Z567⟩,⟨(R u60 Z1426 60),(R (R Z5683 u103 103) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7377,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3527⟩,⟨⟨Z776,(R Z5203 u20 20),Z776,Z776⟩,⟨(R u93 Z1590 93),(R Z5864 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7808,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,Z3722⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4354 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1107,(R (R Z5399 u20 20) u120 120),Z1107,Z1107⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z6474 u88 88),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,(R u127 Z3042 127)⟩,⟨⟨Z460,Z4968,Z460,Z460⟩,⟨Z1329,(R Z5568 u120 120),Z1329,Z1329⟩,⟨(R Z2291 u124 124),(R Z6979 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3355⟩,⟨⟨Z584,(R Z5089 u78 78),Z584,Z584⟩,⟨(R Z1463 u124 124),(R Z5721 u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2490 49),(R (R Z7429 u80 80) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5253,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6018,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,Z2748,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z953,Z5298,Z953,Z953⟩,⟨(R u35 Z1826 35),Z6146,(R u35 Z1826 35),(R u35 Z1826 35)⟩,Z2810⟩,⟨⟨Z255,(R Z4693 u120 120),Z255,Z255⟩,⟨Z1149,(R Z5460 u120 120),Z1149,Z1149⟩,⟨(R u98 Z2171 98),(R Z6752 u88 88),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z521,Z5006,Z521,Z521⟩,⟨Z1381,Z5619,Z1381,Z1381⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7191 u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3434⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5141 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,(R Z5772 u100 100),Z1500,Z1500⟩,⟨(R u113 Z2549 113),(R Z7504 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4122 u78 78),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1018,(R Z5335 u20 20),Z1018,Z1018⟩,⟨Z1948,(R (R Z6302 u80 80) u88 88),Z1948,Z1948⟩,(R u64 Z2858 64)⟩,⟨⟨Z316,(R Z4919 u78 78),Z316,Z316⟩,⟨(R Z1195 u88 88),(R Z5495 u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u35 Z2209 35),(R Z6794 u88 88),(R u35 Z2209 35),(R u35 Z2209 35)⟩,(R u127 Z3255 127)⟩,⟨⟨Z551,Z5036,Z551,Z551⟩,⟨Z1409,(R Z5655 u103 103),Z1409,Z1409⟩,⟨(R u109 Z2361 109),Z7280,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3471⟩,⟨⟨Z729,(R Z5173 u78 78),Z729,Z729⟩,⟨(R Z1552 u78 78),(R Z5823 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R Z7667 u88 88),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R Z4266 u20 20),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u93 Z1070 93),(R Z5371 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2030,Z6386,Z2030,Z2030⟩,Z2979⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4941 u20 20),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u93 Z1287 93),Z5537,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2250 60),Z6876,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3319⟩,⟨⟨Z571,(R Z5067 u78 78),Z571,Z571⟩,⟨Z1440,(R Z5698 u120 120),Z1440,Z1440⟩,⟨Z2450,(R (R Z7399 u80 80) u88 88),Z2450,Z2450⟩,Z3536⟩,⟨⟨Z783,(R Z5218 u120 120),Z783,Z783⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5966,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7823,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4430 u100 100),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1116,(R Z5410 u20 20),Z1116,Z1116⟩,⟨(R u109 Z2115 109),Z6511,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z478,(R Z4975 u120 120),Z478,Z478⟩,⟨Z1347,(R Z5577 u120 120),Z1347,Z1347⟩,⟨(R u45 Z2298 45),Z7028,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3366⟩,⟨⟨Z590,(R Z5097 u78 78),Z590,Z590⟩,⟨(R u29 Z1469 29),(R Z5730 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2507 113),(R Z7437 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩,⟨⟨Z883,Z5262,Z883,Z883⟩,⟨(R u98 Z1758 98),(R Z6042 u80 80),(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2757,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4058 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,(R Z5308 u120 120),Z962,Z962⟩,⟨Z1836,(R Z6186 u88 88),Z1836,Z1836⟩,Z2841⟩,⟨⟨(R Z268 u8 8),(R Z4904 u78 78),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1158,(R Z5468 u100 100),Z1158,Z1158⟩,⟨(R u98 Z2177 98),Z6760,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z528,(R Z5014 u100 100),Z528,Z528⟩,⟨Z1385,(R Z5626 u103 103),Z1385,Z1385⟩,⟨(R u45 Z2332 45),(R Z7199 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5146 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5781 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2553 113),Z7540,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4138 u78 78),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1025,(R Z5345 u20 20),Z1025,Z1025⟩,⟨(R u98 Z1957 98),(R Z6326 u80 80),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2893⟩,⟨⟨(R Z325 u8 8),Z4924,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1205,(R Z5511 u100 100),Z1205,Z1205⟩,⟨(R Z2236 u99 99),(R Z6823 u88 88),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z559,Z5042,Z559,Z559⟩,⟨Z1413,(R Z5663 u100 100),Z1413,Z1413⟩,⟨(R u45 Z2384 45),(R Z7296 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3493⟩,⟨⟨Z748,(R (R Z5183 u78 78) u120 120),Z748,Z748⟩,⟨(R u29 Z1556 29),(R (R Z5833 u103 103) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2603 113),(R Z7674 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4294 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R (R Z5377 u20 20) u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2035,Z6422,Z2035,Z2035⟩,(R Z2994 u124 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z4948 u20 20) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,(R (R Z5547 u100 100) u120 120),Z1304,Z1304⟩,⟨(R u60 Z2258 60),(R (R Z6934 u80 80) u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3333⟩,⟨⟨Z576,(R (R Z5073 u20 20) u78 78),Z576,Z576⟩,⟨Z1445,(R (R Z5709 u100 100) u103 103),Z1445,Z1445⟩,⟨Z2457,(R Z7408 u80 80),Z2457,Z2457⟩,Z3542⟩,⟨⟨Z790,(R Z5231 u120 120),Z790,Z790⟩,⟨Z1623,(R Z5981 u88 88),Z1623,Z1623⟩,⟨(R u49 Z2688 49),Z7834,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4446,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1127,(R Z5427 u120 120),Z1127,Z1127⟩,⟨Z2136,Z6610,Z2136,Z2136⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨Z489,(R Z4981 u100 100),Z489,Z489⟩,⟨Z1353,(R Z5588 u100 100),Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R (R Z7070 u80 80) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3373⟩,⟨⟨Z599,(R (R Z5111 u78 78) u120 120),Z599,Z599⟩,⟨(R u29 Z1483 29),Z5738,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2512 113),(R Z7466 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3578⟩,⟨⟨Z920,(R (R Z5269 u100 100) u103 103),Z920,Z920⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6070,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,Z2778,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24181 ok24181)
