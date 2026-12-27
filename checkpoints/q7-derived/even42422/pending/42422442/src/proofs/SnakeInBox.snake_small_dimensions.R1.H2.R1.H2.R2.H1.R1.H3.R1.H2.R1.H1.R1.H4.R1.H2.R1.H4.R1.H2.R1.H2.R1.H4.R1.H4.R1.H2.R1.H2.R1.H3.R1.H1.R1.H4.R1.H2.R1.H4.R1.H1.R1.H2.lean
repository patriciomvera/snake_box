import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s27302 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172035) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 8265042159511796252716) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101305045) (lf 140754333843470) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 129752305074224) (lf 3490077) (lf 3490077))) (node (node (lf 11611119757) (lf 98966515908636) (lf 11611119757) (lf 11611119757)) (node (lf 1548467) (lf 7527136372163099492404) (lf 1548467) (lf 1548467)) (node (lf 15906676901) (lf 10402431024) (lf 15906676901) (lf 15906676901)) (node (lf 3309929) (lf 1062939679261229092) (lf 3309929) (lf 3309929))) (node (node (lf 1286299) (lf 7822230222052832739358) (lf 1286299) (lf 1286299)) (node (lf 614467) (lf 116561118134336) (lf 614467) (lf 614467)) (node (lf 1144045712696983726) (lf 10067542152) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 900827138461597726) (lf 1108015258624950320) (lf 900827138461597726) (lf 900827138461597726))) (node (node (lf 100616656707719) (lf 8264961092519480180776) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436448841) (lf 16845439024) (lf 5436448841) (lf 5436448841)) (node (lf 140204310323383) (lf 6125057699778824273932) (lf 140204310323383) (lf 140204310323383)) (lf 13087703092))) (node (node (node (lf 1597587) (lf 1135024766928781398) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 9371909854331165917228) (lf 3691421747) (lf 3691421747)) (node (lf 8523603999) (lf 17181925524) (lf 8523603999) (lf 8523603999)) (node (lf 3260711) (lf 747687708163620900) (lf 3260711) (lf 3260711))) (node (node (lf 11745222791) (lf 109961632350236) (lf 11745222791) (lf 11745222791)) (node (lf 4362575925) (lf 116560312827956) (lf 4362575925) (lf 4362575925)) (node (lf 15638257831) (lf 108862053597252) (lf 15638257831) (lf 15638257831)) (node (lf 3416479) (lf 1153049058962374692) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613777399822) (lf 8265042151815214858270) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 118210990497927) (lf 123158724870216) (lf 118210990497927) (lf 118210990497927)) (node (lf 1657385143260479536) (lf 891802895300214820) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 819747502097350696) (lf 1071984262045827140) (lf 819747502097350696) (lf 819747502097350696))) (node (node (lf 7046766631) (lf 112161460944936) (lf 7046766631) (lf 7046766631)) (node (lf 1744981) (lf 138005219180662) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 8707800028486463782924) (lf 2056435) (lf 2056435)) (lf 1008906383028650038))) (node (node (node (lf 9597689991) (lf 7895918118056491204636) (lf 9597689991) (lf 9597689991)) (node (lf 846776247694688404) (lf 7896071250339426730030) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 942181) (lf 90170355744804) (lf 942181) (lf 942181)) (node (lf 3547567) (lf 135249997512752) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 9372080982320913285148) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 9298023804341949300790) (lf 16980091061) (lf 16980091061)) (node (lf 1925227) (lf 1062958374113345606) (lf 1925227) (lf 1925227)) (node (lf 810737553593761820) (lf 7674737338654227218470) (lf 810737553593761820) (lf 810737553593761820))) (node (node (lf 1368227) (lf 9298167906335885885470) (lf 1368227) (lf 1368227)) (node (lf 7047028805) (lf 139651667968076) (lf 7047028805) (lf 7047028805)) (node (lf 16443662549) (lf 108860778528816) (lf 16443662549) (lf 16443662549)) (node (lf 864785697394393132) (lf 8707908152260916215888) (lf 864785697394393132) (lf 864785697394393132))) (node (node (lf 11745468587) (lf 9372080988917983051816) (lf 11745468587) (lf 11745468587)) (node (lf 999917328870719638) (lf 891797947766325260) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 115457101795695841518534718) (lf 9002749776382260445198) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 1144019869408149568))) (node (node (node (lf 1138699) (lf 9371702679952213475356) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 138550143057966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 91269867372582) (lf 1990819) (lf 1990819)) (node (lf 3211609) (lf 7305658340891777351716) (lf 3211609) (lf 3211609))) (node (node (lf 7822230220957683957892) (lf 9297933719155262193694) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953575599) (lf 8265105215404137693238) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590605) (lf 1130537662458789992) (lf 139104127590605) (lf 139104127590605)) (node (lf 1134996726765027356) (lf 127550328700976) (lf 1134996726765027356) (lf 1134996726765027356))) (node (node (lf 125906229436549) (lf 7895990182247599030312) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 9371954912317672259668) (lf 1679437) (lf 1679437)) (node (lf 69826975031351) (lf 140750777024582) (lf 69826975031351) (lf 69826975031351)) (lf 878307492130979886)) (node (node (lf 130304812884133) (lf 7896026213243641315372) (lf 130304812884133) (lf 130304812884133)) (node (lf 12765696389844098957338) (lf 1130493675953225742) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1157564759124213952) (lf 114359276830800) (lf 1157564759124213952) (lf 1157564759124213952)) (lf 954875276826345539)))) (node (node (node (node (lf 1138821) (lf 16913031292) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260750) (lf 8265060173910305767468) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832804045) (lf 137999850569766) (lf 14832804045) (lf 14832804045)) (node (lf 3473695) (lf 17181081648) (lf 3473695) (lf 3473695))) (node (node (lf 112710479093893) (lf 9371756723147742019612) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564851) (lf 9298023803242437673012) (lf 1564851) (lf 1564851)) (node (lf 7449944167) (lf 114359611818032) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 8560181053094384680996) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 9371756724247253647390) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 139650862661696) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983726) (lf 108861584375878) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 954849988058832926) (lf 936857579513495620) (lf 954849988058832926) (lf 954849988058832926))) (node (node (lf 127005875364007) (lf 105564391079976) (lf 127005875364007) (lf 127005875364007)) (node (lf 123709085556937) (lf 138001997955142) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896681) (lf 7674584201973245181964) (lf 16577896681) (lf 16577896681)) (lf 1008913530995081268))) (node (node (node (lf 4630618117) (lf 1135030264486920288) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 6715425586424339398702) (lf 12282388627) (lf 12282388627)) (node (lf 17114587351) (lf 16845553712) (lf 17114587351) (lf 17114587351)) (node (lf 3391789) (lf 936838892513525796) (lf 3391789) (lf 3391789))) (node (node (lf 783713206178758790) (lf 7896125283639350624284) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094074925) (lf 139650057355316) (lf 4094074925) (lf 4094074925)) (node (lf 16577781959) (lf 127553751547972) (lf 16577781959) (lf 16577781959)) (node (lf 3359103) (lf 91264028901414) (lf 3359103) (lf 3359103))) (node (node (lf 1302685) (lf 9371864810638310735902) (lf 1302685) (lf 1302685)) (node (lf 1035937878814244998) (lf 8265096218100487585864) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577896691) (lf 140748495323172) (lf 16577896691) (lf 16577896691)) (node (lf 13087604776) (lf 140753461166148) (lf 13087604776) (lf 13087604776))) (node (node (lf 7046832169) (lf 116559507521576) (lf 7046832169) (lf 7046832169)) (node (lf 134155184283858) (lf 1130481581190922252) (lf 134155184283858) (lf 134155184283858)) (node (lf 14020088513050675347516) (lf 738671712278970382) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 1144014371850010678))) (node (node (node (lf 10134610055) (lf 6346436651858344083484) (lf 10134610055) (lf 10134610055)) (node (lf 9002857884217955877012) (lf 109962840309806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1925349) (lf 891802896575283236) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 17181098052) (lf 3260741) (lf 3260741))) (node (node (lf 7748434236364146507923) (lf 7379454321087469649950) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9298023808193998979228) (lf 112162400469046) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906726059) (lf 1130538759688732742) (lf 15906726059) (lf 15906726059)) (node (lf 864780749122306076) (lf 9076689888258703278118) (lf 864780749122306076) (lf 864780749122306076))) (node (node (lf 29140078370853) (lf 6641602578033813061672) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 123159530176596) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980549861) (lf 135249057988656) (lf 16980549861) (lf 16980549861)) (node (lf 918841537910636588) (lf 9076861048134287851600) (lf 918841537910636588) (lf 918841537910636588))) (node (node (lf 15772016811) (lf 7895990184446622285868) (lf 15772016811) (lf 15772016811)) (node (lf 9076798001593970114710) (lf 1044920335097200652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106302) (lf 140747018207246) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 918844288233209928))) (node (node (node (lf 7453250302387237781643) (lf 7084324429206577840156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362526761) (lf 9371900848231422787630) (lf 4362526761) (lf 4362526761)) (node (lf 7047258181) (lf 891803996086911014) (lf 7047258181) (lf 7047258181)) (node (lf 3539291) (lf 1153012775078117412) (lf 3539291) (lf 3539291))) (node (node (lf 118209782145171) (lf 7379481342685233922078) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292319) (lf 9371954895824997842998) (lf 12819292319) (lf 12819292319)) (node (lf 1135037413930598604) (lf 1130534364192292972) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 1144021518205829148) (lf 936857579513495600) (lf 1144021518205829148) (lf 1144021518205829148))) (node (node (lf 8412526037914533249156) (lf 7084360464600666636328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551661581) (lf 9372081019704308629600) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114783987) (lf 1062977064535949416) (lf 17114783987) (lf 17114783987)) (lf 11678277678)) (node (node (lf 1062944631225090188) (lf 7379562415175108132908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2056413) (lf 85221681168398) (lf 2056413) (lf 2056413)) (node (lf 3482023) (lf 90169886146596) (lf 3482023) (lf 3482023)) (lf 1008918479804039244)))) (node (node (node (node (lf 1138823) (lf 963886881576763476) (lf 1138823) (lf 1138823)) (node (lf 3288719405) (lf 138550008840236) (lf 3288719405) (lf 3288719405)) (node (lf 14832738461) (lf 138001998053446) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 17181081668) (lf 3195173) (lf 3195173))) (node (node (lf 9961448981879698046982) (lf 8264961085922410414108) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466539) (lf 7822320306140008218676) (lf 1466539) (lf 1466539)) (node (lf 7449927751) (lf 129752774836272) (lf 7449927751) (lf 7449927751)) (node (lf 3252619) (lf 8560226089090658467876) (lf 3252619) (lf 3252619))) (node (node (lf 12684861589) (lf 105563719991326) (lf 12684861589) (lf 12684861589)) (node (lf 97926681079912863791333380) (lf 8265105220901695832128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944145) (lf 10067443760) (lf 7449944145) (lf 7449944145)) (node (lf 1144003926154002462) (lf 1107994367903711300) (lf 1144003926154002462) (lf 1144003926154002462))) (node (node (lf 8486322021408760414342) (lf 9371810772940340330536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 123159329734856) (lf 138004279656552) (lf 123159329734856) (lf 123159329734856)) (node (lf 17181884660) (lf 9076536751577721241612) (lf 17181884660) (lf 17181884660)) (lf 1144013272338382900))) (node (node (node (lf 11074084997) (lf 6420178592157042720796) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 193520556818512) (lf 138004279771240) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359035) (lf 91269531828262) (lf 3359035) (lf 3359035))) (node (node (lf 14026924169) (lf 123155772080156) (lf 14026924169) (lf 14026924169)) (node (lf 8389107757) (lf 9371909858729212428340) (lf 8389107757) (lf 8389107757)) (node (lf 7047028777) (lf 138004682096708) (lf 7047028777) (lf 7047028777)) (node (lf 3506559) (lf 1062940778772693030) (lf 3506559) (lf 3506559))) (node (node (lf 1581213) (lf 138549069316126) (lf 1581213) (lf 1581213)) (node (lf 44535120453701) (lf 9371909869724328706120) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007157) (lf 936839991085629478) (lf 2007157) (lf 2007157)) (node (lf 1008913530189774888) (lf 9002947965552190685254) (lf 1008913530189774888) (lf 1008913530189774888))) (node (node (lf 128104447385737) (lf 139649252048936) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098999269653364884) (lf 738675560435449868) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304224653501) (lf 1071939184216621070) (lf 141304224653501) (lf 141304224653501)) (lf 13087801408))) (node (node (node (lf 13355901063) (lf 7084306414808068325404) (lf 13355901063) (lf 13355901063)) (node (lf 100617327796375) (lf 9298059828740921819182) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 1044925283906158628) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 140751448227920) (lf 3211591) (lf 3211591))) (node (node (lf 99516339626117) (lf 9371702681051725103134) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592287) (lf 116560447045686) (lf 4362592287) (lf 4362592287)) (node (lf 1941613) (lf 1130531063778312272) (lf 1941613) (lf 1941613)) (node (lf 900827138327379996) (lf 8781587019075087368230) (lf 900827138327379996) (lf 900827138327379996))) (node (node (lf 88255274414894044026257412) (lf 7822194198753371848744) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044949476249747592) (lf 138552827412566) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443547829) (lf 127552476479556) (lf 16443547829) (lf 16443547829)) (node (lf 1008913530458210348) (lf 9076861061328427384936) (lf 1008913530458210348) (lf 1008913530458210348))) (node (node (lf 59926672416805) (lf 98967589650476) (lf 59926672416805) (lf 59926672416805)) (node (lf 794711) (lf 1071941932861472780) (lf 794711) (lf 794711)) (node (lf 17249067261) (lf 7674737325460087685134) (lf 17249067261) (lf 17249067261)) (lf 954873085252239432))) (node (node (node (lf 10537246859) (lf 8264916049926136627228) (lf 10537246859) (lf 10537246859)) (node (lf 532533) (lf 7084369478396991160372) (lf 532533) (lf 532533)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605)) (node (lf 3473761) (lf 1044925280483147812) (lf 3473761) (lf 3473761))) (node (node (lf 118209782145159) (lf 7895990176750040891422) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325151) (lf 7822320312737077985344) (lf 17114325151) (lf 17114325151)) (node (lf 9298226494919463764140) (lf 140754334613612) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 810737553727979550) (lf 140750776483888) (lf 810737553727979550) (lf 810737553727979550))) (node (node (lf 88858040197222780681601030) (lf 7822230227550390878248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472298815690) (lf 10403086472) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 17114783959) (lf 140753864032372) (lf 17114783959) (lf 17114783959)) (lf 819754099167117364)) (node (node (lf 1433647) (lf 7896071249239915102252) (lf 1433647) (lf 1433647)) (node (lf 2056415) (lf 936833944174329870) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 1062939681945911332) (lf 3195149) (lf 3195149)) (lf 1144026463994478659)))) (node (node (node (node (lf 1204363) (lf 1144030862041055299) (lf 1204363) (lf 1204363)) (node (lf 35737416605737) (lf 9298113870836938735660) (lf 35737416605737) (lf 35737416605737)) (node (lf 8523620447) (lf 130852286791790) (lf 8523620447) (lf 8523620447)) (node (lf 3326245) (lf 140751448211536) (lf 3326245) (lf 3326245))) (node (node (lf 1215997190170861574) (lf 7822284264148849655836) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2056363) (lf 9371846808334429126708) (lf 2056363) (lf 2056363)) (node (lf 6912794663) (lf 138005084799024) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 9076734923155465437220) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 9371810767442782191646) (lf 1302559) (lf 1302559)) (node (lf 12027664485213765386246) (lf 9371954901322555981888) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726385) (lf 17181098120) (lf 7315726385) (lf 7315726385)) (node (lf 878296496611885096) (lf 1098992666072973380) (lf 878296496611885096) (lf 878296496611885096))) (node (node (lf 2751782949) (lf 7896107275837910876200) (lf 2751782949) (lf 2751782949)) (node (lf 16309215443) (lf 138004682309742) (lf 16309215443) (lf 16309215443)) (node (lf 1024123) (lf 936825693676109836) (lf 1024123) (lf 1024123)) (lf 900819991971561526))) (node (node (node (lf 1105927) (lf 7379409283991684235292) (lf 1105927) (lf 1105927)) (node (lf 99517816152213) (lf 7896026214343152943150) (lf 99517816152213) (lf 99517816152213)) (node (lf 17248821469) (lf 138005219295350) (lf 17248821469) (lf 17248821469)) (node (lf 3375425) (lf 1107976777865543718) (lf 3375425) (lf 3375425))) (node (node (lf 1712269) (lf 8265105201110486532124) (lf 1712269) (lf 1712269)) (node (lf 12953559197) (lf 7379562420672666271798) (lf 12953559197) (lf 12953559197)) (node (lf 15638241481) (lf 936857584546742342) (lf 15638241481) (lf 15638241481)) (node (lf 774708756574732316) (lf 891803990382641190) (lf 774708756574732316) (lf 774708756574732316))) (node (node (lf 123158188507292) (lf 9371900839435329765406) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729796874311) (lf 116561923440716) (lf 57729796874311) (lf 57729796874311)) (node (lf 13724904574675183108148) (lf 1098969577671262246) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 878297596391964716) (lf 9076861042636729712710) (lf 878297596391964716) (lf 878297596391964716))) (node (node (lf 1044928033423917192) (lf 8265105207707556298792) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118211661586583) (lf 85221546786828) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 738668408778031118) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 1008911880586788928))) (node (node (node (lf 11342520453) (lf 7822176177757792567324) (lf 11342520453) (lf 11342520453)) (node (lf 1107989974220161190) (lf 8265060175009817395246) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1990891) (lf 1130534359360454692) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 140753327276140) (lf 3342663) (lf 3342663))) (node (node (lf 810733704834072708) (lf 94568603549726) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228243487) (lf 139650191573046) (lf 4228243487) (lf 4228243487)) (node (lf 68726792233005) (lf 1130537660848177232) (lf 68726792233005) (lf 68726792233005)) (node (lf 13087506460) (lf 1153052357631524902) (lf 13087506460) (lf 13087506460))) (node (node (lf 99517145063557) (lf 9371720700947792756776) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 139654889193596) (lf 15772262603) (lf 15772262603)) (node (lf 139104664330421) (lf 936857583271673926) (lf 139104664330421) (lf 139104664330421)) (node (lf 1144008871808360492) (lf 1153052362329145452) (lf 1144008871808360492) (lf 1144008871808360492))) (node (node (lf 90673421184014633310388236) (lf 9297969755648862617644) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 696393) (lf 137998642561038) (lf 696393) (lf 696393)) (node (lf 17249067201) (lf 1153052356020912142) (lf 17249067201) (lf 17249067201)) (lf 1144024269602144328))) (node (node (node (lf 112711552835723) (lf 7822203199355556839452) (lf 112711552835723) (lf 112711552835723)) (node (lf 499755) (lf 7896026217641687826484) (lf 499755) (lf 499755)) (node (lf 15906709733) (lf 1071947981182058534) (lf 15906709733) (lf 15906709733)) (node (lf 3162467) (lf 140748494602276) (lf 3162467) (lf 3162467))) (node (node (lf 963870385950048390) (lf 6715425577628246376478) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17248559293) (lf 112163071557696) (lf 17248559293) (lf 17248559293)) (node (lf 8523735087) (lf 140754334695542) (lf 8523735087) (lf 8523735087)) (node (lf 864780749256523806) (lf 140751447654448) (lf 864780749256523806) (lf 864780749256523806))) (node (node (lf 88859811120685952352403462) (lf 7084369471799921393704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097464460) (lf 137999716253732) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577650871) (lf 81373256253452) (lf 16577650871) (lf 16577650871)) (lf 900827139937992756)) (node (node (lf 61026049777679) (lf 7527172396562072010796) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728667) (lf 1130533258372415502) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 936839991890935846) (lf 3244303) (lf 3244303)) (lf 14362632278))))) (node (node (node (node (node (lf 90119) (lf 15033983072) (lf 90119) (lf 90119)) (node (lf 855780147877691534) (lf 9298059827641410191404) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101305037) (lf 10403102868) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 130851816718384) (lf 3522845) (lf 3522845))) (node (node (lf 13758603405) (lf 7896017197248293535772) (lf 13758603405) (lf 13758603405)) (node (lf 1548459) (lf 105565196386356) (lf 1548459) (lf 1548459)) (node (lf 16443547813) (lf 16844881968) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 1107975676206022692) (lf 3285391) (lf 3285391))) (node (node (lf 1302683) (lf 7896017198347805163550) (lf 1302683) (lf 1302683)) (node (lf 680003) (lf 117660629778496) (lf 680003) (lf 680003)) (node (lf 131407344877742) (lf 91269398331430) (lf 131407344877742) (lf 131407344877742)) (node (lf 918821190502998046) (lf 140753326932016) (lf 918821190502998046) (lf 918821190502998046))) (node (node (lf 127005875314855) (lf 9297978760649094119464) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223437) (lf 10402988100) (lf 6510223437) (lf 6510223437)) (node (lf 140204310192311) (lf 738667307924226060) (lf 140204310192311) (lf 140204310192311)) (lf 954862087988478004))) (node (node (node (lf 7158066364012550996100) (lf 1144031961552699459) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 9298167914032467279916) (lf 12282405043) (lf 12282405043)) (node (lf 15101321431) (lf 91269868208166) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 90170020200484) (lf 3309863) (lf 3309863))) (node (node (lf 11745353871) (lf 8265042150715703230492) (lf 11745353871) (lf 11745353871)) (node (lf 4362575917) (lf 117659824472116) (lf 4362575917) (lf 4362575917)) (node (lf 16577847527) (lf 138001997414468) (lf 16577847527) (lf 16577847527)) (node (lf 3473789) (lf 9076861023945032040484) (lf 3473789) (lf 3473789))) (node (node (lf 10671546511) (lf 9298059819944828796958) (lf 10671546511) (lf 10671546511)) (node (lf 127008023044231) (lf 138551887888456) (lf 127008023044231) (lf 127008023044231)) (node (lf 1657385143260282928) (lf 936838891574001700) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 900827139132686376) (lf 1071986461069115460) (lf 900827139132686376) (lf 900827139132686376))) (node (node (lf 3288670245) (lf 7896125290236420390952) (lf 3288670245) (lf 3288670245)) (node (lf 7852433477) (lf 17181139080) (lf 7852433477) (lf 7852433477)) (node (lf 2056427) (lf 1153035863212032012) (lf 2056427) (lf 2056427)) (lf 1008913531129298998))) (node (node (node (lf 10134560903) (lf 8264852999531353325596) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675319574692) (lf 8265006131814288850990) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 942183) (lf 137999715532836) (lf 942183) (lf 942183)) (node (lf 3178821) (lf 17181098032) (lf 3178821) (lf 3178821))) (node (node (lf 14161191059) (lf 6346436652957855711262) (lf 14161191059) (lf 14161191059)) (node (lf 12684992669) (lf 109963377180726) (lf 12684992669) (lf 12684992669)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939)) (node (lf 878300893853155356) (lf 8707755006783841157158) (lf 878300893853155356) (lf 878300893853155356))) (node (node (lf 1400995) (lf 9371954882630858309662) (lf 1400995) (lf 1400995)) (node (lf 7047094345) (lf 9298167931624653324364) (lf 7047094345) (lf 7047094345)) (node (lf 16443662517) (lf 127552476479536) (lf 16443662517) (lf 16443662517)) (node (lf 900814494413422636) (lf 1153049061915164752) (lf 900814494413422636) (lf 900814494413422636))) (node (node (lf 11611234443) (lf 6641611587432091074604) (lf 11611234443) (lf 11611234443)) (node (lf 1108007568553951382) (lf 1130512367516958732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358953199) (lf 9076536752677232869390) (lf 141304358953199) (lf 141304358953199)) (lf 1144019866924638272))) (node (node (node (lf 1006739467) (lf 6420241642551826022428) (lf 1006739467) (lf 1006739467)) (node (lf 4362526773) (lf 139649654702126) (lf 4362526773) (lf 4362526773)) (node (lf 8929278100447367282850) (lf 137999849750566) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359067) (lf 7674593222366639472676) (lf 3359067) (lf 3359067))) (node (node (lf 954862087519248516) (lf 9371720695450234617886) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953575583) (lf 9298122883533751631926) (lf 12953575583) (lf 12953575583)) (node (lf 139104127590573) (lf 1130538761970434152) (lf 139104127590573) (lf 139104127590573)) (node (lf 1135014318951071772) (lf 129749620391984) (lf 1135014318951071772) (lf 1135014318951071772))) (node (node (lf 6641602578041397330052) (lf 8264925063722461151272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162629) (lf 9298167937122211463254) (lf 59928820162629) (lf 59928820162629)) (node (lf 13798732086116386258998) (lf 1044949471886901328) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 900827139535339566)) (node (node (lf 130303739076749) (lf 8264961094718503436332) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827037) (lf 747682759824424974) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 129752439619692) (lf 3187075) (lf 3187075)) (lf 954875284275494988)))) (node (node (node (node (lf 1204357) (lf 17046683715) (lf 1204357) (lf 1204357)) (node (lf 1071961176664227982) (lf 116559775957036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353237) (lf 10403086384) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 108861583835204) (lf 3490079) (lf 3490079))) (node (node (lf 112711552835717) (lf 7084369465202851627036) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564843) (lf 9371810779537410097204) (lf 1564843) (lf 1564843)) (node (lf 7986815079) (lf 138002668585008) (lf 7986815079) (lf 7986815079)) (node (lf 3277173) (lf 8707755005684329529380) (lf 3277173) (lf 3277173))) (node (node (lf 1279055281468424204) (lf 100066161770526) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 46734412161093) (lf 7896161332227578953792) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449976937) (lf 114359142514768) (lf 7449976937) (lf 7449976937)) (node (lf 963857187447791646) (lf 1044943972181000260) (lf 963857187447791646) (lf 963857187447791646))) (node (node (lf 6715398561535624495238) (lf 7896071247040891846696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027432137) (lf 114359612276816) (lf 14027432137) (lf 14027432137)) (node (lf 17249001705) (lf 8560027917512914272268) (lf 17249001705) (lf 17249001705)) (lf 1135006073083625524))) (node (node (node (lf 4630814725) (lf 1144052852273938499) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 7527082325669036064814) (lf 16308953267) (lf 16308953267)) (node (lf 14967038111) (lf 16845553732) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 1044925283570614308) (lf 3457325) (lf 3457325))) (node (node (lf 9597722761) (lf 9371864809538799108124) (lf 9597722761) (lf 9597722761)) (node (lf 4094074909) (lf 8265096207105371308084) (lf 4094074909) (lf 4094074909)) (node (lf 16577781927) (lf 138004279394372) (lf 16577781927) (lf 16577781927)) (node (lf 3383707) (lf 891803990382477350) (lf 3383707) (lf 3383707))) (node (node (lf 15100797085) (lf 116558836432926) (lf 15100797085) (lf 15100797085)) (node (lf 8486466154191170060422) (lf 9371900862525073948744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443662547) (lf 91268592304166) (lf 16443662547) (lf 16443662547)) (node (lf 954870334661230632) (lf 8560226107782356140102) (lf 954870334661230632) (lf 954870334661230632))) (node (node (lf 92919941079177) (lf 117659019165736) (lf 92919941079177) (lf 92919941079177)) (node (lf 120960574963860) (lf 85222084411404) (lf 120960574963860) (lf 120960574963860)) (node (lf 1711436586065756220) (lf 738672811790598158) (lf 1711436586065756220) (lf 1711436586065756220)) (lf 918839888039215168))) (node (node (node (lf 11208351879) (lf 6420223628153316507676) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675319459988) (lf 7822320302841473335342) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1990885) (lf 1130512369127571492) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 936857584211198022) (lf 3293509) (lf 3293509))) (node (node (lf 99516339626131) (lf 7527028273677414498334) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 7822338321638029361206) (lf 1564735) (lf 1564735)) (node (lf 16040943819) (lf 140750777180230) (lf 16040943819) (lf 16040943819)) (node (lf 864776894858919964) (lf 1153030367398641702) (lf 864776894858919964) (lf 864776894858919964))) (node (node (lf 24741763391493) (lf 7379472340983537303592) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035209) (lf 138552693194836) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980549845) (lf 17180983344) (lf 16980549845) (lf 16980549845)) (node (lf 11544059948) (lf 1153051260938453072) (lf 11544059948) (lf 11544059948))) (node (node (lf 1417261) (lf 8264925065921484406828) (lf 1417261) (lf 1417261)) (node (lf 5839167561) (lf 1130531059214909452) (lf 5839167561) (lf 5839167561)) (node (lf 9445881521099733975230) (lf 891790796243107854) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 13423108168))) (node (node (node (lf 1155085) (lf 94568469331996) (lf 1155085) (lf 1155085)) (node (lf 532535) (lf 9298122879135705120814) (lf 532535) (lf 532535)) (node (lf 7047258149) (lf 1130512369261789222) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 90164517273636) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488007) (lf 7527055295275178770462) (lf 100615985488007) (lf 100615985488007)) (node (lf 17114325175) (lf 9372080996614564446262) (lf 17114325175) (lf 17114325175)) (node (lf 1135037413930598572) (lf 1130537662727225452) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 756694358199435294) (lf 1044943972181000240) (lf 756694358199435294) (lf 756694358199435294))) (node (node (lf 8412526040113556504708) (lf 7379508369780556333096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124497688531386436) (lf 85221547507724) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577880279) (lf 140753058725992) (lf 16577880279) (lf 16577880279)) (lf 13087653934)) (node (node (lf 1062952877763674252) (lf 7527136367765052981292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1810587) (lf 137998239301646) (lf 1810587) (lf 1810587)) (node (lf 3514795) (lf 891802896105521188) (lf 3514795) (lf 3514795)) (lf 1135019267223158860)))) (node (node (node (node (lf 1204359) (lf 1008922875703066708) (lf 1204359) (lf 1204359)) (node (lf 35737416622121) (lf 139649520484396) (lf 35737416622121) (lf 35737416622121)) (node (lf 16980353181) (lf 127553751908456) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 936857584076980294) (lf 3227941) (lf 3227941))) (node (node (lf 1215988393071165446) (lf 9371765730346996776988) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1466523) (lf 7896107282434980642868) (lf 1466523) (lf 1466523)) (node (lf 7449927719) (lf 138004547862576) (lf 7449927719) (lf 7449927719)) (node (lf 3277175) (lf 8707800041680603316260) (lf 3277175) (lf 3277175))) (node (node (lf 14832345237) (lf 7822284265248361283614) (lf 14832345237) (lf 14832345237)) (node (lf 97926681115941660810297348) (lf 9298122889031309770816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944113) (lf 10067443780) (lf 7449944113) (lf 7449944113)) (node (lf 1144001175226966046) (lf 140750776483908) (lf 1144001175226966046) (lf 1144001175226966046))) (node (node (lf 8486322024707295297670) (lf 7527172394363048755240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430150867) (lf 129752775065708) (lf 14430150867) (lf 14430150867)) (node (lf 16510779624) (lf 1153011673955860492) (lf 16510779624) (lf 16510779624)) (lf 1144013269854871604))) (node (node (node (lf 10000375941) (lf 6641539521041959993372) (lf 10000375941) (lf 10000375941)) (node (lf 3557187621) (lf 7379517380278345973806) (lf 3557187621) (lf 3557187621)) (node (lf 15101321425) (lf 138004548206700) (lf 15101321425) (lf 15101321425)) (node (lf 3391803) (lf 91269531992102) (lf 3391803) (lf 3391803))) (node (node (lf 1712271) (lf 138548935098396) (lf 1712271) (lf 1712271)) (node (lf 8389107741) (lf 9298167918430513791028) (lf 8389107741) (lf 8389107741)) (node (lf 13282128667113555558440) (lf 138005219033156) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 734173611149213724) (lf 1098969576328527910) (lf 734173611149213724) (lf 734173611149213724))) (node (node (lf 1843357) (lf 139648580960286) (lf 1843357) (lf 1843357)) (node (lf 4899528773) (lf 9298167929425630068808) (lf 4899528773) (lf 4899528773)) (node (lf 68727329415253) (lf 1044926382142717990) (lf 68727329415253) (lf 68727329415253)) (node (lf 1134999476013858856) (lf 9076734941847163109446) (lf 1134999476013858856) (lf 1134999476013858856))) (node (node (lf 92919873962120) (lf 7896161319033439420456) (lf 92919873962120) (lf 92919873962120)) (node (lf 134155184283796) (lf 1130493675819008012) (lf 134155184283796) (lf 134155184283796)) (node (lf 9445872513900345131228) (lf 140747555848206) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 954868685058244672))) (node (node (node (lf 13356032135) (lf 7379454319987958022172) (lf 13356032135) (lf 13356032135)) (node (lf 105015642742935) (lf 9371846805035894243374) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990887) (lf 1130531060825522212) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 1071984264730230888) (lf 3227975) (lf 3227975))) (node (node (lf 117108525670533) (lf 6420241643651337650206) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523358271) (lf 117659958689846) (lf 8523358271) (lf 8523358271)) (node (lf 8389501005) (lf 1062963871671484496) (lf 8389501005) (lf 8389501005)) (node (lf 918823944650850332) (lf 1153049059096592422) (lf 918823944650850332) (lf 918823944650850332))) (node (node (lf 99517413531813) (lf 7895981175048344272936) (lf 99517413531813) (lf 99517413531813)) (node (lf 127556839325832) (lf 139652339056726) (lf 127556839325832) (lf 127556839325832)) (node (lf 16443416757) (lf 129751499767876) (lf 16443416757) (lf 16443416757)) (node (lf 1135001675037114412) (lf 1153051262549065832) (lf 1135001675037114412) (lf 1135001675037114412))) (node (node (lf 59926672416781) (lf 7822230229749414133804) (lf 59926672416781) (lf 59926672416781)) (node (lf 712777) (lf 1130534357749841932) (lf 712777) (lf 712777)) (node (lf 141304359002337) (lf 1153030365788028942) (lf 141304359002337) (lf 141304359002337)) (lf 1135017068199903304))) (node (node (node (lf 11610988683) (lf 9297933718055750565916) (lf 11610988683) (lf 11610988683)) (node (lf 434217) (lf 7379517383576880857140) (lf 434217) (lf 434217)) (node (lf 7852564549) (lf 1130531060959739942) (lf 7852564549) (lf 7852564549)) (node (lf 3490145) (lf 1062939679261065252) (lf 3490145) (lf 3490145))) (node (node (lf 819742003734659206) (lf 8264925058224903012382) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 7896107289032050409536) (lf 1581121) (lf 1581121)) (node (lf 1135037413527748780) (lf 1130537662861443182) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 810734798842003486) (lf 1062963868517138480) (lf 810734798842003486) (lf 810734798842003486))) (node (node (lf 88859811120685952419553314) (lf 7896017203845363302440) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 990906280989769868) (lf 16845537416) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114783927) (lf 6051171644292049518604) (lf 17114783927) (lf 17114783927)) (lf 864790095440904244)) (node (node (lf 26941189316623) (lf 8265006130714777223212) (lf 26941189316623) (lf 26941189316623)) (node (lf 1826971) (lf 1044920335231418382) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 1107975678219698212) (lf 3244301) (lf 3244301)) (lf 1144026468625399884)))) (node (node (node (node (lf 1335435) (lf 1144030866671910996) (lf 1335435) (lf 1335435)) (node (lf 3288703017) (lf 9371900847131911159852) (lf 3288703017) (lf 3288703017)) (node (lf 6510338079) (lf 138004682408046) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 1099008061383540844) (lf 3162407) (lf 3162407))) (node (node (lf 10671480971) (lf 7896071240443822080028) (lf 10671480971) (lf 10671480971)) (node (lf 2056347) (lf 112162266251316) (lf 2056347) (lf 2056347)) (node (lf 16040927463) (lf 138005219033136) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 1153035864822644772) (lf 3219847) (lf 3219847))) (node (node (lf 1288063580369010702) (lf 109961766567966) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12027736542807803314182) (lf 112163608428616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315529777) (lf 747687707224096804) (lf 7315529777) (lf 7315529777)) (node (lf 783718705078321192) (lf 1107999865461932100) (lf 783718705078321192) (lf 783718705078321192))) (node (node (lf 57727112241189) (lf 8265042157312772997160) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430134419) (lf 134150821576820) (lf 14430134419) (lf 14430134419)) (node (lf 1040507) (lf 1098955282677366796) (lf 1040507) (lf 1040507)) (lf 900827140072210486))) (node (node (node (lf 2617368583) (lf 7526983236581629083676) (lf 2617368583) (lf 2617368583)) (node (lf 103915996881045) (lf 8264961095818015064110) (lf 103915996881045) (lf 103915996881045)) (node (lf 17248821457) (lf 17181925526) (lf 17248821457) (lf 17248821457)) (node (lf 3408193) (lf 140748629655590) (lf 3408193) (lf 3408193))) (node (node (lf 1712265) (lf 9298122869240100470812) (lf 1712265) (lf 1712265)) (node (lf 16980123837) (lf 105565330604086) (lf 16980123837) (lf 16980123837)) (node (lf 15638241449) (lf 1130517868967493702) (lf 15638241449) (lf 15638241449)) (node (lf 878296495806578716) (lf 936839987327434790) (lf 878296495806578716) (lf 878296495806578716))) (node (node (lf 303139) (lf 8265105202209998159902) (lf 303139) (lf 303139)) (node (lf 7047028807) (lf 117661435084876) (lf 7047028807) (lf 7047028807)) (node (lf 112434676543674628493180980) (lf 1107976776926019622) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 810742501865848876) (lf 1153051260267364422) (lf 810742501865848876) (lf 810742501865848876))) (node (node (lf 127554691580040) (lf 9298122875837170237480) (lf 127554691580040) (lf 127554691580040)) (node (lf 122609976533143) (lf 137998104920076) (lf 122609976533143) (lf 122609976533143)) (node (lf 9335178535360133824700) (lf 7305649321597894688782) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1008913531800387648))) (node (node (node (lf 13490004101) (lf 7895963154052764991516) (lf 13490004101) (lf 13490004101)) (node (lf 1107989974220161174) (lf 116559910174766) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925315) (lf 1130537657895387172) (lf 1925315) (lf 1925315)) (node (lf 3457357) (lf 140753461493870) (lf 3457357) (lf 3457357))) (node (node (lf 954848892909928580) (lf 7822194193255813709854) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8523341871) (lf 7896161326730020814902) (lf 8523341871) (lf 8523341871)) (node (lf 139104127639757) (lf 1062977065811017832) (lf 139104127639757) (lf 139104127639757)) (node (lf 954870333855924252) (lf 1153055656166457382) (lf 954870333855924252) (lf 954870333855924252))) (node (node (lf 125906229469349) (lf 7379481348182792060968) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 8265105231896812109908) (lf 13758980235) (lf 13758980235)) (node (lf 134705544077493) (lf 1044943974328762438) (lf 134705544077493) (lf 134705544077493)) (node (lf 810743601377476654) (lf 1153055660864077932) (lf 810743601377476654) (lf 810743601377476654))) (node (node (lf 90673421238059478307651596) (lf 7379517379178834346028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 794697) (lf 85222218645518) (lf 794697) (lf 794697)) (node (lf 17249050849) (lf 91269532647462) (lf 17249050849) (lf 17249050849)) (lf 13691543628))) (node (node (node (lf 10537246853) (lf 7895990175650529263644) (lf 10537246853) (lf 10537246853)) (node (lf 516139) (lf 8264961099116549947444) (lf 516139) (lf 516139)) (node (lf 16443580645) (lf 1130534359494672422) (lf 16443580645) (lf 16443580645)) (node (lf 3342691) (lf 891802890871013412) (lf 3342691) (lf 3342691))) (node (node (lf 963870386419851398) (lf 7084360459103108497438) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 140750441922748) (lf 7822338327135587500096) (lf 140750441922748) (lf 140750441922748)) (node (lf 140203773485231) (lf 747674513084563468) (lf 140203773485231) (lf 140203773485231)) (node (lf 864777994370547742) (lf 140753058463792) (lf 864777994370547742) (lf 864777994370547742))) (node (node (lf 100617059377319) (lf 7379517376979811090472) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472298815628) (lf 91269868093478) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140204310421719) (lf 140747421614092) (lf 140204310421719) (lf 140204310421719)) (lf 918841538447507508)) (node (node (lf 91277957943850287122169894) (lf 109962706092076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 2056395) (lf 1071941932995690510) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 1062940781457539110) (lf 3375389) (lf 3375389)) (lf 14362001475))))) (node (node (node (node (node (lf 548871) (lf 16912769148) (lf 548871) (lf 548871)) (node (lf 1071961176664260774) (lf 112161729380396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16980386013) (lf 16845553812) (lf 16980386013) (lf 16980386013)) (node (lf 3359007) (lf 134150351650864) (lf 3359007) (lf 3359007))) (node (node (lf 13758734477) (lf 8264952078723155656732) (lf 13758734477) (lf 13758734477)) (node (lf 1548443) (lf 7822284277342989189172) (lf 1548443) (lf 1548443)) (node (lf 1099008067021611172) (lf 108862053597232) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3408241) (lf 140748494766116) (lf 3408241) (lf 3408241))) (node (node (lf 1269907) (lf 8264952079822667284510) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 123158187999296) (lf 1630403) (lf 1630403)) (node (lf 139654017663150) (lf 9933226032) (lf 139654017663150) (lf 139654017663150)) (node (lf 10603749406) (lf 1099009158747635760) (lf 10603749406) (lf 10603749406))) (node (node (lf 127004935774343) (lf 7379562412976084877352) (lf 127004935774343) (lf 127004935774343)) (node (lf 6510223433) (lf 16845439044) (lf 6510223433) (lf 6510223433)) (node (lf 9372058511608756486326) (lf 738667309266403340) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 963869287243235380))) (node (node (node (lf 1089541) (lf 1144031966183538774) (lf 1089541) (lf 1089541)) (node (lf 12148170899) (lf 9371954890327439704108) (lf 12148170899) (lf 12148170899)) (node (lf 17114603743) (lf 137999850586150) (lf 17114603743) (lf 17114603743)) (node (lf 3326247) (lf 90170020364324) (lf 3326247) (lf 3326247))) (node (node (lf 96217938911371) (lf 9371846795140289593372) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362575901) (lf 123157382692916) (lf 4362575901) (lf 4362575901)) (node (lf 16040911047) (lf 114359611818052) (lf 16040911047) (lf 16040911047)) (node (lf 3506557) (lf 1153051257985663012) (lf 3506557) (lf 3506557))) (node (node (lf 14966579351) (lf 112160789856286) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575462789314) (lf 139651399532616) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990771) (lf 1044925282631090212) (lf 1990771) (lf 1990771)) (node (lf 918841537642201128) (lf 1108015258624950340) (lf 918841537642201128) (lf 918841537642201128))) (node (node (lf 57727649128485) (lf 8265060171711282511912) (lf 57727649128485) (lf 57727649128485)) (node (lf 134704470319253) (lf 17181925512) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072701) (lf 9076861010750892507148) (lf 2072701) (lf 2072701)) (lf 1135007172595253302))) (node (node (node (lf 11208302727) (lf 9297870667660967264284) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675319574676) (lf 9298023799943902789678) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 106994141370981130044981282) (lf 90170355908644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 108861718052932) (lf 3195205) (lf 3195205))) (node (node (lf 12013723795) (lf 6420223629252828135454) (lf 12013723795) (lf 12013723795)) (node (lf 16980091053) (lf 7896107283534492270646) (lf 16980091053) (lf 16980091053)) (node (lf 16040960235) (lf 1130534361642156102) (lf 16040960235) (lf 16040960235)) (node (lf 819744752848519196) (lf 8781541983078813581350) (lf 819744752848519196) (lf 819744752848519196))) (node (node (lf 1466531) (lf 9372080983420424912926) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 9371954907919625748556) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104664576213) (lf 129751499767856) (lf 139104664576213) (lf 139104664576213)) (node (lf 900827139401121836) (lf 8781713142954398154832) (lf 900827139401121836) (lf 900827139401121836))) (node (node (lf 15772000427) (lf 95669054717996) (lf 15772000427) (lf 15772000427)) (node (lf 1108003719927611542) (lf 936833944040112140) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358887615) (lf 1153011674090078222) (lf 141304358887615) (lf 141304358887615)) (lf 1144021520621748288))) (node (node (node (lf 9597722763) (lf 6641602571436743295004) (lf 9597722763) (lf 9597722763)) (node (lf 3691421737) (lf 7896161322331974303790) (lf 3691421737) (lf 3691421737)) (node (lf 1876069) (lf 91269867536422) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 8560036937906308562980) (lf 3391835) (lf 3391835))) (node (node (lf 100615985488019) (lf 6641611579735509680158) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114341567) (lf 9371909859828724056118) (lf 17114341567) (lf 17114341567)) (node (lf 130307497500845) (lf 140754334580840) (lf 130307497500845) (lf 130307497500845)) (node (lf 1144003926019784732) (lf 130849266237488) (lf 1144003926019784732) (lf 1144003926019784732))) (node (node (lf 8412526040113757855906) (lf 9297942731852075089960) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388872717) (lf 9371954913417183887446) (lf 44535388872717) (lf 44535388872717)) (node (lf 13798700558169410289718) (lf 1062963870396416080) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 918829992434565166)) (node (node (lf 846771849111306380) (lf 9297978762848117375020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1810643) (lf 1130494775464869902) (lf 1810643) (lf 1810643)) (node (lf 3318163) (lf 747687708029403172) (lf 3318163) (lf 3318163)) (lf 963882483530252364)))) (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 117659287601196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832803997) (lf 16845537328) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 114359142056004) (lf 3522847) (lf 3522847))) (node (node (lf 7527046286980775231620) (lf 100066027552796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564827) (lf 7527172400960118521908) (lf 1564827) (lf 1564827)) (node (lf 7047274567) (lf 127553751547952) (lf 7047274567) (lf 7047274567)) (node (lf 3309941) (lf 8781541981979301953572) (lf 3309941) (lf 3309941))) (node (node (lf 156134677913626) (lf 7896026205547059920926) (lf 156134677913626) (lf 156134677913626)) (node (lf 97926681115943860034904130) (lf 8265096213702441074752) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449976913) (lf 17181081736) (lf 7449976913) (lf 7449976913)) (node (lf 963877533244899358) (lf 1062958370958917700) (lf 963877533244899358) (lf 963877533244899358))) (node (node (lf 8486322024707362447522) (lf 8265006128515753967656) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15101206733) (lf 138002669043792) (lf 15101206733) (lf 15101206733)) (node (lf 17248985321) (lf 8707601870102859120652) (lf 17248985321) (lf 17248985321)) (lf 1135006070465912884))) (node (node (node (lf 9463472261) (lf 6198817663272125448220) (lf 9463472261) (lf 9463472261)) (node (lf 16308920467) (lf 98967723868206) (lf 16308920467) (lf 16308920467)) (node (lf 17114587295) (lf 138001998069830) (lf 17114587295) (lf 17114587295)) (node (lf 3359023) (lf 1107975678353915940) (lf 3359023) (lf 3359023))) (node (node (lf 1171597) (lf 116558702215196) (lf 1171597) (lf 1171597)) (node (lf 8389107765) (lf 8265105214304626065460) (lf 8389107765) (lf 8389107765)) (node (lf 15503777959) (lf 129752774836292) (lf 15503777959) (lf 15503777959)) (node (lf 3408255) (lf 936839987327270950) (lf 3408255) (lf 3408255))) (node (node (lf 1581215) (lf 117658348077086) (lf 1581215) (lf 1581215)) (node (lf 1035945575395639430) (lf 8265105225299742343240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577880275) (lf 91268592468006) (lf 16577880275) (lf 16577880275)) (node (lf 963877533915988008) (lf 8707800060372300988486) (lf 963877533915988008) (lf 963877533915988008))) (node (node (lf 128104447402149) (lf 123156577386536) (lf 128104447402149) (lf 128104447402149)) (node (lf 1098999269653364884) (lf 137998642544652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1711436586065690684) (lf 747680011045355534) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 12886237248))) (node (node (node (lf 13355835527) (lf 6641584557038233780252) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 7896107279136445759534) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 936838892849070116) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 140750777139270) (lf 3342661) (lf 3342661))) (node (node (lf 117108525670547) (lf 8264898036627138740254) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592311) (lf 8265060179407863906358) (lf 4362592311) (lf 4362592311)) (node (lf 16040943787) (lf 140754334302278) (lf 16040943787) (lf 16040943787)) (node (lf 900809546141335580) (lf 8560226090190170095654) (lf 900809546141335580) (lf 900809546141335580))) (node (node (lf 88255274378863047984037892) (lf 7527046293573482151976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127557309112518) (lf 139652204838996) (lf 127557309112518) (lf 127557309112518)) (node (lf 16980549813) (lf 108860778528836) (lf 16980549813) (lf 16980549813)) (node (lf 13087637548) (lf 9076870055333542608976) (lf 13087637548) (lf 13087637548))) (node (node (lf 24741897609229) (lf 9297942734051098345516) (lf 24741897609229) (lf 24741897609229)) (node (lf 712789) (lf 1062934733606715404) (lf 712789) (lf 712789)) (node (lf 9445881521099197104318) (lf 936826793187901454) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 13422362691))) (node (node (node (lf 42334217805837) (lf 7822194192156302082076) (lf 42334217805837) (lf 42334217805837)) (node (lf 450601) (lf 9298167915131978907694) (lf 450601) (lf 450601)) (node (lf 7852630117) (lf 936839992360697894) (lf 7852630117) (lf 7852630117)) (node (lf 3375457) (lf 891802890870849572) (lf 3375457) (lf 3375457))) (node (node (lf 118208171532423) (lf 95668115193886) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819226783) (lf 7527172407557188288576) (lf 12819226783) (lf 12819226783)) (node (lf 1067481769849749676) (lf 1108015261108060268) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 774708756708950046) (lf 1062958370958917680) (lf 774708756708950046) (lf 774708756708950046))) (node (node (lf 1368103) (lf 7527082322370501181480) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386380) (lf 137998105640972) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577880247) (lf 1108015259832991852) (lf 16577880247) (lf 16577880247)) (lf 1008913530592428078)) (node (node (lf 8707709974640019669132) (lf 105564659515436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1827027) (lf 891797947900542990) (lf 1827027) (lf 1827027)) (node (lf 3547567) (lf 936838892379308068) (lf 3547567) (lf 3547567)) (lf 1135019269370642508)))) (node (node (node (node (lf 1335431) (lf 1008922877850550356) (lf 1335431) (lf 1335431)) (node (lf 3288719401) (lf 7896161321232462676012) (lf 3288719401) (lf 3288719401)) (node (lf 1826911) (lf 138004279754856) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 1044943975134068806) (lf 3260709) (lf 3260709))) (node (node (lf 1215997189164187654) (lf 7379562406379015110684) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 2056371) (lf 8265042163909842763828) (lf 2056371) (lf 2056371)) (node (lf 7986798663) (lf 138004682096688) (lf 7986798663) (lf 7986798663)) (node (lf 3309943) (lf 8781587017975575740452) (lf 3309943) (lf 3309943))) (node (node (lf 103914386137229) (lf 7896071241543333707806) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943859833552900) (lf 9371909865326282195008) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449747505) (lf 114359276732496) (lf 7449747505) (lf 7449747505)) (node (lf 1144021518340046878) (lf 1044949469739221060) (lf 1144021518340046878) (lf 1144021518340046878))) (node (node (lf 1384489) (lf 109962437656616) (lf 1384489) (lf 1384489)) (node (lf 16309199059) (lf 138004548092012) (lf 16309199059) (lf 16309199059)) (node (lf 17181884648) (lf 7305658327697637818380) (lf 17181884648) (lf 17181884648)) (lf 1144021519816441908))) (node (node (node (lf 11074117765) (lf 6715326497336932417564) (lf 11074117765) (lf 11074117765)) (node (lf 7852171315) (lf 7527091332868290822190) (lf 7852171315) (lf 7852171315)) (node (lf 17248821471) (lf 138004682424430) (lf 17248821471) (lf 17248821471)) (node (lf 3522875) (lf 936839992025153574) (lf 3522875) (lf 3522875))) (node (node (lf 1155209) (lf 139648446742556) (lf 1155209) (lf 1155209)) (node (lf 12953559221) (lf 9371954894725486215220) (lf 12953559221) (lf 12953559221)) (node (lf 15638257865) (lf 17181139012) (lf 15638257865) (lf 15638257865)) (node (lf 711654507528044572) (lf 1107976775717486630) (lf 711654507528044572) (lf 711654507528044572))) (node (node (lf 15101075613) (lf 7896161313535881281566) (lf 15101075613) (lf 15101075613)) (node (lf 57729259987013) (lf 9371954905720602493000) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727329169461) (lf 1062940780652232742) (lf 68727329169461) (lf 68727329169461)) (node (lf 1144006675268616232) (lf 1153035867104346182) (lf 1144006675268616232) (lf 1144006675268616232))) (node (node (lf 127554691580068) (lf 8265096200508301541416) (lf 127554691580068) (lf 127554691580068)) (node (lf 1761367) (lf 747682759690207244) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131196) (lf 6125057700878335901710) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 954870336271843392))) (node (node (node (lf 11342520455) (lf 7527028272577902870556) (lf 11342520455) (lf 11342520455)) (node (lf 135801968320663) (lf 112161863598126) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892547) (lf 1062939682415673380) (lf 1892547) (lf 1892547)) (node (lf 3260743) (lf 140753058840680) (lf 3260743) (lf 3260743))) (node (node (lf 117110136348821) (lf 6641602572536254922782) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309023) (lf 123157516910646) (lf 4228309023) (lf 4228309023)) (node (lf 8389500973) (lf 1130533262801600592) (lf 8389500973) (lf 8389500973)) (node (lf 918820090991370268) (lf 9076861025044543668262) (lf 918820090991370268) (lf 918820090991370268))) (node (node (lf 95119098552453) (lf 8264916056523206393896) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044949476249747592) (lf 138553498501216) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104664461525) (lf 135249057988676) (lf 139104664461525) (lf 139104664461525)) (node (lf 1135014320024813612) (lf 1153052362060709992) (lf 1135014320024813612) (lf 1135014320024813612))) (node (node (lf 59926403915789) (lf 7896017206044386557996) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510256201) (lf 140747891376140) (lf 6510256201) (lf 6510256201)) (node (lf 141304359002305) (lf 8560226076996030562318) (lf 141304359002305) (lf 141304359002305)) (lf 1135017070347386952))) (node (node (node (lf 13758472331) (lf 9371720694350722990108) (lf 13758472331) (lf 13758472331)) (node (lf 532521) (lf 7527091336166825705524) (lf 532521) (lf 532521)) (node (lf 7852564517) (lf 1062940781927301158) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 1071946878650023972) (lf 3514795) (lf 3514795))) (node (node (lf 963857191810515078) (lf 9297942726354516951070) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1441187619047702576) (lf 8265042170506912530496) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1957999) (lf 140754334629998) (lf 1957999) (lf 1957999)) (node (lf 878300893987373086) (lf 1098992666072973360) (lf 878300893987373086) (lf 878300893987373086))) (node (node (lf 88859811084653856798556166) (lf 8264952085320225423400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963875027697804) (lf 10403102856) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577781975) (lf 82473305341964) (lf 16577781975) (lf 16577781975)) (lf 878307492533633076)) (node (node (lf 61026184060967) (lf 9298023798844391161900) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728715) (lf 1130531059349127182) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 91269397610534) (lf 3162383) (lf 3162383)) (lf 14227767363)))) (node (node (node (node (lf 1597579) (lf 1008923977362178134) (lf 1597579) (lf 1597579)) (node (lf 4362477613) (lf 8265105209906579554348) (lf 4362477613) (lf 4362477613)) (node (lf 8523604055) (lf 138005085061236) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 140753461477486) (lf 3211559) (lf 3211559))) (node (node (lf 11745222795) (lf 8265006121918684200988) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150015983770) (lf 7822338320538517733428) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577798375) (lf 17181138992) (lf 16577798375) (lf 16577798375)) (node (lf 3375485) (lf 8781695104366632828964) (lf 3375485) (lf 3375485))) (node (node (lf 1288081172555055118) (lf 7822320294045380313118) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 98531217821732469624815622) (lf 9298077857433082495048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047094321) (lf 90169080676388) (lf 7047094321) (lf 7047094321)) (node (lf 878297596123529256) (lf 140751447654468) (lf 878297596123529256) (lf 878297596123529256))) (node (node (lf 3288670247) (lf 9298059825442386935848) (lf 3288670247) (lf 3288670247)) (node (lf 16309182611) (lf 138005084962932) (lf 16309182611) (lf 16309182611)) (node (lf 2072827) (lf 140746883989516) (lf 2072827) (lf 2072827)) (lf 12214362166))) (node (node (node (lf 4764852231) (lf 86871887822876) (lf 4764852231) (lf 4764852231)) (node (lf 134702859460757) (lf 7527136368864564609070) (lf 134702859460757) (lf 134702859460757)) (node (lf 1153045214564942032) (lf 747687708499165220) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506497) (lf 108861718052912) (lf 3506497) (lf 3506497))) (node (node (lf 114358739894408) (lf 9371909845535072895004) (lf 114358739894408) (lf 114358739894408)) (node (lf 12685058221) (lf 7896071254737473241142) (lf 12685058221) (lf 12685058221)) (node (lf 15638012073) (lf 1044943975603830854) (lf 15638012073) (lf 15638012073)) (node (lf 783715955829489692) (lf 1044926379994939430) (lf 783715955829489692) (lf 783715955829489692))) (node (node (lf 319523) (lf 9298122870339612098590) (lf 319523) (lf 319523)) (node (lf 5436416069) (lf 123158993305676) (lf 5436416069) (lf 5436416069)) (node (lf 13724936101521842143284) (lf 140748629540902) (lf 13724936101521842143284) (lf 13724936101521842143284)) (node (lf 878300894926897196) (lf 1153052359779008582) (lf 878300894926897196) (lf 878300894926897196))) (node (node (lf 127554691563656) (lf 9298167911833444024360) (lf 127554691563656) (lf 127554691563656)) (node (lf 135804116066455) (lf 85221546950668) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902398014) (lf 7674584203072756809742) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1135012670153392192))) (node (node (node (lf 13490266249) (lf 8264898035527627112476) (lf 13490266249) (lf 13490266249)) (node (lf 1107986125593821334) (lf 117659421818926) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925283) (lf 1130538757407031332) (lf 1925283) (lf 1925283)) (node (lf 3490125) (lf 747687701318516772) (lf 3490125) (lf 3490125))) (node (node (lf 954862087519248530) (lf 7895981169550786134046) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523341855) (lf 8265096208204882935862) (lf 8523341855) (lf 8523341855)) (node (lf 139104127639725) (lf 1130533264412213352) (lf 139104127639725) (lf 139104127639725)) (node (lf 963859940924637212) (lf 108856349327408) (lf 963859940924637212) (lf 963859940924637212))) (node (node (lf 99517413499013) (lf 7527055300772736909352) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772246155) (lf 9298122900026426048596) (lf 15772246155) (lf 15772246155)) (node (lf 9298262528114529304756) (lf 1062958372838277190) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 819750800632234030)) (node (node (lf 90673421238059478307602444) (lf 100067101294636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1549291054145634376) (lf 137998776778766) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17249050817) (lf 10067542064) (lf 17249050817) (lf 17249050817)) (lf 13690830915))) (node (node (node (lf 11610988677) (lf 8264925057125391384604) (lf 11610988677) (lf 11610988677)) (node (lf 94905178124558540946620442) (lf 9371765743541136310324) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15638241445) (lf 1130537658029604902) (lf 15638241445) (lf 15638241445)) (node (lf 3178857) (lf 936838887815807012) (lf 3178857) (lf 3178857))) (node (node (lf 237595) (lf 7379508364282998194206) (lf 237595) (lf 237595)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 140203773452463) (lf 76974941306892) (lf 140203773452463) (lf 140203773452463)) (node (lf 878307491057238046) (lf 1071986461069115440) (lf 878307491057238046) (lf 878307491057238046))) (node (node (lf 96218610196615) (lf 7527091329569755938856) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712209) (lf 137999850471462) (lf 1712209) (lf 1712209)) (node (lf 140204310421687) (lf 738672811656380428) (lf 140204310421687) (lf 140204310421687)) (lf 12080930868)) (node (node (lf 91277957943850287122169870) (lf 7822320301741961707564) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663131) (lf 1130534357884059662) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 1107976777731325990) (lf 3391773) (lf 3391773)) (lf 14362894422))))) (node (node (node (node (node (lf 1106053) (lf 16912449603) (lf 1106053) (lf 1106053)) (node (lf 1071952929991475342) (lf 7822338316140471222316) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101304989) (lf 137999716352036) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 135249863295024) (lf 3408159) (lf 3408159))) (node (node (lf 95118293049477) (lf 9297969746852769595420) (lf 95118293049477) (lf 95118293049477)) (node (lf 2056381) (lf 8265006135112823734324) (lf 2056381) (lf 2056381)) (node (lf 1892455) (lf 138001997414448) (lf 1892455) (lf 1892455)) (node (lf 3457393) (lf 7674737337554715590692) (lf 3457393) (lf 3457393))) (node (node (lf 1269899) (lf 9297969747952281223198) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 138551351017536) (lf 1663171) (lf 1663171)) (node (lf 139654017630382) (lf 9933226052) (lf 139654017630382) (lf 139654017630382)) (node (lf 13087522846) (lf 140753461166128) (lf 13087522846) (lf 13087522846))) (node (node (lf 100617059360903) (lf 7527136365566029725736) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513262256791060552) (lf 108862054137926) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17249001717) (lf 7305649320498383061004) (lf 17249001717) (lf 17249001717)) (lf 1008905283517022260))) (node (node (node (lf 2483134469) (lf 1135030262339436640) (lf 2483134469) (lf 2483134469)) (node (lf 16308936883) (lf 9372080991117006307372) (lf 16308936883) (lf 16308936883)) (node (lf 15101321375) (lf 10403102768) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 891802896239738916) (lf 3375405) (lf 3375405))) (node (node (lf 96217938911367) (lf 112160655638556) (lf 96217938911367) (lf 96217938911367)) (node (lf 8389140541) (lf 138550545711156) (lf 8389140541) (lf 8389140541)) (node (lf 16040911015) (lf 138002668585028) (lf 16040911015) (lf 16040911015)) (node (lf 3539325) (lf 1153052357497307172) (lf 3539325) (lf 3539325))) (node (node (lf 8191210140077751713934) (lf 8265060166213724373022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 963880284776317062) (lf 7896161336625625464904) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986913395) (lf 1062939681140604964) (lf 7986913395) (lf 7986913395)) (node (lf 11275624488) (lf 140753326932036) (lf 11275624488) (lf 11275624488))) (node (node (lf 7046766629) (lf 9298077839840896450600) (lf 7046766629) (lf 7046766629)) (node (lf 134705007206549) (lf 698136016963354636) (lf 134705007206549) (lf 134705007206549)) (node (lf 1711436586065756268) (lf 1153051256375050252) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 1135014320695902262))) (node (node (node (lf 13355786375) (lf 9371657643955939688476) (lf 13355786375) (lf 13355786375)) (node (lf 1098977826827436180) (lf 7527172397661583638574) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1892581) (lf 137999715696676) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 114359276273732) (lf 3227973) (lf 3227973))) (node (node (lf 14161207443) (lf 6641584558137745408030) (lf 14161207443) (lf 14161207443)) (node (lf 16980091037) (lf 8265042165009354391606) (lf 16980091037) (lf 16980091037)) (node (lf 15906726091) (lf 1130537660177088582) (lf 15906726091) (lf 15906726091)) (node (lf 819740898585133084) (lf 9002902911963730853926) (lf 819740898585133084) (lf 819740898585133084))) (node (node (lf 1351717) (lf 6420241649148895789096) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 117661971955796) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104664576181) (lf 134149546344496) (lf 139104664576181) (lf 139104664576181)) (node (lf 918828892922937388) (lf 9003074071839315427408) (lf 918828892922937388) (lf 918828892922937388))) (node (node (lf 11745452171) (lf 7822203208151649861676) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553853078) (lf 1130517865075179532) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099734106334) (lf 1153012773601722382) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 918844280247222339))) (node (node (node (lf 13624254603) (lf 6715389547731715719196) (lf 13624254603) (lf 13624254603)) (node (lf 450613) (lf 8265096203806836424750) (lf 450613) (lf 450613)) (node (lf 7852597349) (lf 137999849914406) (lf 7852597349) (lf 7852597349)) (node (lf 3490139) (lf 8707610890496253411364) (lf 3490139) (lf 3490139))) (node (node (lf 118208171532435) (lf 7084333437505344225310) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292335) (lf 9298167919530025418806) (lf 12819292335) (lf 12819292335)) (node (lf 139104127393965) (lf 1071986464089030764) (lf 139104127393965) (lf 139104127393965)) (node (lf 1144000075715338268) (lf 17180426288) (lf 1144000075715338268) (lf 1144000075715338268))) (node (node (lf 8412490009117514285188) (lf 6715425583125804515368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 9372081014206750490710) (lf 59928820162573) (lf 59928820162573)) (node (lf 13798732086115580952630) (lf 140751448113232) (lf 13798732086115580952630) (lf 13798732086115580952630)) (lf 918841538044854318)) (node (node (lf 1062952877763674276) (lf 9371765739143089799212) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1810635) (lf 137998239137806) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 90169885982756) (lf 3350935) (lf 3350935)) (lf 1008918477656555596)))) (node (node (node (node (lf 1597573) (lf 963886874261880899) (lf 1597573) (lf 1597573)) (node (lf 35737416622125) (lf 123156845821996) (lf 35737416622125) (lf 35737416622125)) (node (lf 16980353229) (lf 16845537348) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 127553281785924) (lf 3178789) (lf 3178789))) (node (node (lf 1171471) (lf 7896026204447548293148) (lf 1171471) (lf 1171471)) (node (lf 2056383) (lf 109963242962996) (lf 2056383) (lf 2056383)) (node (lf 7047274535) (lf 138004279394352) (lf 7047274535) (lf 7047274535)) (node (lf 3162487) (lf 1153030367264423972) (lf 3162487) (lf 3162487))) (node (node (lf 10537312397) (lf 8264961087021922041886) (lf 10537312397) (lf 10537312397)) (node (lf 97926090784102505085681668) (lf 9371900858127027437632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449976881) (lf 90170020921380) (lf 7449976881) (lf 7449976881)) (node (lf 1134993975838007326) (lf 1098987168514752580) (lf 1134993975838007326) (lf 1134993975838007326))) (node (node (lf 8486285992611741450374) (lf 9298023796645367906344) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101206729) (lf 127553751810152) (lf 15101206729) (lf 15101206729)) (node (lf 140753999134952) (lf 9002749775282748817420) (lf 140753999134952) (lf 140753999134952)) (lf 1135014320561684532))) (node (node (node (lf 10000343173) (lf 6346391615862070296604) (lf 10000343173) (lf 10000343173)) (node (lf 8929043885775664726162) (lf 7896017207143898185774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843297) (lf 138002669158480) (lf 1843297) (lf 1843297)) (node (lf 3457327) (lf 140748495437860) (lf 3457327) (lf 3457327))) (node (node (lf 1171593) (lf 117658213859356) (lf 1171593) (lf 1171593)) (node (lf 4094009373) (lf 9298122882434240004148) (lf 4094009373) (lf 4094009373)) (node (lf 1908841) (lf 138004547862596) (lf 1908841) (lf 1908841)) (node (lf 3473791) (lf 1044926379994775590) (lf 3473791) (lf 3473791))) (node (node (lf 1843359) (lf 123155906297886) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 9298122893429356281928) (lf 1646665) (lf 1646665)) (node (lf 9224480056519836713138) (lf 891803994811842598) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1008898686447255592) (lf 8781587036667273412678) (lf 1008898686447255592) (lf 1008898686447255592))) (node (node (lf 128104447402121) (lf 138549740404776) (lf 128104447402121) (lf 128104447402121)) (node (lf 134154714497172) (lf 137998776762380) (lf 134154714497172) (lf 134154714497172)) (node (lf 141304224719085) (lf 82472901935118) (lf 141304224719085) (lf 141304224719085)) (lf 12885450816))) (node (node (node (lf 11208417415) (lf 6715371533333206204444) (lf 11208417415) (lf 11208417415)) (node (lf 7986405415) (lf 8265042160611307880494) (lf 7986405415) (lf 7986405415)) (node (lf 1876131) (lf 1130517866685792292) (lf 1876131) (lf 1876131)) (node (lf 3162439) (lf 1044949472826425424) (lf 3162439) (lf 3162439))) (node (node (lf 117110136283283) (lf 9297915704756752678942) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592303) (lf 9371864823832450269238) (lf 4362592303) (lf 4362592303)) (node (lf 9224444023324234301610) (lf 1044949473161969744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 900805692213452828) (lf 8707800042780114944038) (lf 900805692213452828) (lf 900805692213452828))) (node (node (lf 88255274414891845003001860) (lf 94569274638376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114362699792520) (lf 123159664394326) (lf 114362699792520) (lf 114362699792520)) (node (lf 16443547861) (lf 114358336749636) (lf 16443547861) (lf 16443547861)) (node (lf 1008900885470511148) (lf 1153055658985029712) (lf 1008900885470511148) (lf 1008900885470511148))) (node (node (lf 26941055082509) (lf 7379508371979579588652) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510272585) (lf 1130533258238197772) (lf 6510272585) (lf 6510272585)) (node (lf 9408965512754617893054) (lf 1044913185855406094) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 13423370312))) (node (node (node (lf 9887797121270128132100) (lf 7895981168451274506268) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362510377) (lf 9371954891426951331886) (lf 4362510377) (lf 4362510377)) (node (lf 7315693637) (lf 1130517866820010022) (lf 7315693637) (lf 7315693637)) (node (lf 3408225) (lf 936838887815643172) (lf 3408225) (lf 3408225))) (node (node (lf 118209782210711) (lf 7822203200455068467230) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 109964048269376) (lf 17114325167) (lf 17114325167)) (node (lf 1135037413930401964) (lf 1130538762238869612) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 878297595452440606) (lf 1107994367903711280) (lf 878297595452440606) (lf 878297595452440606))) (node (node (lf 30239724216359) (lf 98967321215016) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323533) (lf 85221681725454) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114783975) (lf 140753327161452) (lf 17114783975) (lf 17114783975)) (lf 1144021519413788718)) (node (node (lf 1062952877763625100) (lf 7822284272944942678060) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1827019) (lf 1130512367651176462) (lf 1827019) (lf 1827019)) (node (lf 3383707) (lf 1044925283436396580) (lf 3383707) (lf 3383707)) (lf 1144026466477916236)))) (node (node (node (node (lf 1597575) (lf 1135023667417153620) (lf 1597575) (lf 1597575)) (node (lf 4362477615) (lf 8265096202707324796972) (lf 4362477615) (lf 4362477615)) (node (lf 6510338135) (lf 138004548190316) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 1044949472692207696) (lf 3309861) (lf 3309861))) (node (node (lf 1215997190170861578) (lf 105563585773596) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1400987) (lf 9298059832039456702516) (lf 1400987) (lf 1400987)) (node (lf 7986798631) (lf 134150821412912) (lf 7986798631) (lf 7986798631)) (node (lf 3342711) (lf 9002947946860493013028) (lf 3342711) (lf 3342711))) (node (node (lf 8117414155484147122316) (lf 8265006123018195828766) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 9298167925027583557696) (lf 1630279) (lf 1630279)) (node (lf 7315726417) (lf 129752439521388) (lf 7315726417) (lf 7315726417)) (node (lf 774711505823563816) (lf 1062963868517138500) (lf 774711505823563816) (lf 774711505823563816))) (node (node (lf 26940786663461) (lf 7822320299542938452008) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 130852286693486) (lf 14295916691) (lf 14295916691)) (node (lf 17181868264) (lf 76970377740300) (lf 17181868264) (lf 17181868264)) (lf 864791194952532022))) (node (node (node (lf 11074183301) (lf 7084261378811794538524) (lf 11074183301) (lf 11074183301)) (node (lf 7852171301) (lf 100067235512366) (lf 7852171301) (lf 7852171301)) (node (lf 15101305041) (lf 138005085077620) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 1071947980846514214) (lf 3350935) (lf 3350935))) (node (node (lf 14026907785) (lf 9371900838335818137628) (lf 14026907785) (lf 14026907785)) (node (lf 12953559213) (lf 9372080995515052818484) (lf 12953559213) (lf 12953559213)) (node (lf 15638257833) (lf 17181925444) (lf 15638257833) (lf 15638257833)) (node (lf 756694358065217564) (lf 140748628820006) (lf 756694358065217564) (lf 756694358065217564))) (node (node (lf 1843393) (lf 9298113863140357341214) (lf 1843393) (lf 1843393)) (node (lf 5436416071) (lf 9372081006510169096264) (lf 5436416071) (lf 5436416071)) (node (lf 13724936101522781667380) (lf 1071947979906990118) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 783720904101576748) (lf 8707908146763358076998) (lf 783720904101576748) (lf 783720904101576748))) (node (node (lf 1044928033423917192) (lf 9298113868637915480104) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7986667591) (lf 1130494775330652172) (lf 7986667591) (lf 7986667591)) (node (lf 9445872513900345000124) (lf 738668407435853838) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 963875884313002048))) (node (node (node (lf 13490004103) (lf 92369446043676) (lf 13490004103) (lf 13490004103)) (node (lf 855784546461073558) (lf 7822338317239982850094) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1892515) (lf 1130533259848810532) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 1108015260772515948) (lf 3293511) (lf 3293511))) (node (node (lf 117110136283269) (lf 6715389548831227346974) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341879) (lf 138550679928886) (lf 8523341879) (lf 8523341879)) (node (lf 7315497005) (lf 1071971070926241872) (lf 7315497005) (lf 7315497005)) (node (lf 10469531676) (lf 1153051258119880742) (lf 10469531676) (lf 10469531676))) (node (node (lf 125905692598437) (lf 9297933724652820332584) (lf 125905692598437) (lf 125905692598437)) (node (lf 127557309112456) (lf 139653010145376) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104664461493) (lf 17180983364) (lf 139104664461493) (lf 139104664461493)) (node (lf 1144008874291871788) (lf 9076870070726705397868) (lf 1144008874291871788) (lf 1144008874291871788))) (node (node (lf 90673421238059478307651620) (lf 8264952087519248678956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 794709) (lf 140754333827084) (lf 794709) (lf 794709)) (node (lf 17249067233) (lf 9076861011850404134926) (lf 17249067233) (lf 17249067233)) (lf 1144024264971190339))) (node (node (node (lf 95118293049483) (lf 95667980976156) (lf 95118293049483) (lf 95118293049483)) (node (lf 516157) (lf 100067638165556) (lf 516157) (lf 516157)) (node (lf 6778560549) (lf 1130533259983028262) (lf 6778560549) (lf 6778560549)) (node (lf 3539297) (lf 1098968476816900132) (lf 3539297) (lf 3539297))) (node (node (lf 963870386419851410) (lf 9371729702649489375262) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17248559295) (lf 9298059838636526469184) (lf 17248559295) (lf 17248559295)) (node (lf 8523735147) (lf 1130538762775740532) (lf 8523735147) (lf 8523735147)) (node (lf 819744752982736926) (lf 1107999865461932080) (lf 819744752982736926) (lf 819744752982736926))) (node (node (lf 88859811120682653817520134) (lf 9297969753449839362088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854109071898132620) (lf 90170356465700) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781943) (lf 738671712144752652) (lf 16577781943) (lf 16577781943)) (lf 900818892459933748)) (node (node (lf 61026184060943) (lf 9371810775139363586092) (lf 61026184060943) (lf 61026184060943)) (node (lf 2056403) (lf 1062934733740933134) (lf 2056403) (lf 2056403)) (node (lf 3211535) (lf 91269397774374) (lf 3211535) (lf 3211535)) (lf 14228676692)))) (node (node (node (node (lf 1335443) (lf 1135024762163740739) (lf 1335443) (lf 1335443)) (node (lf 4362477609) (lf 9298122878036193493036) (lf 4362477609) (lf 4362477609)) (node (lf 6376054815) (lf 138005219278966) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 140753864130676) (lf 3227943) (lf 3227943))) (node (node (lf 10671480967) (lf 9371810766343270563868) (lf 10671480967) (lf 10671480967)) (node (lf 1548349) (lf 8265060178308352278580) (lf 1548349) (lf 1548349)) (node (lf 15638257863) (lf 17181925424) (lf 15638257863) (lf 15638257863)) (node (lf 3391869) (lf 9076843009546522525732) (lf 3391869) (lf 3391869))) (node (node (lf 1288081174635470874) (lf 7896107270340352737310) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 127008023060679) (lf 117661166649416) (lf 127008023060679) (lf 127008023060679)) (node (lf 1657385143260479568) (lf 90169080840228) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 810740302842593320) (lf 1062977062656868420) (lf 810740302842593320) (lf 810740302842593320))) (node (node (lf 57727649128487) (lf 9371846801737359360040) (lf 57727649128487) (lf 57727649128487)) (node (lf 8929188018558074372242) (lf 135250333204598) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089211) (lf 1044912086343778316) (lf 2089211) (lf 2089211)) (lf 13087719478))) (node (node (node (lf 4765048839) (lf 7822131141761518780444) (lf 4765048839) (lf 4765048839)) (node (lf 134702322458773) (lf 105564793733166) (lf 134702322458773) (lf 134702322458773)) (node (lf 843877) (lf 1130494776941264932) (lf 843877) (lf 843877)) (node (lf 3522881) (lf 130851950936112) (lf 3522881) (lf 3522881))) (node (node (lf 10134659219) (lf 9371954881531346681884) (lf 10134659219) (lf 10134659219)) (node (lf 12685058205) (lf 8265006136212335362102) (lf 12685058205) (lf 12685058205)) (node (lf 1049465172316979368) (lf 1130531063107223622) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 878297595318222876) (lf 140748628983846) (lf 878297595318222876) (lf 878297595318222876))) (node (node (lf 1351843) (lf 9371909846634584522782) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 138552156323916) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980549875) (lf 9127362608) (lf 16980549875) (lf 16980549875)) (node (lf 819749701120606252) (lf 1153055658313941062) (lf 819749701120606252) (lf 819749701120606252))) (node (node (lf 3154485291) (lf 9371954888128416448552) (lf 3154485291) (lf 3154485291)) (node (lf 1108007568553951430) (lf 137998105083916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14093884496544365527102) (lf 8560027918612425900046) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1135012667535679552))) (node (node (node (lf 900812293645844612) (lf 9297915703657241051164) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1107989974220062870) (lf 123156980039726) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990851) (lf 140754334023716) (lf 1990851) (lf 1990851)) (node (lf 3178833) (lf 747687702660694052) (lf 3178833) (lf 3178833))) (node (node (lf 954862087049461892) (lf 8264916051025648255006) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575607) (lf 9371900852629469298742) (lf 12953575607) (lf 12953575607)) (node (lf 130307900154029) (lf 1130534363923857512) (lf 130307900154029) (lf 130307900154029)) (node (lf 1008895937198424092) (lf 114354578554928) (lf 1008895937198424092) (lf 1008895937198424092))) (node (node (lf 125906229502117) (lf 95668786282536) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053954476615417994) (lf 9371909876321398472788) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2023543) (lf 1098987169857306694) (lf 2023543) (lf 2023543)) (lf 864786796906020910)) (node (node (lf 130303739125925) (lf 7822239236948668891180) (lf 130303739125925) (lf 130303739125925)) (node (lf 778315) (lf 738675560569667598) (lf 778315) (lf 778315)) (node (lf 17248821441) (lf 10067542084) (lf 17248821441) (lf 17248821441)) (lf 13691805772))) (node (node (node (lf 13758472325) (lf 9371729701549977747484) (lf 13758472325) (lf 13758472325)) (node (lf 1564861) (lf 7379562419573154644020) (lf 1564861) (lf 1564861)) (node (lf 16443613413) (lf 140754334040102) (lf 16443613413) (lf 16443613413)) (node (lf 3211625) (lf 1044925280483311652) (lf 3211625) (lf 3211625))) (node (node (lf 253979) (lf 98966650126366) (lf 253979) (lf 253979)) (node (lf 581699) (lf 9298077853035035983936) (lf 581699) (lf 581699)) (node (lf 139654017663206) (lf 78074452934670) (lf 139654017663206) (lf 139654017663206)) (node (lf 900806791725080606) (lf 1099008059235991600) (lf 900806791725080606) (lf 900806791725080606))) (node (node (lf 127005338443943) (lf 100066832859176) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750395977) (lf 10402988080) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310323415) (lf 140747555831820) (lf 140204310323415) (lf 140204310323415)) (lf 12080144436)) (node (node (lf 131403384971431) (lf 7896107278036934131756) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956932425629850) (lf 1130538755930636302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 9932668976) (lf 3473693) (lf 3473693)) (lf 15033720928))))))
set_option maxRecDepth 524288 in
private def p27302 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x50412a8192a12b043c06c504f827a413a849c04d1f75424626285c309fd423e26383fe9f2f014c7db467b9f2e40fa222c625088a18dc33d508b893e0c148455089860a01441de832a9d2310241d64191a1123a4424f8191065e42361828d23008e0ca2845c32f06513fd620c8ff4a1133a1c0c883331cf9421e0d7805e8beb1a642fa5059805e017a318c6ab0c6209f27d3c4bb08c506460c88d23008638a234ac5270d293e86248831a8323348c74881911d370c1424f834906511a460a08fa68ca315e412e41919a46064474843b382823e820c8ce871c52416425e84b51cfa064473180b50ca236221d7c3af07ca0eca328c0af1cde1a446de41918282064412a8e99016a362401480af1b7a00f482d8e9b0ca1416674390891cc6421c0ca9059205b00fc8165089835e421e02f802f1bd9421615b81e4a10715e41e24691833a1a42840c31b20ff02542fc8652a0fb1124281507b87ea0fbc1df4691893200fc09e82ff03e6018c0ba86910c4a046431b8659063a0ed481d8deca0f302bc6de50778506080a34ac6570d2a1592816d05b20ae3a4e09e902c86230c441b48e92a0eb115422b8022a0af415c32b50738ad2118a34ac66b0d29192e0a081908bcb179432550718d321a3a74dc69b0c8a413474b858d1d3541be00c808ca05b125c816506d898a13b2835c4c50a0541a624d8502a0b3416474c50678bfa181a832c1c90539159e08a80e08ac7159c2218562a0c704f424c8176a0c307c4054505f8cae415c0ba505d821e00cc803505b85fe12541db831ca0b3162c74d50578cd6188a82ac3ef06e1414e251858508b21422828c4b30636193c33e504f83ea05d2826c2fd08e60e8c18943c7822213ca1e2c3c507da0f1a7e5c0531f95412e1c983c2824b049481d425f8086017a12ec25d0512097a348c13d03e605d4048861f8c3e17e634885f8a093002c00380f2a08f001c07a4325860a0c92822c04d0651092e0ac80d7048f092c1408246a08703fc2cd841905ba16f47b6811e9f4f014c7d340fb87d20f8c17585ca81ef03ec00980f69fdb15cc7f65041827e00d40b144f3817e0362277c4f3089213ba351c6a30c571a24315503f891a12ca81ec2e704ad40ee05f80f4829b04ec01381d5029940e605f80dea06f035412250358282064e2558192a0670b847df463584fa190431a5031872a14ba817c1430386008a816c24f02ed40ae24c831b85fe0c6a814c2ff007e0c7229dc47502a214ec813c6150d171a0c345502584460a72811c141094e118a810c5070cf9197e327865ea03f0704101452d88c6168429683fea03b04ec7cf8150a0370a9c2d4501985fa0c42327c6990c9d405e1f583fd06e5405609d814c8b5316642d450138406140a808c599055a16a2295c5a10a55403e17e8469067e0c42806c5f30c2514ae29583fea01711a41a084b2a01315642db5007817e036a802c42d05e21732801c40906e540062cf84290b06172a7ffc0ff05aa047a7f2c2cf1fc93ff615884d90b593fee21882f50ce619d431e4f738b3a102c2a585ba8b73134c7b94529881e16e2071c59d0b6e16e4294847f08c5037606e800b01c53fe6265835e9fe701447f94ff78b3e15a42e583ed0a5d3fd621885bf0d5219b27f9c305077a12a41964ff185de173a7f7c47d035a12fa7f6c2eb0b913e862508190800b00140008fa09fd708ac14e4fe98aa6164a7f3c22304b13f9615382f49fc7006407a4bfd817e03e22e7c59f0b9d1a361c983fe8bcb17943464bfb97fa2fec1ff4fe18c2219fa7efc66b0c95184634d86109fbb0d147edc49f1fb11866060829c8bcf179c30c4069820e01a27d0c46909663e5c18946059f421812193c305064d3f6618283289faf129425682049fab05047ea4fcb860a3f2a7eac191094212b41a94fd38836283a7e1cfc30c093f4627a82088bdf17bc30245a78b32169a7e7c4c509fd3f362cf8193094e12ac2e74fcb895a0ca27e4c4ab03213f1e0a081929f8b02fc0794fc38d5619b27e0c0d3019a008a7dfc1c104113ef620483aa9f770c141964fb99f4610c27dbc305095a0cb27dac141095a064a7d9c40307120dca7d8c5d70bb2174458b4faf8c8e17ce34885f29f5b100c1b94fab8b3a16e27d4c69b0c893e9e25681909f4b17f433746298d4218a22f7c5ef0cda10c27d1c69f0cdd3e86355869c9f3f192c33586169f3b103c1bc4f9b856e3e127ccc4bd06ad1986322869b0cc117262cf85c89f2f191434d867e9f2b13142754f93894613fa7c8c1c10409055e0e084e502ae079a1d2c3a507fd3e3e229845909fd3e36223844909fd3e2e2f586a48d0f01ac2688f848bd317a43434f79855e3de27c4c6a90d393e1e0a1814505393e160e081ea9f07167416284e70b7516ae2cc85aa9f0318ec2fec6a10bf93dfe0a98f7d857a07927bdc30706120ffa7bcc4d50b593dde111867983820af414e410d81fa043231fc69f0c75186e30785078d32186a282c50508a2141a2f6c5ed0c7d178e2f18679088918be344862e8c5b1aac3164f7587260eb27b9c5230b5a1a1434fc6a10d3d3dc631c8f6f8d5618127b6c6b10c1719d430546a98d561aa27b5c28104b13da635485ef0d3a16b27b3c2bf04853d9615e81e69ec70bd4300c6a90d5618e22f5c5eb0c013d8607e82a502193d7e07f841b05a2047a7aec35906e1) (q (ReplayFast.packedGroup 6 0x10fc19380931c41187e2a983a881270cbc02180b51b02397c0148093023240ec6f245f7887e00f4193832f189e196431284990c3e07cc32985f9012a018c2fb90968c3f10fc193832f1c46010c05a9005023240ec6f345f78d42026221fc32700ce10fc72e8e6106921474732446f88de018c01481d30be301bc7d79018887f019c1938057087e02d47138deb207602fc08c861f01f110fe1978349016a42bc28e81f3007639fc6c5806300520d9404a85f71f5217c480c806f087e086c83150af808e39c4288908d1ce942b62178138a1570ea406f46a182321a840bc50a985d60a72853cf8f0b09429620285b2a147010c81d508d894a3eea82fc05d064d3a5e20083aa9cc700ec74b4327864e36ac03383271cc64234022869b20be06bc02f8025005a12840c781f12063389c7128d7d007a018c1b290310129417e033832720bd427e06780c888cf119c2594fb580523ed2846c3271b560c9c71083271cc6423462786530bf200f471181f3012a018c84bc0b51af94236193908d2056389a846ce63036a39f44ca508983e605d283cc06320c707cc7444e639cc6019a82fce2b0a3a388a7fcc3f506e5398e73180470d263fe282bc1af097d40ae0238692a04310b4093500186b601a27c1cc4918960ffa716c24f1c590c9e0338043064e002c012802d005e3e0c81080f5023240048158da9208b00f48028093073e12840c781f1013217dc2fc8fa90ca60c6c21f84951d0636447fec3652031024e01e8d811cbe3ff40318093206317dc2fc8fa90ca6406421f831aa0570c9c0218f830d2600bc6f5500988f212fa30fc24d201236ec6c38e6d0c3e3982810c0431f061a4c807ce6300cd4026730819d1cd9187e031803b03e6187a7c1d00100860c9c00580f500ce3e0c4ca812d04ea2bba802c03d189e194c2fc80930132018c0f98d82a00301641934ffd9b020d9472f4ff986860cf473f4ff3891a0c6a7f7c03b03e6123c0ba4f6b8a3a145474e4e99989e415c6de4def9ed60bea193c0671bde010c193805f016a06540d78ff31fde2c7c1e88b211d3204bc81d4fef864e3fba7f9c067066e3fbe6dd8e611cda361c01d81f300c637ac05f903b01f20464126861f8122187c0b84fcd9b6e3f2628e8dbe9f6b0d948074def9f06010c6f74fa1a00e3fa42794def963e37bc81d812f07a22c827c1cf8306720cc473f4f8380860c9c3554e879d0e313a6f7cde70a3a37ba7bcc2e704b13da603880229d330ca46f38da91bca3a5e627849903e63a1a74ac49b1f9d3a2604a861f02e93a1e32c862502e939f673e8e71033a399273ec1a103523972737c4a7031d398e19e83371cf51aae736851d1d111a8612680f68d3712b41954693893e0caa344c5991ed1031e7bd80c68d0701047ec453b827614ea2dcc5990b7119d6248905e8ce705047e6466b8b323ff218ec59d2011046e07f811a824303fc0904151827605420a7c13b029d042e07e810a861b0bf4186430f85fa0c3a18ac2fd0629047e07f811e823b03fc08e4179827a05e20b8c13d02e10bfe17f831c82eb04f40ba4173827a05ca2e0c59b0b8116f62cd85bc8c8316647bc431985fe0c622d6c5990b5916fe2cd85be8c1b190430646038c82180a332c6750cc919a633a86728cbb19d432e46578cd6195a32dc6890cb518ce350863284fb1a8413e46638d56198a333c6830d2517c634d85f087c319a41f046638cc60f82332c66707c118ce33283e084fb18cc13e4e29894a0c926f6c03d1f4136f601f90629b130c148224d238b4240c20a6c4710299313e01f902a989b0c1c7fc45298b3a14a234cc4a11fdd032608280c88a5f168429745c78b3e171a2e5c59f0b9517362cf85cc831f05040c7418d828206321afc30706bd045e080811682d704fc0b54169827e05a20b2c13f02c9059e09f8166831705040c544cf8b46133a2dbc59d0b6d16d62ce85b48b6716742d9432b860a0caa117c145045d058e09f8162824f040c09345bb8b3a16ea347c2b30b550e7e027839e8c8b12a4844452585d640021ddc59f20090ee60298fb4865b103c7c14329807a00fc6da431185220a2c12c406780ce3a1c84b803d1b7906461c983be80cf064473781a91a4638a40218329211a06447f98e99091612b4182832d076a39f4234832f096619fc33e869b0d32191434780670aca093402e869080cf38a419484ad060a348c021832d07760ee47f98e99211a37b405f8141005e008c0c88e7d08d20bf41978c4d189e14942938e97074e0ffc1ae806708c6362423f802906210f1e11e83c6874f044c1d3900686530ca473181911a4639f4234832f091e38a47f98e991f9200ec83c4329860a348c71480430652129484f8e949b7b40846de509fa13e06420f7c54b0bc107a60f4828303dd4236256908ca143011c7ec509f8a2639ba84ec047213712947ec5099898a13a27bbc2e71eed425e0c88e872136064484c81a1212e3a1c2469050a1370cd473e50999cc637b484c8e288c6f08c406f46258c6e189284cce87017e426432b866b0d0239bc0c8848d0352402c73e50999a4601140c8833b091a0bfc18e905b076a3a6412a80f8a12f06442348e7ca04302bc6914ff188523fc27e4c1a11d264084259439f828209547e440c78a560ffc063839e86270bf41894177827a05da82fc13d1f4207e482f4193809e) (ReplayFast.packedGroup 6 0x439432b831aa1cb188c7f7851d17ee02c466950e3895e06ea5eac3fd020a0fac0838141004611341bc8bd5179a438c62a816703562e4a871ccad089a129c0e7874906ca334c8718cdb21ca065425f834b172543960e78719035e2e4a871c305198232b419a81a50e8a1c6402e8b9297ab0fac1fe837921ca07443a490e921c60fac1fe837903a21d24874828509a6439c5ea50e983a20a141f583690a3232a42698cb521cf1d542c685baa1cb113487281d30e920da46228167035a146465450e59762059c0d690e38a322f2239cc105020e1ce439b8022a1c307445d8431d88160b0418e50df88fe0ea286ec5a321b7132c1ff50d98286050410150d781ce03b401150d58832166c07e8632a1a7071c1044557860e0dc213cc5470aae118a0eec357069e127c7dd40898112045a0ecc1dd04f20762868c33f1ad5433e20685db0a96432a7f0c5991fc14336263835ea1970b1c2db4efd842213e477e50a78826429a863c2a3041e431a7d7c28304fe05f47d750c985de082e2b884290b95081e105828b040d431e0df81daa18b05ec12e4fe19fc216b2861c2e702f64306188820482d711f40b550bf884a175c17785cc8c0318042de50bd85c2081285dc39b019142e615d8faaa16f13e485ac2dd084216fa7e8c21b1df536fe0df8dbe8c63023c7e846278c62189c0eb50b389020592858c5730b9542be0df821103b5429e1638faaa12f176c83fc54d0b6d417e0c3903ca0a30b4c2de504f855a14d42d5502b80fa40aa822c1c105de0822818c4f90b7d40ae0398022a017054c0d95005844609127fec54b1f8d3f8633286a49f9b060412b4fc98c7e16b27e3c2c50bb6197620285b686d719741b54fb7830e3ebe05082029eaf07947a8c48102d13d260a982429e730e4c1e04f258096008a737c44b1cdd3c060288fc49dab128c8534ea389aa190435181d69d3f3db40904e9d8522079a74dc39307510f7e14581e686db0f7c1b64e8d8ac216f2745c06d02153a1e05182089d073e345f04e7f8942063232ec65d0d4939ee0f28e75838a13a2737c45909d139960bd82029cbf11f40b24e5d88ee312272bc1a31bd5389e23e8e258062059a711c1a3189137ce1a4902a9bd700ac6c38f9f2099379e24c8174824b012c0924dd7884a172a6e1c04d2135025e02580969b83123c8054dbf8c62189c0ed437b88ee0dea2b3c0330acd36ee01b8483047e05a26dcc46b1891179e019810f20ba13cc1d082310bce0c4a2fcc1ad0bf136ae249904e9b530ed47dd4d87846e361a6d2c0511fb5364623b90189ae7127c6b94d8788ea053a6c2c4771ff9133e1ac84ce9afb088c12d4d77809a3f6a6b9c3451b1135b6256818e874f0e9c6b64c49804e073c80a463780560cd40a78fe1207d0f1e11182e704b50e9e31b83c7068e31241d345f187c60f0a1e3c637008e0f1c2f88ea319df00c402f4ced857a3e12624c5b10c6d19360428374878f3c0431b804700ba17c475181b1078e3d4231bc5f11d463ce46248f51067618dc0ca81ab1daa19347318f008c6f18dc2f88ea30062097c72b4c4b808a017a624cf3918920ccc7924c498c9a17c475181b108fa18dc79c80b51e0236940318dc51eae2f8624d84be8cf7154c691465388fa059a31bc6371e72017402b832f0be23a8c0188f0119de33b41be834d0bf23b540ce8e630c9b02bc6eb45f19e4a00ac23b8f01015e02ec05a8dd71e92369419e81cf06ca018c2f845e78c9a179c0a7463781763d221e3c513078d0e9e1d38f508bf3128423e864b031e05a47bb81668b63011c74d443f8062058a1e3d09b1ead0e9e7a4851d1e010dee0158313029e0e8431b437586ea0f9c1bd43a5893200fc0fa8e86864f11a433d8fb4824b08042538fc6812f0804737409585d2096a049c53f08c5000e0018dab000610fc6dd8be117be024c0228327065e417c1cf80b51b8635cc24a83b7012a12840c7864b1b72093417382510052016c0888dc11b52025c1e383a48223149c82685650cce192204ac0031f9a019a001c093074e0c9c1a4832f00ce000c02281af0942063c0f880b51c4a35f40149030800704440338093074e06bc02280b50942063c0f88327065e0e7c01e8125012a40ec08c8003208a17e4014865320b6364204acd77007a018c04a85f90ca6416c6f94125807a3614741806320fe416a04bc045028200bc05f81252076040c094820909e60a0c14c81c70486008c18380968223024c1d38327069239ec0d78045016a361c03383650942063c1978dbf03fe39b42378e8b098a389c23c81af008a0d246258c490942063c32582e7073e094414e805b1bd60f1c05f81110b2203642d88f7709d536fe0338e8d0a2a39b26c5c2df05f50e9e1d3803d01260114193832f1b7e39c402e80b51b16018c6e28e9d094e063c32581f1012a17e4329905b1d3e09547154dc5807a37b40fb907e9b7f0e9c193803d00ce024c022832f091a0c6c32985f91b7e129c02e80b5031e07c404a80630a3a360a6dfc0671b6b14742888e749b03088c1204c4f8956063a355c22b1a450e9e033843f0d550e960ff829c813307242314097874e0e9406340038132000c04b46a1891a11a482845f788a213a221fc093008a3eda049c0931b6a019c193843f1b7636dc197851d1b7e37142c58dc3033a40b221fcdb706923f22049c0670bee))) (q (q (ReplayFast.packedGroup 6 0x12445c18029052e0a3425f832f18822dbc87882050c96093429d8cc1173d14ee25f832f076e04445cd8dbb16e114ce6468bd4898312f43b14345827e04140838305068a008c0aa84be827711c45dc802508f22dac29d84ef09d613042288107020a117422d8023027616345d1413b97062e5c14b828d0c3604ec5b7820903ee1d8209dc3611ae62e1c248813b035a184a09dcb9b08e600a417e828505262ddc121813b039e08dc71189d90c1e185c2f18fdf0a660c523b0cb9b050a0a4c0c781ad16ee090c0e782371385186e5c18b9b08e62e5c14b828d16f608148788b6f007632345bd8b7721ce312430d8daa8a772e0c5cb8297051a14ec673820519ce2dec0fa8ba30b5e04fc14283eb0b6e3234082810700461ce410e85dd0ec1184e14282931cbe184c8094ce7850a0a4c0d68e5f20261534309c037048914ee5cb8b77034611e45bb861306c213b42608477039e04ec2d2802905fa0a141498e5d0c1e2e8c2d78ce71736090c2f18237092214ec5c3830b068a273a673c5af1736149c2c58b9e8c2711dc7118477039e00a430986170be63f7c037901916de35cc1998b86977300942628bb919ce336a6c2c4ff0ba242c2673c47909d6126c14283f3051a0fac27f85d10b6e16242e54cdb81c22e3a630c49b09fd2ee623880e1004a0a1414b81e518c2041c082813f171e2ee4669c023191b00dc5b84bb99fba126c5dc8b7b035a192c6468cc18b162e8a646c10507e60a3414983f902060efc07a825a97732e1c1f983f9177232345cf83bf076e06743964c8d97060fac1fc858907522e6c0ce8c8987461caa5dcc195205a2e7c5dc8ba298c30cbc84d8b8706662e0a070c0e118c20cbc84d8b87066a2e0a640c469096531865cb851308e131060318dc49773128c848448b834a36e2070cb8308e200942348105020206a424584b30cfe3ea43088b6b16e200a472e8313209a2ddc1d08b9b006e08fc070448b890e12242458b97173e42445d14683898a408a238cb7f0d0632345dc8297050a3304238813f028207946208c61036a009c23581a7091e334c25987170cfe01b47d49019190111c63418471020a041c0118305191202ec1a64c8999021a0c6468cc117720ff41f580bb19120dcc1b287c899a7040409f86b703363102660c341190132b624584b2992f11442764c0b82ba0792341cbb9004a0ff408283eb020e1a0c6058023190232b4644837306ca320422d847907d60fe464e84e90b5e325c1d483a30fc532b605d8b7e98f30dcc2764c0b8d06009409f8285052e079422e8479020a04041f584eb18f216dc2a5854d01c2302a63ccc81027e310414283eb05260fe42c68c970752090c1d182370f05315680b84ec98330cbc25f4bd5820a041c83a4bd18942415a35fc24f12cd009601286bf0d072dfc238c02f1815009635f8285052e07ac2388cad172600c463c802500b602ec6608cd3066227ea012c4710d7e2e4c012805b213500962388ce721c211c435f8b93006231546568bcd0d0600948458bd08d070a5c1468195032e069463a8cdb0942063c1a4868304112f4672e86171fbe36145dec0bb19a511c635f8285052e07ac238805b07d60ff41bc90e907f20fac01783ab03a602ec5de89f907b2281a238c6bf21d211c41b48b8288e32f4435f8285052e07ac87490eb21da426c5c381d3004a43bc60c84710c2617cc5ea806f80c601ba877c3fd07d60ccc1bc89f8a1db0cbc35f90e921d602cc5b7846f170543ae28d8b8a88e311c471150e996d62eae0178baa88df0da42374c85815e082260ccb83006231125eac0b316dd2f4635f850f172e00bc60c474d8942063a35fc285052e07ac082810717aa1d3409f9013190a008c87486bf03a6143c5e846bf87d60ff41bc829702020a345e68ce721d6081463a81f50ece01b435f50eb835a43862898cda8e9b2f54142829703d60a3487790f318f243ac3a6820921da2f34656836519a602c45c9474d98f21ce40838103015204140838be302821d340114c7998f243845e650f387fa0fac1bc4c79839e074c62a4be397c607dc0f98c7897c70ff41f983eb07f22f8c0fa8bfaa1e3041c08180a8a1df0a1414b81eb07fa0fac64890ef17712f56142829703d60ff41f58bd519222ee464290ef86f231040ea90eb06d23202642cbb919220a1414b81eb07fa04141f58107027e404c011837919020c141b48c8521de1f2402e8b7ea1df0cd464681b116fd418663281f317d1404e082810721dd2f568308285052e07ac5ea8105020e43a40e881d3176204fc01190130a362f12809c1d3202602c45b5501388b6115414b828d202543be0b3813f089a008a874c285052e07ac87450ed81662ef2875c105020e1d1c3a48022977b43ac1b38363177943ae5e28369194943a608281070e9a1d2c01150e796ee065c5bd50e5a1ca06940cf8c3ca1cb31440cb8c70a0c30a1414b81eb17aa041408390e5004632b4142829703d631d409f8c55032e2f340e7871708ae0ff41f58e5d06f2183c3a3850706ca334c8308cc11fb23f7402e81b6a0c3041c0818499007e4182872c285052e07ac5ea8c75179a041c0818305195a33040148499007e439462a81cf08ee065c80a90e70c1d4396226816721ca336c0d88b92a1cf141c830d08902ea41845fb50e5832a31d41828cc1007e1264656833521c6) (ReplayFast.packedGroup 6 0x4140838b6a8e3b1314309c4a509fd0dde2a585b68073012405440258e7200945c38305020a041c01c8377027e184c01143778e7200945c38ba306ee2dfc5b78b7b03e600e43ed8613051a0a5c10181b30e3900e65b8803886ef1ce401c8025170e0c141bb8b7180662dc2012cbb10e722e9c5c58ba316de2dfc01c87db004a0cdc7318b7b172e2ddc5c18b8b066e11dc0158b710bce2dd25d8c739174e2e2c5bf851d171d2e9e39c8ba697472e8c39ccbb100821ce25d8cbb10276011c05d8bb5976a32e419e8ca0976b0ccc19b8ca497631f6c09d8297051a015c022804300aa080c4ad8c27184607cc5ed4bab810a13a233ac03f0ce92e9e05c8038974702b401c4b9f816a06ca5cdc02b08ee405238ec105020e1c6c38e8022972f06b44a34b93815a03825b5c13f006a008a58dc4692031270e7dc85ac8fb700940ca89c3128e1f6c01c4947806a251a4e1c7db16fe068c5bb494fa1ce2dfa4a3c48103c6059a3edc7db008604ea3edc0b501c20114611819d184d1ce605580e0827702ec05a813a804b2e4c0128bbc87fb02e40704377820a041c0a08053004500960128bcd016a2e4a012cb93004a2fdc0358738804b009463a808f06fa0ff41f5806b06ee0a5c1428101051a07ac648820303e621dc52a806d138900965c9806b008a00923b4c1f909263a223b0c42102411ce602080248e4700dc8094719856616b230dc0531ad900e6070803916de01245ba403981c200e45c3861380a22dd22f1c08f017914ee2ec85ca8073038401c8b7b009e2dd201ccb7f033a03845bf849916d6018c01c90628a6715c41df4471887616da070c13b0176038209dc0e1004a0ff41f5813b06e614ec253861308e2333c0d787190c9511c6070813b0282184c6528471020a041c257861b0a6600c4011830519720cd40d48305069a1c8a299c61308e214ec30d80e1194a009426283fd07d60dcc14b828507f207942998067034a178c4a6802f00b6252c18584ed12a211fc1d8461b81c204ec0a080250a7613141fe83eb06e60a5c0828285020e06ac0f2805900461134276461381c204ec0a08471020a041c309861b032a06bc0d58761060a1ce23b0c51d1952314465e83650052073c23b901506623e7c80c461b88e21474012813b07fa0fac070814106e614ec253864b0e32184c082810719520d9430d8305004600bc609461b995204140838cbd06621f7c30d8b1a8e33129c26283f3051a1d82309c13b0a76129c01284c507fa0fac1b983f3051a184c325871917921d8623c8d8509d11c66238813b0c2603840a08105020e1c64018802303521ca238cc141020a041c5d881a517561ca4011461381c204ec23881af0e3114ee1fe80e102760fac0a083730a760a1414b81ab03ca009402c87688a77184c238853b19ae144c667453b81c204ec14b828d0ec200c45ea853a8ec311c407086130ec20a5c14281e507fa0fac1b98a05129e1f6c1b28bb1034a2f223edcca9034a31123b4c105020e008c3b2c44d08b613b23b0c1cb0eca1d8429947658062404a3b0c719039e3daa38cc51d1791186e02d80228c27038409d8297051a06bc250853b990a063a299cbc5039e019a09dc613052e186c2998471004a0a34101876102762f8c194853b0e32122c30b8fdf1f6a418238ccbf303e631c229dcc3d03e62f7a194c4c520d104ee3b0828d052e080c142861b03ca040409d87370d7a01b480b8764827714cc2388761051a0a5c1018329050a186c0f280e107fa04141f5810706e604ec29d832f00461c648728769039e311419f8c508ed301644a3471987fa0fcc1f583f90e323f6c3ed413b8a6611c43b0828d052e080c19482850c36079407083fd020a0fcc1f583f9020e0dcc29d80230ed2439409d83490fb71f6c634413ba1ca0ff41f983eb07f23f6c09d87db832e3e0a3b4c05b00b2256a3b0c28d052e080c194861b01c211c45e08bb5174e2ec40cb81f30ec11d9e2e885b68ec30c1408281070e322f540118fd900ba1c6a38cc05912bd0ca630d80e108e20a5c082828d020e1c64309820306522ed45d38bb1032e07cc4af87690e7301640114329851a0a5c309820307fa1c64142861b03ca14cc070847107d61d841b9873906ca1d9c19481cf00b627e2194cc3d06522f7c24c806303e642023b3c105020e1f6c011476186621ce66228be918ca073c0f989c48e33116c14282970c360794012844d18a9186e0708471004a0a5c082828d020e04fc0188bd50046184c101876b20d62f8a309c0af01c114ee18280e108e22f046508365015e0c146348297051a080c5f681f30ecd14ce0708105020e14cc65c83050a7604fc01880228a7731b45e280e108e20a5c142828d03ca019c0e78197015e080c5f881f3128e016439c453398da03842388533033a2f1429d84708bc7041408387170e32008a29dc499007e041c08180a920f22fc2299c297051a12460578202868b08dc4a440e181c22e2c1a28b6b06ca2e0a1a2c0e1068a0ff41f58373170e2e0c198834f16350d161828105020e0d1409f8cd2868b009466d8345098a038423c83fd052e0a141f581e518f10d160708b8b08e214545cb413b98da319461e8365039e27e2070c0e1171e2ee42388025052e0a141468479027607945b58b97170614cc1a28b87092206b41028333188243c45b74491972e)) (q (ReplayFast.packedGroup 6 0x464e2a585b2a22b174486350af85d24452745d0af1f6a3a2a89fc291227d464625e81baa1830b9c0bd915f0c161ac42de90b50abe13d486050fda1fa2e5a29dc2eb0ae614ea6f7c2df0bb215cc6f750fd85222ef231ac63521f9460e2409182a31f061c101518d84a2080a8c5c229053946260e08f85230f079c01a918588fa05a2691c5411a45460e01881688d0f070434386ad0c0e18c28c0c47d03d145fe28685aca2fb3ef41fa9002a2f711ec2ae4d8589423612343c2b30bfa1a7c343463185ba18c28bcc2d5174d1a1e5fb86870b5945de17082faa2eb1a3c8b9c6a50bd631028b8c54f08c54446159911117ed45be632916d86120ea229ec0350066090229bc53d088214da65cc4fb197145ae25384fea2d3001c06d5167858244842dd5165a00e45228b1c245006e090a8b0c02f0365457e21082dd023d45761608559081616ea3b0c2dd0ec1456e06b8fbca2b310241bc83f50761455e8a48031048126064c08abf04da26328aac1a11a79454e1c98fbca2a303ac82f514f88fe13aa068c0d1229b0584123513f8b8644fa8a5c14302820812290c5e90a411a8e35185a89d3f42d416e84211d3d4526120912502cd451e7c681669edb3db48445145890213aa8a1c5610b81450611185510a8631b2832c5a320c944fe0ff8258a27b0e4c89dc409075144e622884eaa26f03ac0728022a26b44bc0278202a267108408f4ce78b42339a898c033006a091a897c2090406129c3254767858215343b3468d88121a32896c54d0ba22fa2885c40f0a52136c8854fef88220afc7f7512b85460bd2845c2e921151f9e3f387e90045448e2a9840d224544a621082dd224f3dbc08f50b185d642c2892c241090609127e6c2e91f9932161118c84a24703547ba51218486120472e41db9f6a076a88fc2d305e9447602480f2a23710ac09351198ae6096a31fc63f05e907f616d84f903f9445e2048370a22b10ac0778126a22717ac3584eaf834e3aba888c60321f9443e1fb83e9075518ae2ff862b03b1443602080450405442e2ce8b8b077610b4251819287bf0f7c17d510988aa116c27f50eb857a05748755107801e008406d506184b2157c8305105833a34b2881c4a10379415e1cc856b0a86398a5c7c2dd0842415c85a4b7f971e06a45bf50e985ba43a2880c22304ad43fe7b79088a07b0acc81e4fb99f722fda87ec6a70b5143ee5c081a9172143e602180f2a1ef0a440f250f58c161ac42de4bb9883e0b7482b8bb8a1e708e414e50f197921ab2877c2230ae60962876c04301f143ae01681e4a1d307041018f91011e13d47b68760a1cf057c5ba4c4f808a313a872c2090406129c870c0450c95179e01585e6a19700bc1234f6d9eda42d27e6c0eb1f9932a61778ca8a18f15cc5c55091883a3112845c57901de096a65ec40d197942262108ffea0e7088c8188f770b4241ca4c0c27504d62602092c42d05e20492840c225017e090283ec2a70b5541e62c185cea0eb0a941518870a0e7088c7bb82e70b4631b2837c15303d132a627e84fb195103ee2e8857301f616da834c55102b6091a314d0c7054618a480b41939ef6038a092c193024a3302831c17b04b141862de90579eda047a6e0c1451b8118c685a86310ec140f62d68f8b17ed40de2d181c5053940c615e815f204315441214f259e4a043280bc63b05e940560a981b4a0271a7c2d64ff5820a089433c4ff185663ee40864fef81a202227dccf8b0d1d3ed631585fe9f07013c0c74f49819603440114f259f020bd2751c2cf05a223ca74ec4c503cd19ce15e8291047207920c9c1930ce6012c5b54e8d888e41f2092c1250ce6013c0934e8985220a0c14b80989ccb0a4414182429cc7089c2974e5d8486091401b81669c4f1d3c3a88462941313545044de7844e150c7fb4dc58ae23fc26e0c225004536e62a8858e99530af433c8f87044e118a63cc40918f20ea22c0c581195136460be80a7040d02667c38099053935b61678d6c9b0b012c3254d6d859a28ea673c2270539336e14e8f87038a118a66bc15f03d1334e00c80f8999f0d5c1a680471f75330621682f10b9d32f606a8116997313f42314ca98afa118a650c395075132460e284ce991b13ec2674c8585d20a7263cc3f506e131d626985ac98e3056c0de4c6d88c631940c4825898d3088c61341ed847207b2632c56d0aee118a04ac223012931560a981bc98a30acc7514c498b363fd25e8c34b17a11da601d87688c6f11dc31b432786720c9a350c3350d412f562a98bd4988b0b6c8184c418556043261ec1a11b81309e15e8f48984700ec8444c13855e3a2a2dec4210b792ee616b8bb896f70b045bd4bf78566042a5f9c02b1b212fc601f8de697db067c7f74be98826432a5f1c1b11c4d1a6e029869a97bf0e0c2184bdb81a6045a5eac223206d2f36210869d0d4e3dbc35485ed024242d40fb8fe48b7b0b742de4bc985662f162fe810c97830acc0864bbd82f640f25dcc41d1d192ec621282eb0b952e9e20f811e9747106c2cd84311fea19b427a8f6f2066023c0904b9785ce39925c5c42d05e2172a5bdc54d0b692dde148828102a6079a032c205041201947924b75857a3a741214b71857a054c74e8f4896df139c294456f8ade41ca5b5c2f12041159e23f8682822b00cc08a906f0acd0dee7d4861106f51f6e0218bfc8e73) (ReplayFast.packedGroup 6 0x11f423c84bb13f22ae4577855f0af215cc878905104de267a828c55f0b16162425c847d08f212ec4fc8ab915de15e42b990f120a209bc4cc50518b16162425c847d08f212ec4fc8ab915de157c82850f1953225ac549821f0c0141463009051042e087410f895b12960b0c8c45051883a1804828821f21e2214a55cd23f24a22ae41368984a4a32614111903113d2135476b839f1cb148fe91f826b04ea4942929c69f0e3149462af897b0af215cc4cc8601133d48fe10e821f16ea252a300c2d3083a180488f523b88fa3a3c6f98d289a4309fc14086450d36095a4fcc47908fa12e42c4858b247e27e46904ecb88020ea275fcecb06663afa690d23b1a4248f41398a969a4348ec09b83db07a62d8c2bc826d15cd347e68f83331a4149169229249833234a2922cd3d1aae1a6c1998d6087cf0fd41f383a8a03b10041d48f5b87da10f2693d2451eb527fe69381991a6927e623c858b13f227fc6b78edb817602d41ba4151805606640a88edb0c2e0e8c7efcfdf062927fe2c589f90b1212e423e847913fd05460a88199046e3b6a50bce8f03323b2a4ffc4d52496415450b8a0107a20f5c4ff913d13f9285e1ed83d907a6285c89e8a1c941300ac1d18237203927e623c847d0972162c924813709aa134c50483df07b627e2504c3df1411407680e8314a49348fc23c847d0b164922927c045031d3b5e75281991dad492678181a31d49491e2bc8690a47f12ec23c847d097216242c5923f248e41549245169802645a21efc2b707bd49366ab83331ac2191468c52498b16162425c847d08f212ec91f92472492135492683d724921354926924b129625441e784091d36254a926c955249702140f44f9f9f3e0c52923c137248e134c924cf5b1d4a3c9c6f583331e76191472c524793260f6c4d2524587463c9a921c4d712ad49068138536a47f12ec2c484790b1648ec4d7523d856a486c17d5055871a100c82a843c9d1f3a3c1998e84a4770aec2da508fa1be13a42d1908ea0cf2f04833811ea47331048338ba6a46f08748955235854e087426a8fc9225542e62ee90b8a43b153490e51d38bba474a919c2ef0b9148c624f8324a42712d41a644cf89b6133a8efc4e10aaa16ea8a5c2a52425323616291de97ab0724646439d857e2f52116c22d07390a5e14b802509a20a140f54ba385ba2e8a032d14b00c93f861538fe095e30f6c1eb8af0a35704148d550e788f6439a377c2db0ddd2f361678bcc890b0f441ed83d7164d05860b084849a4b06a40d18d24a227444c7b05213855e484a917c3cf07aa2042916d0671ec148ae20c841b082e24fa914cf8b0cd5489e1688ba6a44b013c81d432b80a20caa7e1cfc30861488e2568462a443350c69f83351a81487e157810ca43b0b042dd521b851209fc121521988320b4c7fd40c38186036a907c13f241d485e20985baa42b0b4c6245213856627d2908c00b044a033c8a44cbd857e32f284fc397213d19ee113867a990b040c64251f3979219ba699cd3323e5483e0a181e6a23f0a9c88f40c9857e3d246e080c8a41b27a418589eea41707440e78da0a41311ec23e8242916f0f5c45b4b0b87ae0f44585520787ae0f445ae4279858209e42dd4d33835206746995205881e0dc28fbc2bf1b820914121813f1e9117be09f91f6823b106c2f7811ca40745e43db407f80fe008a84fc225213d48062408e24a3ff0b4417a51fd8ab6090a8fdc3ab047e0ea266dc2bd19b547e613f85cea3ef05040d951f58bfa304a2bec2eb0afa46c2439c2a505460a9c4394fc39f86047a854c59f044642a28f9cd2b0342350a8f8c0490096440231fc2a70c7e41f2064c11700460f940644cd38022334a318c6a91ede07041738630a2e315048b84f8198263e04895510b85e2442a8c9c40b232518ae03684d70c56304a859c2d305a2250a745c06d09ae3a2a357c2d9174d148629086aea08342cc8208374a3df0acc2fe869f17ee16b403591b6a3db45cc32051eb82922a1a8f4c47908fe163a8f3c4791f293bde0bd8311172d3ab677b824f1d59468e8d18ab2a3cb10341d551e38a2e3be28f0c2f1218e082c07c51df89c615242da51dd846e3812885c1030b3e3e1c88551db829226328ecc40b07512f6e20682c3010e2f6a8a1c1171b76079231ac2d72285073615481cd046e08cc31a51d78af203d28eac2bb05be46628e9c2bb06ed47460fc8eb6a09f00dc0f24b49a09e2d22222c229177904f609e844502e5473e15385ac8a5b12a429651cd85aa0b74574427d837e0aa413e51cb835e16528e4c69f18e94186173817b05ba1084830501389aa0ac480951c79f1a42625a1ca091686135c5114a0989a628225b7c2c516dd022e0aa808aa38b0b1429f85b6a3870b1414e51c19792181a8dfc1e5098a46f624084e8a37715c482551b98ae6173a8dbc4d103d1022e04581e4a36b0b942ec82faa367233442e868785c20adc34351b1845609628d7c17b05ce43a2297c17b05ce3e421cec39d0a5d46b6176845708ba13fc8a551ab8b4208b414e51a988ae117427f51a79ede1aa43185143883a450a8d2c54b0659468e1318ae6a3430ab463a519f98823e2c827519d827e05040da437788160dda8cdd19716ad46662ee82faa32f13e452f5079881e13842a485b28a530bac83c4093881e14a42db84db09c2024a8cac49f08c5)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc232467580ba370a232c465032a06ac0ba80050a0e19d45f6824f17fd19d628e80bb18dd190e252850888cb01740d58295051e096456140058a0e318c2478c2908ca19fc7d4864319363a4c6418001006200148268c0d0742326411f90388c87141c232867f1f5230a432785a307f60a6c1f883e9027e190c64383050c8a14b41a384810906320c6458c93061a3262321c59f17e236f418a81f1049a0ed48298c950cea02bc5f34175835606c40ca867d02ea323c6318465891e12cc2348c8282eb19f432181ab0362065453f8c7308ca32fc816817488db02ec6684175836206ac0ca867d14fe31cc3218465197e126401f813f19c611b40ba86230cae0c541da8ac1094632ac5198ab8958331cc1d28cde9573168c2d083e90b3e16142318ce50b0e45bc67083a300ba1f42519c1b1032a06ac33e8a7f18e6190c2328cbf093200fc23681750c46195c18a83b519c600c42d0828f07d2167c14a83f7088e120c0ad858504ae3054261c0bf215511b60d88ce3035631cc2d1859f03e207d466f84a30a110c3623683a306c60c32232c1b1035631cc2d1829907f60a6c1f8828f07d20fdc09f83051956130c671852d08ca120424183a919ba33841d1904d061a00a41b18bcb19a202ac1a3820317ea07cc52544c3836206ac65582fd060a31cc0ca85a30b420a3c2cf8295027e157c24b824f04b228cc23184650902120c66e8ce10a4e130c66f8ab903e2142255ccc73049e125c023819502e618843338da90ac9130e0fa84c3027928ce639824f05320a3c252820519be07d4519831f18621f6c60a4a7f94fe2a2618285a30b4204fc5448463090e12946408a9d8a2632c2546c51319d12a26240848308ce123c28c8c7688cf14642338cea94ff2a245468a7f187a328a53fca7f0b46167c27f84a3205a32ca548c48d091e31aa546cc6b14fe319a544c51318f630f46584a858c9e141c5f68c7b1bda31aa540c38309a6270a53fc469066a40fa29cc3a308e614e224ac3b7092a159250bc4091ff20ec2504c291231927e627c8c4893a70ac426a89c28d17167c6544115822a127425f46498582101484b462b857a19e481b85028c2f010c82c44438b160cbc30b84430c5606bc75f86451c7518ae197858b249918563158d608887162c22189f91e3a0cbc05d924c8887162c2c48617032a0cbc19989d30c8a05446b08f3f036211cc1d18e8f0c9200ac11b8d870c1e1854283868b0a72110c61180b11ba5274e2c58617065e274c50481b12499274e2c5858913f20ccc79f8f4f13a635c2504c58b066639342c5861713f20e8c2398195141200ac11b8d870c1e185472885070d1635cc29c8db31c86110c6114a098b160cbc24e90a11a5127e6197837d02a2191419e8e4893eb492469e415182a23cd419e8f12912b08dc70f46499de20ccc773462b8666355a0a8c317066e054230bc14b093a306229bc1991d6d0c5624c902882a33c741998f348297045423c858b062a052c79383331e75052e18a81510296045423e84650b12162c747862b066600ac79f8d870a6e0e8c30b84d31fbd18ae789833701763c7218ac49d02a212e48504151829611e423e84650b12162c0a883151ae234a429bc02b074608dc9208d86862b162c6ab414fa04e053a0a8cd6f09aa134c6948d711aae0e8c5cd802b1f3d052e08a84bb08fa12e424e858b0296355c19992451a5215e40cc8d3d1ac2014c325414b88fa162c0a58e8503463b9a0a5c14b062a13542698115097611f425c84650b1212742c583330a6e15e48708a1702a219147174537866611946f9923b14123cfa18ac115097611e423e849d0b163c9c76b8333008a192c79d85791be5052e13a862b022a27e425d847908fa12e42c4814b043608540d189f5148a2dd40f49189151202141328aff15820e042bc80671a4202dc68f414b84ea18ac4fc847908fa16240a589f516ea09cc544414b88fa04544fc862b04ea052c18a8a89029209947358ac1066615e46f98e6c829711f42c48d1d112a052a18ac58908fa486c732824704ea18ac08a89f9097612e4017805f0082011c0218045040644045228ac102de3aac1998ea88297045425d847908ca16242c5814b1dc60ccc0cc8d451dda3ac49238df28297052c0a484d703aa14dc3248315067a3b9a18acef5062a3b7a29bcd3f1a8e0c5618a85e50a6d192632480b71b2d192618a86490d1614dc05b8d9a93a7011c7ee48959a7e0e8c6a3462b822a27e423c847d097216242c590a716f6464c64690790b661014315821f112a274c1ea826f153e0c2c26b8ee293a7087c1378a9d09ae3c0a44ac89504de274a44ac26f07aa275a315c62b13de0f544f9462b843622545428afb113205243154895912a135c5408afd02920e141c88066912b225418583d515f9225674083d523d504564fc84bb08f211f425c85890b162ae45468af7130a429c5bd9193191a16d483c889514fe27a4576814900da135c6f881151b192a3655c84bb08f212e42c4858b151a26748c98c8d20f2265c4a58d2713252a362c58589097211e455c84bb04de2a345bd827513392a3654b9193191a41e454889cf151a349e26b8d26957327e425d847908fa12e42c4858b15722bbc82890f112d609a453950f1a0a212e425d89f915de43c4131897aa1e312e44fc826f15dd41462c585890972) (ReplayFast.packedGroup 6 0x80a233c071000a025c233848301562df2241c071033e02ac5c044679776067c5db43c18342318a1dec3bd08da190c18b8ce90a3632521dec46d0c860ef4286831719ba11b4321831700e206a464943bd88fa168c2ce84e90a1a145464943a5807a3fca038c46d00e2190c2d1859d074a46f465743a588da01c465383a50a2e32aa1d2c47d08da01c465385a30b4204fc2868cb10936123c23143638a32322a126d1bd19a901c600283e907ee09346dd83a908da01c45c68071049a11b4645846d0c860c5c0028dbb006e142414c828706c6334432980b503d50d8e66a8cd908e61234233867f1f520d8c05a8bc686c700a41de43178b4616748de4071800a09346dd846d0c86168c2ce83c106c601c423e84e908fa142400285a30b4204fc6758c931912118c250849b18ee0e94674407186ca0d8c038831716da00144a38b94862f001430b868080e30d8c1b2803708da0c5c1a8848300e2401c340c0b5175d01c61b280051b7600dc038844d02ce02040578bcb175200f43504483806e00140b48481016a2f3a038c29907f6015c8fb8071015e01a21e0c00508da190c392850913260c5c2d185a1027e0d3423e8a7e862b305c28c8c0c849b11b418b8509000a0a1c2ce8295027e443c126848308fa449460e834d1539093618b85a30b420fc41fb824d077e307c1db872d1332484c231424d862a09346028499073e302218ad10f062e168c2d083f107ee265c1e0839f18122ae418a8c150cae1a0461e4ab98b46168424e84630e5616241d18c1c932f1cb44cc8463093a0d32126c5a10b3e0ed4602839f181200fc18d8e990cae09343408585187a127460a446d8a1200142d082870b3a0a5455c846d090636ec887855d16e6455c4cb8c1f0b0e30824cbc31707e20fdc2af83b7077e26642d1859d071613a405b446d88da02ec5c2446d88da0e8c05d8b9c88db0fdc1f483a9157211b418b8509000a265c05d8352957311b405d90fa953b26744cb853512d52a466798dbb1835256e4cf84f912b52a1627c8b24946707d44ad446d817611b205bc299050e02da236ca3308da2e745c2847d062e14242d185a107e20fa41fb813f0abe0ea41df83a3076e2c9c4088a7f896a118a519c0051b762dca33ac5a30b3a13a2321c00507f60fa41b9894706e114263218509007502de05b81ea8c87142405d85f58bea0cf41998cba8beb328c19b8ca68a1314242838cab0a120cbc2fa8c6700a6426c0ba45f582da11940ba450986821422296c00500bd1426002850717220cbc0238cee8a0f04fc23e84c0861b168c2d0830524450016002830d035a2e445c085a30b3e144c8b58b98898716842cf84ab04aa1612232c5a305320a3c2cf84a51b86080c284430d88ca001409f8b9108fa12dc26085a30b420c34231446d9742162c5d2430d97022df42d1859f007611b418644c18b4616841829194891f167c884446d85320a3c27a81f5040a1302232c00521c50ef61b49018861b13fc5cc41718ac230e201dcb8506662e22002c03b000a05c404842ff86820d0c653417182e200ec00281ab032a02ec2d18299051e167c05a80af04060c3432182fe861b0cfc61742ff98ce2efc5f58cb100c61da20b8c005065e05c43228305007606c42d185a1027e164c2418463094a05de1a08175953a320a0b8c03b000a02ec0b88339067e328a0b8ccbb066a329a048c33b0682328a01dc005036200ec65f8cab066211b201dc1b1007630c2030c5a30b3e190a01dc1b1035631cc002832f05320a3c14a864519c60964127803b015e080c51b403b8362323c0d58c7303ea07cc66f867517e900160d8800500c200ec65f4061800a06c40ca81750a0e06ac6398c8f0c9e167c01f849917e236f418a8dab184607c41268091076a414c66f403b800a06c40ca81750a0e06ac6398c8f186216842cf806117ea07cc01d8c2302e23a4c243824d077a338a030c1b1035600146478305032a05d42838c730b460fec14d83f107d204fc33a8cdf092607d40b98061049e14b4671406199be323c240850f19b900160ba8507035606541478295000a29fc33f8fa900c2095c0bb848f17da16841f8859f07ee2f7402082ff18720c3461683c1007e16146d584a318690c362d183fb05360fc41f4813f060a12a42968481090630ac6198c37061a30bc1a38d8885ff0fc41fb855f049e40b41e18173185a07d48468c3482ef06ac612806183560184243848f09862a42030c195035605d400285070b42167c232806117da05dc126809105fe12a41dec3bd0b090bfe32781950a0e36ac0bb824d17da0fec2d083f107d2167c1fb82ff0b0a128c0578bfa85ff0ed417f80af17dd02460ca81750a0e3a4c0578bfe80c311940ca81ab02ea0014327828f052a018463582ff076a17d42488259012112462d18299051e167c25184910a1117d65428ab8812306ac3ed8c0880c306ac232819502ea001453f867f1f5217d4018828f052a04fc5198259098630242528c7b060a010c3ed8fc521ae0464030809b17ca07dc04844c383560c1401885a30b420fa41fb813f08c6120c0ad84c3181128ce18285a307f60a6c1f883e9027e191429683470902120c6338c6f18ee0c3463e446588ca28cc02e8644946706540d58175000a141c56080af14652b060d58c6b007a2ae60578be494672fb401f8bee88cb)) (q (ReplayFast.packedGroup 6 0x1134182845f076a0ccc1e783cb0d42184c3f484e91052134c6ae46138612476222fc113086e116c226830506120ccc22f83cb0d420ea420584e90c26357222fc30502260ccc1a08d5b1abe0c2422f83a907c6110c1df445f82260e8c21b845e8227044c69f43cba45e20741e5881482270c146a6833b1aa2044c342c58d0c29044e1ec81128c271f942698820822710dc089845f87b62052089c613065e113422a83051a9a0cec6a884bf0d0a10dc22d8021001e0c248e986a1075e0ea427481131aa602e406c8cfd0462074c1ed845e8c270cbc1828d4d0676354430a8d3f086e1a14221858d1aaa0edc1ed830506121eec40e821d077e1d4421485e1065a0e42299c4290a6510de182803b0d0a184c1998b83086d190e1a08d5a8c271a14182803b170e10de1838309086d147e20d82d51f8511a63348bde88cf119c28f8439060a184c2348bb508760ccc665461388720c142fa843b06663332234c305060e0c243098151086f10dc21983fe88730c14183830908d20df40a88439086a17d45da83fe8a3f119c28f87250eda053c1c286428f6b486c7f3414f8d0a0c140ca8f0906823cac0d88067060a3c241a08f2b02a216342218f311e6608dc293814e8edb119c342830502a2065419b833306763c540d78ebb007e16342218f191e36149c398ce93049e1884333849488bf116c22a844d08be389c83787888e4b119c1978017001e017c28f84670d0b0c143408d4d066e353a340c33d0666356228fc4670e4a02ec3da851f001e008400e80170fce1cc419785a508b6115422684bf09d2134c2588d688a3f1c943da80bb0d02205423385a508122f24342873106fa0cbc22d8455089a0c1418380b901660de425f84d109d612c4910851f042a087c27a876d20661eea283c50717811ed63408725102a116c22a844d08be2f0430186a70d1e1c6429884d10f6a1e245b886411c4d1ed65e086030d4e1a3c29882b30212008400b800f0612007411880d90762102463a87e68e5b48a4609472b856e46d2392c3db08cd1a0623383d5100519d610b8fe4891f0dac38c446788ce200c236c48f0f9e0c141c7834f00ba1a04236872b026e09d43da448f891e119c4014533860a0c24299446788ce19d439687250f9e19bc2fe869f17ee1c6403584d10f370e2c1ba472d8d021cb433785fd0d3e2fdc1b487188e5b119c33ac431082a19d2386c30506121c3429987148e4b119c8f98431082a0c141848431082e10643f285330fe51a86204916c8d031a8423386810cea1222350c41508ce1224340c46708d2200a33ac3050612105c20c87fd0a662032244d1f3086111a6244843b086e11a2244cf1d194e3294309446788ce0df432186750806122233ac1090042003c24780db05662f0430186a70e3231d428d87e308da37fa321c37d0566008400b800f003a190c3f3864798ea17ae35285eb1781190e22d8455089a117c5e086030d4e1c6432084d10c9a389a309c43508723dea2f9c3d107ae2042233c37d07ae1fdc233852d87061f7a284c3d70fa1141e7c58718891f123c259c5311fe1123e1848eca891b167c2128f7a89130c1c2ab837309a211be035903c88db0e8c7f84469996a32dc2198f7a88cf0c1c18484090752445c1b9853109a201ac88844658e023ffc3cd43c1898a13241044367888e325a18bc24f03ea05ca0a7c4750056053c29c414d9faa0b9c3a6406f856213542d64027839e009c1b3814d201a01ba186c02b062509364c3826b12f905d60d483c0816f321c1db8c9a80e3337428e8c92800b01c40028507190e02dc1be86430a360c5c6614005800a01c405b8cbf061a145c661400582ea0014126830d0b46119c674430d816e0df43218316849b144405b400582ea0c1405b837d0c8600142d182990b420a3c09f8cdd1956251c2408bcb061a118c647836518e6129466f820503ea06744ae41758a1205d41268cab015e2fd405a8c8f08de2f2a1dec0b5177d093628b80b682eb02dc28b8b9080c307c403040b780e209340ba84d1077a02dc65f8465172102de2838b89016e2f8a233c59f0c250ef61de824d0b46167c23384650c262e62233c07101762e221dec3bd049911960188047068e14b21dec50b02eb01c40ba8ca3198600145c492010396251c5e18029077a32fc284831706c22c6c32385f300de02c45f743bd89022e246438509000a0a64147859f06962f445f08c6b198a08140ce895a82eb141c0ba80bb172105d62d1859f0c2605d21b1cfcb08c905d609f817506c60c342408fcb068e2e521b1c36301762e021b1c19f01762df20bac1750a1204fc1b183bd151a12041868a88877b11a42848c95091212ca1b1c509000a19fc7d483631926251c5dd802916360d8418b43638cfe3ea428480050a2633a44a38bd300524134548424d8b461674321824d00e232ec283836319a101c61de846d00e2119c66881a91915119e236864308fa19d423e83bd00e211b42d185a1027e119c23184a118de06746454467800a003c32983bd08da119c0388299050e07ac6458005002e0a64147819d171a31bc05582090e99119e2d1849b0b3e13fa1dec5a30b3e0ef4630846d0c860c5c2338cdd0a36323a233c46d0c860c5c1de800505320a1c2cf848308ce01ac0f5848d0062451a246c5171729120e2d18299051e167c27f8505094e) (ReplayFast.packedGroup 6 0x123222ac2ed1d0d0c162e4800f0a1204e420988030e2a0c143368f6f0a650c16218845506fa0c12284c8030252040c2e4859d0a5a1064284840f1ef610ac2f945c9891a172409486fc8b93200c00781390e2a20241538a8108aa0f5c21387e28a5b0f5c40d4307884a171a182c305069e0c1c218852d016a0dca299cf5f0e0d142629684310cde17f47b086d889e314b421844278716109a246c00f0f6104762148f38801f04b4383848d026e200c09687550e2a10c433686a9001e13c4622880c801f123409b8803001e1ca4819808f023913c6354876f15f61bba246c00f026e200c29681310eda1bf223bc2df1af9119e20c8c4488cb0b6c4fc445b9b924744783444d85c23e4200bc08103c9003e226800f23a61b6a007c131026e200c00780170dd1003e09b88030262113435d800f06fa10644e991d30dc5113609b8803001e11341c5845582261422226c12d026e200c007837d089a17f43378454889b116c22684ed026e200c09886d918821b0c23283d7091911962ee8b7a88ab117c218437185ba2e9a1b4ce7d03460664757415185764662046c2e50b91003e007808d02a20c1405a834e82a3003c1b8808d02261d14035830702621b44157846702161f542fd840f240a3dbc26880251ef6105409691d508c9023618383730e020dd2007c1371006003c3e7800f08aa11340a884bf011a1d940a88369035e35921b4c08d0eca3c5c1b4806708ee06543948f45060a3cb4767803f09e23bcc0fa8dab0c3a18447118da10156081c3b544f183660da6046876502a22f8c6b2415188b61134276808d0e523d147a085131de5023600781371006054415d80170bba45dc8cc82e30a66044c5428762801f0c141a6845b089a13b43a4832f060a0d3c5f18067001e05443ec8f170b1a3d1c72b8ef2801f1d24182834f17c6019c22d844d09da1774007401d83aa073c779400f801e00748538f4b011a0da42788da28fb3116c22684ed02a23d2a3a4c1370a5a200a1b8c13710061d241b84557815a08221b8c3e90b3a116c22684eb0aae0dc23a4c0b30b3a116c22684eb0e9216743ec838b02a12bfe0028c470746316a3ecc37d022616742cf87450faa1f6409b88030832274a3a4c72905320a3c1048ce917f2324c0fb876a89e307543a4437188b6167422684f107d20dc40a88cd490230a644084afb89f21daa3efc0a3215d1bbe85a86ef0b7d1f3e3ef837f0f9d2bde6ba83651bbd2bb6209854b01be045a560c2b51b152a460e88d92904b0b5c62446898d1242d2213c307084d1fb616892368eab04dc3c0470188b6113438084ec82a305443aa84d70fd920760408116902300140f347e585c220723e4d0d11aad1e7e160907e8f1f0abc74545d58baa0aec41247158832106c38a4781802e200a394c3cf1006005c8844701881e13aa299c3cf1006044c3ec87010f920b741c18c48804300840078309220e187c06c44278822204200bc1130a661ca4178842d08b611541828021002e1e0428183bb198217442b9858b01f2049c09480af01660d4421347818e52008400b80a316d604a48f085d10df91dd61538c748e532a443cf845b08aa008400b82eb0ae61dd410585c901ea140c862872904e61e023bac79f0f1e1744299880915da1f9415382ad0ee91f9622f8ac115021f92576c4670db12b06183808308220de41b984d106fa270a3cfc78f0f3e008400b87890a6603d255ccf711fc92a463c7879f8f6209ac3cf478f85ca176441081310f1e1b62546c38b069d1e3e2ec82e505f60aec0108017041603d453f84670f1d0dc6183837d06e214b2544c5d905ca208253fc2e50ae6096c14089978bb2362a4c9d1c90c752056161881492b70bcc09c47e587a21f923d3d1f50cdd1dee7d2810c8e7b0bc410546c38ef61cf460986c28f1f1e9c133878e90533e94620482585ca0bea410c2b505f5207615b82fa902f15342ee8be8902b02047c2481181060dca3fec08319791fde11187948fe71c647c490b48fd306fc1088c508fcf104404181168fa30c248f247c5858e045a3ddc2ef1f211e8e20787668f2b153416082448f13088c17591188edb0c1c27380851f390da678e83691b451d46111873185be095a392c153048d1c3616992348dfb1b6436dc4671011123640b84670db5117e20a84190836105c38643fd85d643ba0b4c1b102d10f3e00b83070612117c2ce8405079e176c32483fd091a0ffc211813702661bf437a82dd0db21ff491c87808dfb209438a86e90f8a1e5416892388deb1bd413886fc8d430b7491c43fd87e60ff421e43cf880a16741838309079d1a167978f4d205a3b42236c405084a174c21e445f8226202423681330db110e60428372886f108c1df44278faa119c36843cf8206109a0a8c4d309aa1d220a7c2e1203d044e089832f08aa11340a8814f079e0cdc21b845f097e16340ca81af0b163c6475d8f1b0a4e00fc39843cf886e053c0a88113065e1154226830508be3c2421c84bf0b1a06c40d7858b1e1e0f3c75c8f11046e093c1c287890f6a1e8a0a7c113065e005c0078333067a10dc0a7805e82a310dc0a846139dd60d0476e4151860a054222fc30508be3c2c1a18f0888bf0cec19b8f14884f109c1ff44378176044a1e7c305201d0f2e199833b1aa1044e1e58113060a0ccc1a086851ab50f2e089843708b6))) (q (q (ReplayFast.packedGroup 6 0x642007c00f23ed11060078cda84f3003c13c43fb801e3702064c00f01910fde0078f4887e3003c8b843e9801e44da049c00f01250ef60079140874b003c65c437b801e1a2a04cc00f01310de60078e8886df003c8394345801e1602032c00f00c90c9e007856e862f003c39c4315801e1a0a186c00f0acd0bfe0078c6c85af003c632428f801e435a0dcc00f1f8105de007902a82eb003c8174171801e408a071c00f01c505b600784628047003c0114169885215c42e340bf806e17e2055c03102d102461278c2480c3001462e823719ed00ee05f9094804f02440138061007605b423580ab1946069c81f867f0c222e14641848b077902ae0d38deb015611ac2d083f10b3a0fdc5c48b9d0c6e40fc118867f1f5218441868bf317360e842ae847f0b0e2e541df8ba109b20edc59740ab834e37ac23580ab198e05c433f8cad0b0e33220b8cc1102e230b2055c1a71bd611ac2d0859d0c6e40fc118867f1f520c341d080ab02ea30742ae847f062905d60b880bb185d02ae235903f0cfe19f43278327074a02ac5d78bad02e302fc017837a815702ac5ee85e717b105b6002816d00ce1474621416d800a02ec5bc403b9f9600ea048c03b004e3f2c048403b804e00ec0b68341170905b601384af000a00ec0dc8175050e0a540b6824312d62e7411b8b7882db009c2578005007606e42cf8175133e0a5414780610b0e09644bd82d70a6205b4135898482db167c4cf859d133a009c03082870bbe266c0b6806f0b4e252c268881082db106434e86a50d5219a42df8511086100ee03080270076001425781b502ea05b42c3817101220d8c0bb41718b3e267c147829504ae25ec1f883f7078605c44cc416d852a009c01d8005095e06d40ba828707d216741fb8243075205b454e8c3682db009c05d82fe8077001425781b502ea0a1c1f4829507ee185c12083ab02da18744b589710122191401d416d8c2e0fdc1f483ab000a0a54143824105320fec2d0859d0aba11fc0f3825f005a120c1bc8951129a252c1858c0e80770a541478259000a0a1c1218aff02da0e8c63e803b19ed05b614a828f04b2319c659803b83321afa013c5c9004e168403086930b1a00142d18299050e17cc01d847903ce2e0405b800516f2130c1a28b9c816f001405b403b8b42168c2f9803b08ae12fa05bc1a316f100ee00785a10b4617cc2c584c108c6128414c828f17c208142ce86930b1a00142d182870b3e00ec0b684e909d607941b780b702e631646798e57196105b614c828f040a001414381e70d76195c220831702d91aee4b589cf04362e022f9c00f0bde17ca349c005050e0a54342c58d0485195e0028c43046e326205bc0b7190d18760028c07046e3072248c47909d5120e002849118862eec0ea8c92804f172414c828f004e187425081af1f0602bc24182088c472cdc4528a99233e2caa30ec061004e0a3c14a861d0b160962310c923107223f48cf891c8c3b003c02185a30b421884311805f096e12ec097861d08c5188e09790488c43168c2d0859d0b3e1884824812d0bc11886007804300be12dc25d85e108c604b430ec01f01e5009e030858b051e0a5412d80270beb12840d790e0804f02bc1fb83f10786001401380bb0006068c0cc8c62804f0fc41fb83c3000a02d405d80031be617d423c80268beb37cc14c8287000a07942d1859d09d6009e2fa83f107f60a64147820307d2167c1fb848302e632543428bfb17a6009c67445f3896e3e9a2e4cc15172200142e481b5008a4674007802f05320fec05780b500d2008c05f8c308b932e4460a86171861069600281a5033e30fa0cbc1a5032e31ca261c00516f207445ca4491800a130c2488c56898707440e78bce893302d40f2449183a62eca18bc4410922074418b8a3318ed12461fb83e90752001461f8aff03ea292a220c3f707d20ea44a589fd15fe0c5e0cb8b7c82e72a1452440b787ee0fc41df80b719160cdc58f416d800a31640e88ce880c32e940308043187501860308c7f1f96003c0a0800518be327c0d18287051e0bec2d182990b420fc41fb8ccd092230ec0b683bf09560e7c12a8463035e165c23f8ce519e2079c65b81d10c6e276c13189e882db33342488c3b000a317c64f81a3098633e41db91cb1331018661d8c9f00c2187431086110cce05b43228cf9092e093c2ca800518be1a4c1da85650882388c05a8bd682db327c03086230cae33340b6831719ea12446f6817289230ccc65b416d82da0fc4147829507ee09641df87db18410c5e0b6849080c3001462f81a300c2333424c8c2302e702bc6004061800a317c0d1864519f2125c127831702e6018467a452d83822e5c173829d177a009402484d10612079a278c00f05ce07041118f771fea041c14b853d004647c48c7448d85220a0c12041d98292076203fc00f00ea01fa03dc00f00f63da222fc45f136a0f444d9445f87ae109e1e689b880432c2c01043cf801e12043414309801e1ce407043058016411a06ac00f0afa32e2010cb0d079a2c42007c0d5001e04a4182830900420eaa089c0a305da3efa06ac00f02520c1420586fc801f14b400783cf0272200c22f848d060a1f4406a83cf1006044c299866d084e09c43bc4427884e13c2299cf6f1ebd14b600783cf02720c143e880d50de91426152877a860b0f3c3c083cf060a) (ReplayFast.packedGroup 6 0x65e0a0813f032e323c621819b18c5065e0a0813f034a065c629413b8286051409d82bb053a0fac01284d1217104ee09d874a841316fc286843083a7050409f8610827708240e9813a853f135426b87ea8277050c00a814502760a720e9c2f904120a7c05a81d28b5313543d241d3827e074c5488d9d03a704fc0ea81d31cf108e611c81d503a639da11ccd8f03a2366a104c239056a17bc10486d084730bec0a1814505f208e414e429f804a0a7c7c342b98146080a14fc2b5053e0826139812d041209b43b8429f8db21b4415c82b5053e117422782f9233a1b8c29883ab097a13ac37a85a90dbe1bbc36645a9a33a12f437491730b511bf68b987188dc7467422e844f075612f427586e30deb1e1c3bb86ef81760e147a546e9904e0f6c3e946e3801a007c09f80d90db7386c11b8df08db3050409f81b30da30ae435b82b50e3e04b409b86eb0e5e310420d85fb1ede3ffc10487208d7705040a28f788413050400a801f028a0b7c1048141028a1cc233fc5d70e79157616882d30e2111860a0814505d203bc2bc8260875704cc09b86bb026604dc0978461003e003406c86370aba09c43de87b30df22f0420085fb1ede0eac2eb8ff10f8214c416e8f7524721eda1d5c3ab0cfe1edc2458ba705ba1f021d5c40107260eaa2aec6370f061dcc378878b08022f042fd8f6f244e1e142598f7488c318dc23085d70d7615743b986f10f161e44361c2d10d7f1084833455da33e078a230c01f001a03643be863708c214d40f14461889e118431b83a10aba387a35dc6bb0d81193e6848d070662342a31bc1330c6e003400f80d90c9e1afc09b82710f651afe1ec83cd0bb61afc1c787ca8d7f101421e84230ff1193e2ed84050c9d1aee13886c88c9f152c1d6864f1eb51a4e1c4843c8cff480c3cb46378c6e04cc0a081450d0615e412c908b0cfe1bc2341c77107f20aec2bf467f8bb604cc13f82cb0d0617ec7b7867f091644cc3c846378c6e1e0c1e687848d071b042ce8143028a08e414e8f610ee60b7c33fc3f90ee119ce5e286068c6f003400f90cf01b218da327c5db080a117422785b31f8e0e3427646378a960eba307c42923750fe600f837b002a0fe4079812d0aff099c135877287f3007c006837b01b208e40a08143028a301414e82cb04ce09ac3b982e105c60b943ad86f10f2210848448ddb0c16093c3588ddd03ea170211cc01f002a040c11c80f3001a04041bd80d9180508e614681030282005400f814504710dee006801f028a04fc12182410aa6036a18bc4d50f150a4e20d842116ad08e612b8209a3ae09620f1c78b04e21ef208ec27f04ad021e2bf81e080ef0b9c0e0820902020b0c14e82290456160403b80870045019624f9092809b05ec7f3404b820a041c0118b9321b100d617082b505f6070408e803507f20a4c1f98297048209140a983170b1a4434026858716fe04dc0568203009e0f244d583d1135900d602580850c1e0b840e081e31eca057c0258ff5006a01941bd84f504723ddc096863707062b244928f6d168118de0e0860f00960b8415a8f871fea02d405680b902ee080c0278d14889b106c54041e380960b840e082b519ce04740f1824708fe02b41fdc209062a080a11cc2e1056a0bec2ee804b05c2183c33c82b51f0e3fd40e082391eca2ddc0af803500ca0fec5f080b5017205dc026834e87f70704025860f05c23fd415a8f8707f602d405c8177009a0d421fdc04b015a04b417081c10c1e3ddc33c804b04722ddc7b2815f1fea00d4032837b026e080c897804500a604c405c844d07f626fc8d989bc889b2ccc59a89210d0e228a1fdd2210352358c6ad83311aa108e60258085023a012c0f1824708fe0b8427480ad0781012e3078f7705c219e40e082b51efe07940ae804b07f60274897404b856a07041708ce7009602842c0404ba066012c226411d8382183c15a82e1023a19cc14b829c809b01340298202823b0b840e0811d1eca0ad43078239053a08fc1f583f900663fd408783a901b5047605c860f09a200947bb81e300660b840878ff5038218dc22384e308f202b4101867f0c964384348804f06a619f409b812d01b61a044648683023a193a340c6810d170f2c6a6468393360f444cc467f8c6e11e405a8c548cfb34946a181a71a39193e4cf899d0d0e214a31bc2e10c1e134401281c1056a339c0198ff500ca13140b880ad029d183e15a8295000a090c2a9860e8c2306d41b487168c1f0b8415a82fb026e04c43078295000a090c2d182990b3a16342c3861110222eac0f24611852a001412082430b460a642ce914f0c22120c29e905d016a02b406d8d7d037a004c89746118a6216743088ff114460f5c50c461190da0f5c438460f852a001481045f9844613c42d0800510220c3412145f3859e083c7c045eb8bfa3d822f3c4a5071e3f62267c1c9099d17261cd80e7078515ee2bf857b02d9171e1538fc905e90226163841301a602222c0c1c10b01169e0e08fbf0b03080c7c283cf03c9078621485c683bf077c0f0829c8adf361c293860f20e215922b3ce41049e38c2229c5b707c60fac2e58f87064d0c4e014831285ff11441118453088e0bfa26cd20106e9130e2f5864089830b148e28c8d1f5613740b640e389463eac26280e2891715cc5d8446b898a12940b64463854e087c8ff41918846)) (q (ReplayFast.packedGroup 6 0x115c0a08143028a04fc0d281e3056e483c0f284d1004a118410c83170a020b7c17b83f9015a04ee09d8dd903e63b621fcc2b7028604fc3ae801707f111860a181450b3e0b9414e4219856e11820f1c55d028604fc0f1920f1eca0b141618219027e07a4035920f05861b2416287bd17ee180c35381431eca01c43478531233e1ecc006801f01b20eba0f1c1a50aba050c09f87ad03c609fc0f280b5042e087c2f7871a83c713440128143028a078c18bc59d2385078e09f8143002e118415e827100e106960d2855d0282050c09f81e3056e0b8e2d4814e83c704fc0a1801703c61b2417187bd062e14b430187ab0d4e02148db871885c70b8c09c452d85660c5c30186a718e90c5e0a1813f17ee31040358f7d0ee506962ae813f0286005c0d282750c6d069609f8143002e0bcc006801f028a46742f7805d004e0c5c0d280d90a5a1aec16282210b120eba31bc271062e1c7a308c2ef053916a605681e4802f0b0c00b455d80361c5c03082750e8114863b081f72169118622e844f028604fc0f28bab241d0dee1528f2485c719241d542cb89f22e3a12bc521216901c60388772843309c4038c07104321e1c12b8f610bf63dbc16583d10f090b2e2308f5f0de1095e17981a48443088413883d70f0508860388219104e1e1c8cf881280e3201410c822107560dec13f82bd05960bcc1d585d700e216a412b82cd0aba11843d442cb85e6108c10582cb00e216a2165c2cb08060e3421e42cb8fde1cb43ab42578b520b8a11ec5d70415088612b85d7084a42c409782cb07560dec15e823d05e648d411042cb84ae175c12b848b04d61e9212bc25707560dec15e8219003609d409782cb0dd501c60a0814300e246a410245a9a23e15fe5e4863a84af0eac1bd827f0282005400f814504d6095c3d442e3a46a0b8c0a2813f07d712cc12142cb88420b4c15282ca85c70af43ab42cb8ce6047a12bc257025e03d210cc6e105c60eac1658219062f0af41bd42e38dc20a9c0a186df05c6085c10f82190d7a1adc0f186b308362a0436980851efe0c5a171c2e3062f09c436042e38dc20b2e0a0814504d60dec362827f04b20ff42af85790dca180436e42198d72086400d86b6853f16348ce427d8bfa3102132c41b1ffd08f616882cd0ded08e6211843c83c705040a182ed0571048620c85be8123104c3e2401b8bde01840a08143003601c40578203040e0bbc8d4401ba33a12f4048858d0b1617bc0a08015003e02ec00d81e301e604840978ead04720e143e5423980c209ac3dc41e3a33a02442c584bd0b1a17bc05d8141028a04fc12c921b0756078c3e583850ffd078e09f8067047a3bd2090c015003e03cc3cc812f07b61e8200dc0610282003400a8145027e006c12e85670e7e069400782430d8a0b0426187a48123467425e85ef00c205040a1813f015e0244090807104062e5c90d81a4824346742f784bd012202bc05d806108ba113c0a0800d003e051409f812109d613b45f4840f0b6e1e7c13f81a501b209642bc800323ba1df20d2c57f03c504868ce85ef097a024405780bb016a01842c8812108861d0a090c5ef032a051409f8375024208e414f8b7b0c6e2fa40d281392116000c11ec2370ef9048677f8e731dc63bcc19e8dea812302bc05d80b500c211742278141028605142c4812101220dec2a6823d04fe13ac101825906ea01c4110829f1c0108863a0826b0e7d0246298801501c201840a08145075604e45c591ad00e202442ce822104fe09640d2c6830afe0692110c45d08ae46b4280801f001a03640a18145053a0ba41fc875d0f5213e4701409188ba115c8d6850100c201c422784eb0592088439b80910ead088600a80e102860514241857f053a0ba40f14121815e02ec05a80610282050c00a801f028a04cc094812104fe0afc101825900e203cc2b381e38ee2069613887968243018422e844f034a088427581e306ea0482110c00d003e2bb20f1c06108ba113c2758375053e1bd40f182ad04e21ee437c844d0f550696030845d089e15342758375024206943dc87bd0df21eac20d81d385622a020d2c29f0337087478141218e821bb43a9874f0e8e0a9c226407180e21cdc10e875e80e3084410b874080c3018416f827f00e204c41fc407180c209fc0388145027e0b7c39f824305c21d7417287a908ba115c227854d0241065e0a0813f0a6e39e2090c5010b5213ac77e40b7856213541c289c28123074c27c8f070b1a3c12038c06105c601c437882e305be099c37b407180e20184172879105be099c3d4407180c201c4170819680e304842fe806105be02dc09885fd00c20b2c0388091243e1b0205bc0b70ee104860a0806108421ab416586070242023c16585bf05ee04ea0cbc75b05be0b84133875c827713d422d81f703ea371a05bc13118821b12048c22101fe166c13e8607211101c603082df05ca0b8c3ab873b0dda1cfc35c8c4121fe17ea030c19b075604ec143859d0b3e117422782fb09d601840cb919d03a61ccc39a872f0832135403889d280c31174227859d09d6009c0a0800d028a16342c584bd04b206942418265016e1c7c390861d00c200ec04842658b3a195c18b8c92816f02d405b41a58e761c5c132873e833704ec1438145027e066c34282fa8337467409d8197050e16740a2813f0e6604c412184b30d6d) (ReplayFast.packedGroup 6 0x1bca290c5eb0c751186111908a889f3fc42988c7907ce1344237900287e314c42d684d118f104d623083f1026a0e3c236844e88c304d423084f1871e11b2230c2d1071e0fc409a840508c22e9c4118423092b176c21e446187e204cc91686e6880f17b43f643f188420b742cd8494826b0e3c23084f107e2201c09a8401087a109420a8599092a0b442274135826a1fec2cc80ff06060c0420f83cd1032198c24a85fb05aa122c29041358b32101c09a843d082a10943e1853585a21252278c42105ba201c2cc849488c30fc4211843d080e201c2cc80ff06060c04278845d0cc60f842fd860d22be1182290cbc10d8d13c61f8852507f212763d7826b0f39125607f830306020f84306811e87e3201c2eb845d026e175c24a849d02661b9c16880ff07e1130602e8f98893b125409986ca892b166407f848786060c0433185fb178111ce2cc80ff06060c0433185fb08c111ae201869288c32f04373445d8842202a227c1370f851036269871887ef134c24743f18b320c0c18083e10cca3f842f686b1223e143c2df43e9884a175c21e43a5856a409207dc2c10a9a03ea06fc10f209e037a1bcc2e702f608141489060868b2d845b488bf233e2ad2193cf6f0d521482189c301060618ca0bcc2b31385044626d801e803b482c00e40b183323a4a020c4b702a63d941bc8b75038a150c00f402980520c4c1d284b5096e1274250849b093e02c46fa82151bfa068c68183b7008233bc6f240b180520e9424e80b1033a381a020c0410086081c1e28a4c81630c4c2c683a50936121c0ce824f007e0edc82d86550cb2199c31284950ac605e429384f91e0900a6189858d074a12d425b849d0942121c014803f01620674127832704ba185c1a28d46816300a41d284b5096e1274250819d1a92185c12e8567064d00a625a84b7093a12840148d3b0c2e38e2014c3130b1a0e9425a84b7093a128424d849f090e00a430b825d064e159c10a8e370a2a0edc0588e34805334dc69c8d2b076e068c2878d1b1a6a251c8828cfb005209b408840b18c2e0f14058820714990ef601b91848627127c25083a5077a16341d284b7093a128424d849f07d206747638ec51d92068c293850f1cc23b0c055894704623ae46ca8473074614e42f2831287d3163425a84b7093a128424f8eab1dde06641278e6d064e02ac5f1825d04460af430b8244877b35040ce8d2e841318f433486390d520b4c20c82090b8d0eae0518206811b176404643078bae0c1a1d2c4b7096a26521b7c4d30b8d0d161db869520b50c9e25a8ac2835706ac35b400d801a1032052c00d01490bfe006868485af00342d3429f801a1182147c00d08d5038e00680e284f300342604221801a0bfa10cc00d09e101ee006807a80ff003403f40d5801a03520efc00d04f1032600680c8839700341fb41b9801a0fc20cbc00d07d1024e0068092832700341de4177801a0e920b6c00d06dd05160068344828700340c94141801a0c9a09fc00d05ad01c6006828e80c300340dc4023801a05da00fc00d02d9006e0068022802b077c0b3400d839601c40a08145001a09640cb80610bba0862006c141003604fc1b480710b1a072c00a801f04fe486c1d58221032e0ba4175825d01ea04e40a1813f002e0eac0a0801b06d201c42c6845d089e003400f85e10d7613b43f3913d01bd088617b80708397050400d813f06d2162c038c01b028204fc038819d034639a20d2c19d0346346a0cbc01b04ea09b43cb4071832e006e36981a50e4e006c0068143003e072c7bf80d91c121c9c0a1801b03963dfc36986cd027e07941628071001a007c06c81a5053e0ebc1108e050f7a14d43d941cb83961c9a366c727028204fc5cf86cc8da71c9c00d8143027e005a0e5c141027e2e7a0d2c7270036072c0d246d18ae23302366c143027e421403046c98a9644f20fec1bf03f90fce14683f30b991b163e48d668b770b3491a444583323b4a206c3f1081a06e47ba4253881e16ea053c5db2149029605380a500460fa422241b5837600c40da425184a6094414e46c1845242ea115c56d0456096a35ec5311f71110e2c884430b2d1aee16392168d73002c00380f88d6f00c462545f985a248d22d3c10502ee0a5a03bc2e721b2070410181870b4e1acc03b8297053a3efc2fc8b97056e2624138896e83c7105c4d5407785ce43640e08203030e169c3598177020a0a7415b808500d601dc7df85f90d0a2e5c35b81e30d6e1ae426986568d731adc81e827110991ade4c7898710a2134c81e46b385ce16842cf8fbf0b4607041018f8d02e1169e1738281045208ac0bb85a68d0b0b9c0e08203030e1674162868502ee04148c54685858a167417381c1052e3fac2d345f9857a17e22e5c4290ae2174417785ca8d070a9c3038f6f0d3e18e433691cf05ea146c2184673a45a3d7a32bc27112d9007600e8d988c6f0bac89f452d841e14b20efc00503bd02fe00280be8c530a245044239880208e22e4c42b0b9117be16f8fe68b53100474d403b806600ea2bdc40f23bd0a6614582988917175c24540ab88fa02aa143c28710210d1e26f8c9083ab0d1c84e41cd83aa07320c9c59d032515761619142877b0b9c1de452d859e18a21bcc47921cd0a6614c837888c310a42bd85ca88af17441bb43f985ca176410541e384e225da0d2c55d08ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38e07183d714b603bc387c26b146d038e36884f50a42038c4594521854a1484167821705e91b5609486d48e170b3c107912a8e13119450946d58d4a1c0436a870910ee298c284c4190a1210c2384c70908ca22d2384c21706f51c1e230826b11251c06094870115f21c1644b8b070c8f0acc323470385e201f403980ad00e11c0651f86a508ca2c2237fcabb04ce2a0a37dc3d7160118ce82b8551003d03be07785830c651be6018802f091a43aa37bc2b315011bbe3778d4a8a030e14232445b8116140a09dc13b08b505d60ba81e482af131424d85008117071474e40798382022c0e0815702fa05dc8d580788d9f11e48c0435d86ba01a2360d06b0d8114a621485288d831b3c281444581d21b020d3d18703d5068622281a1034e39a2222c4451d411bd60e082b71eae3e6a30cd0570d7517de22385f6820b041430c46f39cf607a2378c1531cca3dfa1dcc3b9206a0f12377c19d1a791bb61f284e51e020efa375c1eb09020792295c52b22f519461f884de81e3061c07886508dd30d046a746e78726187a372c38308c91b862a686e10f291b8e111857905ce35f412286e1a2c6401a36fd049200d1b762db8b7a8db30e4c1df805120951b5e26f8cd68dab0b4c1678a6283bf103c0ef46d3896644f21bbc4290ba242c20f7c6a5058a0e4c0f783768a6b0e4c29a46b58aea1ad2352c5d10e7907be2f081ef23b101e6352807900351b3e0e281ea8c23167c0e086108b8b167c2e29037053a0704281426181e203a400d4097812e09822f8ce6503c913961f285f083db0a440f642618446098226fc4e509be007a352c6a500351b368aa8d6a865b153419646cb8b0e0912363c00521e51aee25a84b9003d1ade1ed83d716551ad61c981b922751a960ba90008d2b0a9c90c468586420d3a335c1e503d211e473a466582a63dfc0f485af1cc9030608081c101be030418b466387ae2d7a32cc26b04e229e232ac2c506ed0c0618082028c1f050491945cd8452006a2dfc5d1191a0eec5c585698ad205da0f0c39703c116de27184dd003d16ce2a68c68822b164422181150b2d16ae20d892c8b4f10c47d1866a8b370e2463c456384d627822aac2d3059a2b921f8c5a11fd504f616883f0810f021c09e45398386065a286cfff111d127616a9066891f100c1c483e8890f09d4138897288e73fd47bb80f888bb0ab454043f1859a24321f0c3f10b550e66894866c86d711dc91285ee86270b4c10b8f6318890c0606283008413085c10486748607085c1678ffa8603013c07c429f856605e490c828f8a1e4852142cbc9023107860668fbc8287082488f41358f4e2f7a08cc60722bd038e15382170b71021e286880b010e19543fa4087810e14e430780ef01c61272043c0870e0903f61cc801e81c7021c0968704810f038c2cc8087100d038e18980fd08ba106c180830307c2180c0718087090e3d841e8847281c7021c22e841b0a1a20ac2cc8486810f14e424783930816046409a842906d6437c14285b70a8a038c0f080870285038e071828f077d0a16214827f050a173486e829e86d710a41c9840b0b3a16cc7d5855504fe0a1414f90db0b9904d608c83130a1a123c18e87930556474c1bb87c3058a0b44792821d0eb104661b582f302320c4c084813502710dae286836a891f04641898109026a04e4286848f08b914e629c845c8a1b143418986590c0609dc086450d86060c0422e831321aa1ab420c85bf0b3603f433783d10cc610c433286a50a1a1c642b185a723a6207a2b1c31308ba19643018c4107ae1a142b187f50aa61dfa349c55322791a1622e841906260c0c18090d50ccf19bc5ef46638f5e0c4c32c86031ec11966189845d01fa0c0c180859b08320f822b5c5750ad6007a32ac3d708b9121e18980fd090d0fce1b3906a87330e6473141438b3e17341f9827f02860ffc2638faa8c670e4c21683c28c2f134c10b85c686270c4c22e460d858620722f5c38b200501c62158071024d14d6205853486271b5c18983d70fe9169e1eb83d1101d14e61e887fa86270c4c29c83d123a61fec89185a68bcb0e2c2e9c3e706e5169e2d387ae8a7314e41e8881e8a73448c3c6813104e21efa247c3d707a220641fc880e8627123c18983d707a204a438987090e16448c1fc85388627166407f841b0626181c7af81310f5d123e1e887fb07ae123a29cc6f304e21bea247c12902621ebc20c848f0e12448c29c45a784e21dfa2b1c7dd227a1fd2239c81f07f21efa22ec13510010dae2ee85d10f85026e04f809b003504d609a81370f5d0bf61119060826b0bf40998563025e0dac22e83e9026a1fc222ec2fd0b4d0dae1c6836a826b0e340998563025e04d43eb871307b20f4c40c88230472176c415845d08e5158e09785630e09169e09a840108061f1c1ec87e08ac7108424745358a960ea21fbc5db16dd0dae17e836b0e050bf609982fd06c20daa17ec12f05fa04cc35a42fd826a0fdc17e812f0ac50fde1c0812f0dfd0bf617e830107ed0dae1b585a7100e174c2ed831d0bca117429a45e58b3609c43c945d388da174c17e85ad8176355a2d3c1350f9a0f643fa448f8b3614d21b5c2a7026a0bf4180848f0d9e1b5463a84d307020daa247c135091e134c3ee448f8f9a1f7417e83010702123a2b1c5630e1d04d609a812f0e09158e324853984e2) (ReplayFast.packedGroup 6 0x17fa22ec0e3018207bc094812d083210c433785fd08ba304c44b445d825a27b20f7c2ed0146446c07680e7025204b485781c11f7e008c89784f51efe0e0c857842f08ba227c5458c4107ae180c58786a703de15d22d3cad70e5a2232291c26b07ae2b7a1bfc26b13cd0a8690a837d06fe02f402e82a088bb10644128431111620a4538427b84d6219a0edc2a31f0209ec0ed40d385ce4092060c0d30182117410941798586070404086ea81df070400b40c188ba1b1c07180c101de169c6e284f507061a54891837712620a9c2dc821d0e222362077c0c102f203ba060c45d0d8e038c33786710cee1a7c2f485ed01a60e0c3ba82750af224c406083770e2a48dc26b821d05a6148c46884f521851c56461804d0e291c6e02691668e2b09c446a40d388ba05e448840cd81a60334299c09d0142006a22ec41b17be117420d86c701c619b433b8f6f0bda3ffc29987ed04e209d44ee841b0cda3dbc7ff81c1010229dc7bf897e8a6711740bc841b0cda3dbc7ff8aba88bb106c5ef845d0a6619b222ec41b17be11740bc837707322c2218bc17b00ba4642060c317058e1674173810101023ddc0608090862f0b9c08081c105fe0c5c5ed85cd813a02842e6445d8d8e05e437d841b22461172388c2c3038202045ed80171f0a1bac7a884e9098a14ba22ecb0708ba2a0a37bc2e702020b0c0e08081102a0fc437583fa8d8f05e485645a78e422f7a077c0ef17bd15d644b840d160d113615382a5108907b6166923683a707b444f417982620fe40bc80e3089a074c4a291d307ae24e20e9c44d05c21b1c20c82e103a617744108bdf0cde17f438d41d383a62f7c01a866f04fa241a226c3f9089a169c20d82e10dee17748ea88210aea2f7a37bc13517be289c33780350bfa310455b46dd87322f7a226d12908361132363c1511089169e46091d3116d163e1eb88ac83a704d4470417981c60fe40bc81d3108e10641c18a8113a61b1c01a882e83a70fe420d858f089a44a40e988748b1f106c1fc82e1038200d42c7845d1111163e20d91a7089b19b45ef417987f21694396844d0b1e238c20c83830b4e05e22c7c44d07f2169401a86f708321c548b98908889b0acc22645758cda19bc7b785fd1ffe310453e43c98f3e0f8c1f290570a9a474c15d86dd104215d4144858f0dc2127c1e441db982601b40ed465b80b206da13bc711167d038e32d827701c61c9e1fc8b408cb709dc32d8a548e23474c59c465b84ee038c165812d1249104e1eb8b3884ef0e0c13b436d8cb60db213bc2770826038c09688ec84ef038c09880e307f2104c13b812d0e2210c4390c41912651c46337869f08ca1c42209c413083610c433780e30d3e09dc530840d026221da209c41b086219b47b784128e3f0f6c474471b91fe310441e4715928a468448446c785661b1a388c847081a2512384c04f01e51c062538f828dab156c06b914c8d8f0ab441945c580b202f22d3c4d309ae238213bc3830b8a038c2d381310d8e119413b88ec8d8f474c2f2c3d7169909de13b88768b8b0fe407145a7825a038a240c4090bc900562408014847708ec36341fd842207f21d2c2df0749116e0e08b96809b0b9c026422185ce0882229c5d108a507362cc81cc80970a340254219857a0862150c27104d629ca071c2a101c6169c22d8a55124a2cfc20d82cf0d063d7a150c0e30b4e116c52a8925083617141bb8b4106260a8c1508275140a2a6c2d989a08b4f038c2d3845a8da309ac53a45f384d62b2a2d3ca55059e085c1bd8129114d142615284190625038e1c180e288b7038c1c18af883db304c4fb40e381c607b422d85f30daa142436888eb11ee23d420c84310b4e19bc469869f0102473c13884d111ca09d483788c48a131b4447b850910611b562f9845b0daa1c041388a2c8e030b4420d84310cda3dbc7ff86770bda1c0491b89c48e0328dc2d9827512bd1b5622d80e311d917ce51f845b88ca1b5422d81ed01c60b3c2f982cf128a185c49446d588ca116c07181ed0daa106c218866d1ede19dc2f6827104ea1c2c7ff8aa90e1226c42d98ad88dab119449945c584d62b220f6c1ed0b8a1b4616885f388363f0a2e2c0e3124a038c47681ed01c617142f9469587ae24aa2f9c217059e0dbc49845c583da038c1bb821384d6242a0f6c0e303da116c51e88e7083610c43368f6f083629141098a8088b7038c07784310cda3dbc488841385b2047a13bc41b086219bc2fe866d1ede0434109c277023d07b61bb81ec8307054c7f3818308b507b607180ef086219b47b78abb1ffe42b4209876704ce23ea077c41b1221038e36a870101c603bc0f6827104d628ac2308a3483db2d0459f86950832084c107843113422814337869f239e41f413884d10a622dc454d40ef81c61c040f6826b146a03bc1eb8a5683db038c36a8701059e07b4215ca05246a2cfa0f6c0e30e021c0c215810304e20f5c54d8b39057a0e4c2b8873d0da2154c1df84a50b8a41ac0f683ae81c71c0436a812901c512261358a2881c7038c24487110be622cc45a886b041e1a522f9c5f30e111226071871514c6298443b841909111c5638a88b3116a1a5420c82130862215c337869f239e41f413884d10a622dc4440471584e21c548f9843108322aa4230871784d62b6238acaa708c21c4e1358ad68e232714530872d10ed)) (q (ReplayFast.packedGroup 6 0x2332307c0fb12b507f60fe8b568a7f22fc29f841d117117fe2a68223027e1c6a29fc8bf062621f2267c11f1ede18e491b4451883e2d3a049c2ef0ba241e42288093050214fc0bb84cf003d14fe2e8853f1fed114622884fd0c1d03ee07d8a0e83bf13840ef45cf941e173c07dc129125e03ec85992370c723dbc149811e81f703ec2f9c26b15a914e629c889081f703ec2f4c2711549173e06088b08b970a442dfc22707f516e62d791208b5713e410b8f068b4f0bac8dc43eb85d63f9c6be87010b9d057e0af83ea8aeb087c10b89628a73278c3c78a3a8a6b13e4344452381ee390a286c2e702f604fc8d843ad88020eb2259c4b30de10c9e16985fb0bfa0c9c80b44739f2e081a234c357093e0d3a124c47d0491117608082c30c21105e2eb90c8860f15c41834413843e0bd21e3c57319820ff4253822302060bac2cf862a826b0f4409a806d16750e0e205855922cd0db61598bc1054310642fd85fd0c061aa433786a7216a45fc21841f1838e006a0a2cfed07fa1c043c4413d856e362a08bc1cb022d025615e810305d2088c8029163048640dc818823b027e025209ac06d028a04d4094836c826b0514094806d026a104c0a281f107a20f1c336866f1ede1a7c3ba8417054217445f4853f0a9205dc7f6813d246e0e0a20bca1f0fda24f21c1cf5f11b90a8613882a1225a27543858a2e8543287c3858a6a83e305140948145082604d403681f1225a0a821b6c63d0cd20f1c20b8bde83e30f4404082c30b562f7c336866f1ede1a7c0f883831f0a13448e7836c87071dd453541f183e211a21b6cf5f1279051609a81450706104c036836d222a0f442864383828a104c09a806d070644541e8826b15a50e0e33983d1125905160a2806d07a2117217fc27512ad0516036813508260bfc1e8814486070bc41808b6a828b051423982f10b7e114c1388a2e828b0514178911508a619620a2c3830b562f7c1818145054a03ec286c26b111d11ce457867312590bfe209813500da0f4417f436d88260bcc85642ff8b3e0db408182f108d207040518b6b0406013c2398b5105fe3e2c3ba446996a22974167861686db16ac1b6893d0ce622ea209c06d073a104c544813488bb28345a8872d115d114e15e859f0ba215345bd8c8d09ba114a209c06d08260e72215c2671575104e03683d1026204b40a283c78b562f7a0a2c66f0bfa0bfa04bc1530b3e0af464281c305d6088c081903702be05740a281971982025c5b5439d87a22c0a1bfc2b7132d0bfe4578c411545098e04081531efe12340e181cb00aa0604805413580da04d410cc3d116a504d61e88219026a01b4131841908260b4c91b856284c704d4036826305fe18f433483c685ff0bfc09a82d300da0f5c91b839d1429098e20c841305a6098c7b0923710dd098e20c85fd0ccd086617f813500da08641e88419085e0dfc0948081197a0f1c3368f6f0d5209d4233826303823dfc22f441388d218f21bfc41907062f7c90a84650cda13d41bf8f6f0226104c2868840882719cc135890c86ff09ac51c421986fe0bfc09a806d07a208621e3c41917bd08662ce86e504ea16cc10c896086ff04d403683d106fd025629c809487331aa4233437f88322d441b6c2a715010bfe09a806d05430f441388aa2853711dc2f78305009e40ec8a4413580da04d4150813105350a86150813500da04a41e882fe83b3086c0ec42ff88321b7448a42a1826204d2131ca391ffe23c209ac06d026a098c14dc3d11629098e036812d07a248ac49f88bd17be19b43378f6f0d3e3ffc2068ae523aa2d9a09ac06d085e098c09c83d10832226c1c18bdf08ca04d43378a4113e21a7c17680a3081a3efc58984f505fe209455e426387a204b420c82630dba2102131c12d08320a6c5ef81350cde0e6446e85fd006a098a14dc41907062f7c232866d225223c2131cc41120507be851825c83a7015c05e40e382da0a6c10c406d80da07bc0e980e30542098c1eb85f284c7448c13142a181a209c454d40f184ea195a068c57905ce040415f82210446415c1e380f120ca007c0748193224a034400d8243038e08ea0f7c0e303de028c85781d300da0a841bf85cb06d90dfe05190af06fe10ac1668ac886ff0bb4051911b01da039c85781c1004644bc7bf82638da2098c56442a183a607bc07182ed0146446c07680e7215e01b413882a106fe14d4209437f85a610aa0e9c1d300da2be21b6c26b159d0a860e08023225e3dfc368427784fa1ab20f7c1d32159076e2ee879e83a704b40368727026201b4492841901c601b445381d303b6104c56483a11ffe09dc0f6c607171e0acc34f917e83b7475459f91290d0e1a743208a0483a710642188ba30cde28142fe921e8183135c10e81da80db01b406080e3014642bc09481d30d4a07b413585a713b907b60518b6b01da04a485782ed03821c0c8978f7f04d62b5c4468a7722e61dd20e9c0c1025204b403686a50e0906f60ac81bc80db0e0c07180c100da074c09480a3215e07bc0f685350a4507b61bf81ed112616ec46041ed98261cb42fe8aeb0c7607b20f7c0a3025242bc20c82d3086219bc33b85fd0bda3d84135923710cd074e17680a3223603b407390af03823efc011912f09ea3dfc15080a3215e1c5a036c38301c603040f78129025a117444f89f703a6135c09a806d06da) (ReplayFast.packedGroup 6 0x28c1a88b6b0b9204a4176913505060584148858d22c645920b0c23100520bb4051835116d644d414181290b92185c5ea8b6b05da415c6e280ed01ce13f40bb81f10c6605822dfc4b51d0612841064351846200a4217812d0bc2103c2df85d105da487427080a30b960b042e483510b7108b62c584b7045a007a1a8c485071612f402e83508b7f08c401482ed085e04b42f082c1081e487427080a30b9604a4370911a82cf059c2dc8e650b7d18ae89781f10522458a075c0eb21f907c60f8912e8c4f1b3432989f481d705ec5cb80eb01ca071c0ac801a86070a44111830282b305648b0848c8c2f1ae48b2830185220c022eec2b522ed174605182ed1f2e0eac1018f8f1f1a129414c45c981460bb408181c1057a044c0428ce70b0116d61e0914e8b67070415e8c0a8b33071c80045478726456a290c44b088e16121f9c93700de236a119c2bf0fcd00a61e880bf046600a41f98131151222bc5a984670d5a2f245a843f3813604d2014c23307e602fc036813107f214142908599010a0d1c2d983db20ae154c35a85470b2600a42c845b387ae22b45a68bc90d5a42da2ccc2d90836047c30586b10c0e17f485b85988a4301b429083d70d262d2a2ccc8b5243e284a290c09b00d913e627c893287e708cc05f809507f201b404d83f30262148423386ad0d262f2429ac3d7107d148603683d70d2624e221fc4d10c990fce03683d70d2624da119c135046602544968b0307e619cc45743f38ffa0f5c5a34233817e025421f806d088610bc119852107ae0fcc5a682091695148616784290d2614841eb826b0ce62b444568263013d14861eb85b3169508ce20d832d0f460f5c11986730ffa166445a4233969a08cc50544438d261a5221fc06d012a10bc37d83f38ffa04e21f5c4f904ad0ac626a82b10a690f2628a851b0d1102fe5168095079204d404d8a8911da04c41e883d707d6299405f887a87d70f5c09a809b026229841f9828507d50fce43f86d314d10fae34988788793025485681350ffa0e0e1eb8a5a83b70df41e4409b881e076a04ac12d01360254541424b86d210fc6994235911609b4428420f81760dd20b9c15b23f9027e2b983ea813704d404a812d0df604b4349839c812b026c04a8a2c8137148404a81291101025609a809f012a04a443b4095813e083c04a83f3085a154c387878907fa15cc2d3845301d6129c1f5807f0a06092c266809b032d02fe11a838b07a216d204ac3f30aa61c3c04a8223020605cc2ce82c122ba15ec3fb8383190a090c26d8fcd027e0c4405f859282e7154c179842f0bc208d4221837d071605cc90a8a528b6b0f6c52643f387a20f5c532423587a2113c535420f813e1184387409f841e027c11a809f058215342e885b50776442c1f9409f826a17242ee8521013e04a41eac3d1115d027e349852102520b3c10b85c709a2027c45683d5114117a61c5917c8bbb0f1c38945c98a420b3c09488b3025248d443545c18716113a04dc09b200116de1eb83d1246a28522d9d2351415027e2b8838b0b92027c5b580ed0b81027e1c5809f0b8114261eb8b4a88a7039484f420f88a6083c1968134841f142410781291169083e167820f1425142628481290b3310641ef831288a7114c29081290b320f4445e459982521c1a2a3c6d7003d14fe2a98397019e3a42229c50902520824459420f841e0dea213d11302410f7e151886a87931a7c1f042a9a46a274211ac2f108a508ce1518312840b103c3cf41fb87ae2a820dad1e91f29052615482d9029103160bd82e70ae615f477b90c5218609640bb809d0142031425d81b50035076614c820483af07647da810a830b061480141cd85a23f940dfd1270c7106161ac8375229e12020a4c1bf09aa16640a48233039a07ea0a4c5990c4e08d435181d6809301243748d6280930cf41a18d50807301247f1803881f7237c0a4890480af016c02b801a81b703ec06d81310b6614fc2ee831d030a0f241ef826d084e26d21efcadd079a2b820c2c2c502a60bec91e83df0516151c7bf81850b6d17762ee80da830b02d4881900a81b716cc4c0853f01f615343928c270de20894040807d01b60c748ae85590cca309c011822700aa16dc0c2900a8b6747542d945758aea17a22d9c0fb0a7e16cc5828275135917a65218215131914fe2f48aa523aa14fa307c00701b117a62f48b048c1314142d545f385263ffa2e7c09d21a50476140811c8b8301fc1ba41fb842236fa07dc1fb025a03ea29cc54b090107ee50780fb03f60546170815083f707ec07d88f30a72177440b879f1086103c3c789268a73173c0fd894311e613e410880fb23a6141409880dd1c0507ee07d860f03f60b842ee882083f7183c2e785f3239a03ec2ee88170f3e103c30b84210a72422430386090c1617f431786b1243e21f410881bf09f2170412781fa8c2f29bc45f878f1689183e07d82bb0c1e0b848cc460f8be603ec2e7860f0262474c06e8aa50a0a465c7018267042228ea29cc5391599183e2e78b568be7475407d45cf8baa03ee07d8b048a7f099c56a42e9896e007a07dca0f0be6183c2e78b3d081e03ec17481030bd20b04111921d20ca13842ff41fd814605ec5cb8ef7075607247c940fb8c1e03ec30b907514be0b3c91b86390c7618b42fe81fd011e42bc7b0853e8c2f445430741498292))) (q (q (ReplayFast.packedGroup 6 0x654125417d805a083a0b9c44b0a1901f603e85b282cf106c2284127817e28c2014c2310051048e026818280f3080403c40df81be037208ac3e30dd9007600e806681db13e447640eb85de15cc83140e7870a2bba068c2cd14ed032e1e48142814306b40e4409b8b3e0bbc7fa82bd010a032c14b861080e3026c050859f046200a41778ff5026a01c422e80cb857a070404280750b6607ac37581230035028604d8135046200a40e080851efe10bc01a832d0bc201c4208855d01420452038c2310052026c217803500e1028603a82330106072c050809c816f09d442f407180e204e204dc13501d6039c2178071016e1ff411980d101da049c0658fef057e040404d82310052059c173822320ca064c0698243038e006c0c3905f07fa3f9c85185e10abe04fc0a586cd2086056c4ac85f91321059e1e88166824f10bc135802081db034405b87fd0136481a068c2310052026c05b80eb01ce1ff4068850901da277403786a7080e2aea076c41b05aa099434186fa81d701c405b80e70ffa049c038823100520344109891081cf04c405bc071085e02dc09c40e58ae6013205bc231005203ac04d80e501ce02dc07683d1144103b607683d106da21ba076c3d1143d02de073821901ce039404d8071046200a40b980b7218203b42af9042816f106c0be806f016e0f4434e90ff111e1704562417d87a222ec57190ff0bf6487a0b9c1190d3e01bc903416787ae2b6a073c0e501ce059c1eb86931435059e1188029056a026c0b9822302ce430408c8e5d0d3e14c42a983d710da1a3c50c417381361a4c284817307ae21b20b9c3d713be09940f6851e81cf039482b8231005205cc110857902ce007c2d180e682e7026c349850900de1a747b783d704ca2b420b3c57904460ad42a892091fd21b8a072c07101360394915816702e60f4446e417393a60df41eb83d1126a113c420416787a224f2072c0710885026e09a840f01ca08c401482c10a9a094c26d85ff0136059c3fe86fb04d60f5c5684167813601c485641419ee21fb2093c3d707a224d204ec38b03a501d60e3809d06b601d403441238142172a076c223056a0a6a073c22305c20ad42f784770312061c074809900fe0382072c4470892077a069c22301a600141214071826a08c401485c900e1035e169842680e301c409a40cf8d160f2c3214071846200a40728071025204b4051855305da10bc06b80e702ce03b45b5830319a6048c06783bb1bce05dc0b990691f5e2ff2067c2ed0aa6028c06b8409024e006c1cb80cf0761049e7d78d9102e605dc2e18d22824708c4014913505060834908862b224243b40278d3310ae078c8a5810d0bfa19bc218837d18f103b617685530146035c0b380e700e204b42f0812301da0a4411283010406049c0be83ef003601fc03440ed85da154c05180d701da033c1d740ed814603b47d7814081db0bb40819065048a090c11d81c70036015407641678146088c2299151028307c400d412382821154148828302fd039e17685530146035c081859d05820c748ae84570af614fc2e58167053a071c00d80551b22039c7e740d78812035c36a81a102460ec41ca83fa80e3151c038417f9cba05842908db88247035c898915881db364407384fe81d717642ee40e782fe12dc0dd40e5826a039407382310052028c5b582ed1bce0eec0bb90c70e7a1ae4094900720d21724181913505064592073c2310052039c11180ed177a048c07540ed81ca039c0968461040a06f42178021043e03b20fec0b509b106f6217845e81f341940c940ed885e008490383d10286198a073c2310052172407c81bd01ce12f424240e7897612dc25e82310052028c07285dd05da415c88d80ed01ce01c414c807f0b8a11541be84f515e2485435b41bd81f208c401480e501460bb40de80710b2e08142a185b503fa05fc2c2859483fb3b6c0dd407181460bb488d80ed01ce01c40f8c07f0b3106f602c81bc81f304a407c41c9840e080c24d829881f308c401485c901ca08c401482ed014603e40e4911b03e205040fe820d85220a0c0b041f181ca03e42cb41c98b2e072435c900703e1072605182ed01da039c03f859900e244bc0d0c2910506458a07cc2310052028c072812d040a0bb421780f92236008490383d10aaa16da07cc1a1039208c401482ed01ca028c0d0842f01f21ae422f90070ca6189c24690e481f308c401480e5040a03b4073807f01f2028c17685b5041e1bba0e4c04f076506862a18551046200a405180e505da10bc0e4911b08be16542c284ab0342389436641c981ca07241cf8594839308c401480a305da08340e48616841b08c483b80288393154411880290146039417685950ad6072410141fd841a16fc325800722d207c6329824682c3482472e41419daa164207cc3d7135103961188029085e028c09685c901f2088c2309151028210b43c483fd0b4e03940bd84fb0c6e01fc0c99001032e058405e84d9219505861c584848283088c2e485e10582103c90e81fd0b7103e607c82310052028c1a88b6b0f46172409482ed0b6a0f042759145092207c4732913481f308c4014835117aa028c5b5812902c205042c5858d096e12ec116801f044e415c73186b901f2030c7d782448283028c5b581f1028233040bb85430b2507c68348c71005e401a0b0c2310052) (ReplayFast.packedGroup 6 0x9ac4be884f13061034077cf8b1ec10186202806081db0bbc6eb40e78ad242fa06fc63908c5035e010893b1286424447940d18042283a066c021125d032e01088a3233e2ca205fc0ff029102762018438812b085c4e3409380422d545a48aa4812300844f991db150d01c601080fa80df00848d1406d80422c12030c5db04f1015e0108b56805315e4831402180e20184096806f0832015c014806d00422a0a014c061025a0084553806f00ae04d4010802903a6024454182d3043a0dea048c02113a1018601088ff00de01841b6805680c30084553806100420f5c8e98aa080df00840f8406d853e050c06b4061804223fc02b80210ce62a0a02bc05711020086030806d026a0f441ed8ff10a62008420485c11d363104155806f166209c41508af3025a247a010c06100da467c620809104e2180c353871909a204d40108029160204b4044836d07e502460378b4c80c301b401083d107ae31042fe866f1696024420c8431037a310404882710bf604d4014838b16a244f458382e1025a01842a785410532469c498409180de2d62036c02107b60f5c1e8806d00ae024404988a1055a04d402b802907160f8434e8271012a44f403088970a9e1504170812d0532469c41e409580ae22ba049c05703d9024602b88ac80db015c4594061863e484a010c02902a209c409a802107a21bec2a5913d026a2af41ed8af304da0e2c260898a804309c4014813503a601b404884190042152c1e88c4107b617f4337843106fa44f41558af313e20c5c2408c79131601ac26881d68043015c014842f00c20082036c05707a209c444d806d07ae1b2444c4091826a0f441eb827100de2c3c3648b14811302147cd40618fbe04e202bc06f026a01c4044809307a20f6c048809501a2015c1698061246a02fa02bcaaf00ae2a5a030c02900de04d403880890122024c1e883db012a03440418075082204a430680cd00c2027447e80cb152d034604180d100ae2a3a068c539152502fe4ea8057139d025655880571531024e044807103f50246038813115060226138813101120ab404985a5083204d41ed80830df602440c28aee812304d4041802900ea10443068091019a0184268809d01ce270a048c2c31f09022621583d1026a00a437d8b07010601d416380890af602442a58f7300c2136c09f86ab003e2c0c13083232105024e0378131161100a60688029012a09c451f8029025a02fc01480950126077c138889681a304b401440bf805204b406f4093825200a609a80ef005202fc049883104e20f5c47388ef0e3e474c2e088f4812703bc01480bf026209c4473402981de00a447f80d101260b6c077806f01da0484356827d1079034604980ef005204c40ed88fb041204c401480ef03b623ec0688093083204d448383130546469446a41db81de09c4098891081a3024c077802901a214d40ed81df98820e642fd40d181de00a406881db87ae2402068c13107ae09c4489409381de04d403783d7127203444a28093108e0f44369893e81a303bc03783d71272474c068409381de01bc01489090262024a077c13501de077c1e8838303b61b4c52e41df81de076c33983d714b628fc8e98a6083b703bc43b8131017e09c451f40ef81de078420d818385b2419a077c1e101de0f44014813507ae060c0ed88811546015c0ef41db83c203bc1eb8183026a0ab4233846503b61ab20c1c8ad0262032c58040ef83c2106c014813500de03bc15983d703e231042fe86030cde1a9c2188183169903be03780ef116907c60378aa883c307840f8841b005208341028c4504ee2a9a102c673040a474c541420d805207ec102cc410bf61aa485b41f183c201bc0f88b5900de19cc8e98b0883e301bc2f241e183c2163c4598029110209c48e9889683db01bc45a41e1859603ba0efc501151d03be09880df805201bc06f80ee80af020c1c5805681df01bc58440df84e22aa2068c02900de2424049c271123101be038809300de03bc10680df01a2081206fc1e100de024c07781ed041a037c05190af03bd037e47f81f105a248d406f420d83c201bc10680ef041e09ac53b420f814601de13a8076841b078407781ed00de083413a826b118e031447c420d8ce622020f8c9070ce6221a06fc67310c901be077806f150501e6177859f082201e406f409383c2024c09a41e181de00a404a88ff03c200a40f8420585522a9a0f8c67301de22040f6c13501de0f441eb8aa3001a2a820f0c0ef00de00a454140ef84e207b40f880ef07a204d403786d3160503be13880ef00de225a077c27103c101e6177841101060b0c3068bdb01de07047c280cd1ea2080c03c904481bf0b0c30681c1020a037a0f0c13503c207c4006c571085204042cf83930d1a0efc1ac835b0db2003403084a523f21f9a0f8c06f0df507b60378b0703c208c403783770dfd06161c5818483c301bc1ce40578bd60d6c8a981e100ae1a14030406f8e5617541fc806f03bf0f440388aa280df0fe409881df07aa0f4462086030d4e01bc50641e383820adc7cd82970ca1077e1e883f916a103d602180f4800702bc00141b98bd60d640dc83e6828714540a141d3810a139c1628f84839b0e2c26041c7885a169a0dec3851645068610f89a08327085c0e6418386fa0f82065c2a70836050c065828f1385028623e80a082ff)) (q (ReplayFast.packedGroup 6 0x9ac1eb409d871a0272084c10904990eae4c984628607100421283070ae20fa436c85e703210c0610b82f184e2049a14cc1c900de0a640eb827100d90a6603683c7060603440629235059e077a0adc15b043e086c14c421580461b3a0f3c1e70532085c20341c981b608220cdcb6b05e2167c08181c10cf244d47bf87030601039613382a080df04b420980db0bc2072405282ed01460eac7c68f8f0336070410183fb079608541c880e51e9614647a18e830052178420e806f064510761c880e51e961074269831c842b492c0d58699042a35aa20ec39101ca3d2c163c4d304e20b1a1e5c0a50796492c1c880e51df10f2e0d58d4a8337072406d85e102520eac7c68f95041208141e5846109aa066a1e5c2ab23da0a621d5c1c90756044c06d85e1083a3c1c1e58461859a09c414c41c981b6072427a8431022604b41d5841d88620824181817b00da03442dd81fa860701b413a81f0839304b40e4830287033c1c0f383808827141406d85e100da015c2d581de8703101c0a185ab05310c0e06d85e10a0a3c1c036821703bd079e108821d03b5072606d85e10392044c78383cb01a1072606d80a50bc20bb40518f8d1f1e079c0688f95060607fc0e4838101760f2c6a5438187020f2e10e806c87033c0c8f18efa8607036c05285e105da028c7c68f8f03ce034406d85e1014a0c0c74181f109623f42181c0a3172e0bfe036822d84d607ea10ac5191add079e0e082bd07f6160410181e7017202d434c86c4841b06bc0e44193842a084413b40e587020f82052c12f0206009c11680eb01ca0294096830305fe3ddc138810c81cb064c11680eb08260f2c20e8271021a09d4072820c883b036c0c6870d0269104e096826b060508b606d822c85ff09ac1e5422d831a04a411681930afe19d20c9c12d060505760ae86f2825709dc4ab86491291037e06f81bf0c92287c0958873032604bc4704193837e192420e8313139a0b4c5dc89e505fa44a44ab8639082504ae0df8649143e064c09588e11772279417e82fe8327064c0dfc0db053d064e3248a1f139a424409586b111c2182c35740df81be092c09480df0496064c099829a8327037c12582a708420c4c0c98463037e04cc20382fd04ed06fe099839d17720a820c9c42105a606fa06fc46108ca037c46c82a705a615fc23382f481bf2374210819313920bf489480df12a511962b1846504d6235c233d227171e181c287925288cb18042b089dc88c304bc068424b84f620bc097824a84f7092c13d813710d109ee13d887508c21084125864910e60c4c135886310ce0bf413a884888c309c4432427b849610942eb90b104f5117e17082b5044603e4121445d88fe090a22dc4472271115e1e583d90761022606d8131011206f41bb84d1006a1bf41a842e98b261aac25d82e888ab07ec13381d688a70214259415b84ca087413b40fd82b603f2228c0cf037634cc106444b8532110e13582a0887317dc80441ed837a0ddc206836c8197134c0f640b1831a032c086409b850243da03cc09b00f1000612785270ade159400086970c4a02c2010c0211d4510c6010919a885f00842ba40db8042036a1a2c021068910ae01091cc884f00845a1441b8042260220cc0211ad9103e0108fb08813008457044078042272a1f9c02111e50f9e0108a6c870f00841c343e180422cf21eec02107b90f6e0108b5a87af008451d43d5804222421e8c02114f50f2e0108ac68793008455f43bb80422b9a1d9c02115d10ec60108adc873f0084533439d804228721ccc02116590e5e010893a872b008445c438580422d8a1c1c02116c90dee010892086ef0084421436d8042249a1adc021121d0d460108904865b008448b432380422c5a18ec02115f90c0e0108af4859b00844eb42c780422a7a160c02115550ab60108aac8557008454342a980422aca151c02115690a8601089e2853f0084511429b8042237a14cc02113e50a3e01089b884fb00844ba42798042258a13bc02112a909a601088cc84cb00844c64253804226f2125c02110e108ee010889c8463008445f422d8042228a110c0211109086601089be8427008442e420f80422692106c021133508260108b54840b008445841fb80422b520f8c021135907b60108a5883c3008443e41df8042297a0edc0211485075e0108aa4837b00844a0418d80422cca0c2c021163105be010894282d300845a2415580422da20a8c02114dd050e0108a24826b008459a412180422c82086c021152903ae0108a4e814b00845004029862e0484297810d05860a040e08f7f08b605ec1738151028603ac0528bbd04b200a42c484f3075e07047bf8155168e0f4c09a415587b204d20a1c14302f606ea0a8c52f024205540f4817b213211e432d41499c1a385c19a8e12828702bc22d41358c4246bc3114121815a116a086c1c1237e3e1207fc479213103ee202849481db16842d1801e81cf04bc09984f10972039c09b80fb01da09d451f40fb891e12f425c848b096a039c0c684f1071e0fa42eb813701f603fc084810d160e09a456b410d85b2085426985c7112e0acc16c810d0bf617f47b7863b174e19d45818abb0ae205a408a816f213237ea084cac904d22be207fc91104d2242a07dc4f1026e03b625e8989135e215c25e80fa81cf175c07380ec81f71694245848f0212) (ReplayFast.packedGroup 6 0x87c4ca4187824a0a940c484210626061c0908a470c8e05c45284189814a246a0c3c17f024a0a9405289fb123610841898a4903a604645e48b2282ff05fc09280c105a648d40908171163905fe05282d3246a48dc31c8f6f02420e34090891b16462e9c1f48b1e824b0494090417d826604820bbc5910a5616520b8c2710c922a3a0b2c3e51eb5058e139826d14e1052657b8de0825b04b40a4415982b209d4209415984ca09c413e412d825a38541988e0e825b0ce419f8e0a824b04cc45040e181c2184a053c0a701b5044e1358ac2822309ac2458ac281fb17e44fd40e186660cec77040d585de05dc0ec4071857e040411182eb2152160c294831104b6129c03884cd009e063c31980fd048502c609b8026815b36d4738409981da0262026c0b10599009e026812d015a0354013855f0ae615e407082ad054643d41b840e1826209cc10982190d420a3a06ac35104e609a2056c12d0262035406d804d02f602b4070837706a247b414d40e181c2009c8608579062e0e0c1e9813481c305ec6f740d581b6009c06a8253025a06f4860857302a9035606d804d04e60aa2056c02705c20adc0e0814f1f2202b42518f9b0dd6078c84c408d83820b8a025c40501b5009e026813703ae04dc06d812d004e012c07090c301aa31042fd86030d4e190414d9129011a050a070c13701b640cc15b80ad1f0a13442838208809704dc01390c30262012a06ac27304a5012e1398212804f0b9c098804d00e2012c01382fb025a04dc14082bb04b2096c0bd80d501c1040e14f824b0536050c7e982dd20cd03863f2825304ee084c13e8269188217ec3018f6f0d4e457c10c8525060a40ec26a8163202214c40da86da81ab013409b827303ad034e14d8b8f028502c626a82a8804f01c402582f9004d01d603a9243134d01d626a84d31299012e1738fb6804f04dc06d807102620134025800b00ea009c0eb80b102f609cc06940b1826e036c02682e7026201c410180b3015e03540dd81b30b1a126c01b91911b120ebc32780b081ab13bc0698d331cbe109c4ff40d384a609dc109872d041d01c60ff8310804f012c005807f01c201d402682e701aa080c5cb8189004e059422480d2804f2e5c173820307e204dc06d812d09ea04c40268103017600bc0be805b09a2479c186802701be285c12880b10bb20d1425881111ce2095c0384111834638aa081c13701b602f41c580df0cfa176474140df84a609dc10991ed04f90356025800b00fe01d409b80db0262013405980af040203541ba81b309a2479c0bf82530a0e084a06ad0410376479c1ba4075826e036c09684f505ce04c402681c105ae008c1f88f8503ca1bac2c084d1079e035484c808f01123a7c10280df02a9012e098804d00960a4411480d9003614cc03a8629172e040c01186f4820704dc06d84ef084e378a069c5d909fd012e025813701b604b427a82e70262013412c825b02f608040ff84f3053a0fc42cf80050d6603e430e85310b1a034c05a867d022503e61a88b8f0545034e298830d09060a7c1259175059901361738035056a088c0988ac1026e036c07c81030bde11dc0268187022207fc06985311b761634089867d016a00bc070900720ca0fc42ad81708223040c2f78187025a03e41b5847704460ad417385cf04c214f401b80e108bd040e09b80db158204b4098803502220954081829f04960a6c14285d90285034e0bd81870446090c39180d2822303e409b812d15820b9c88085792076428c028858b022103e615a8ac104461b2c15a8223048a360417385ef030e0c2407c411384a63fc4109411186a61142081c103026e04b4098811109860dda088c137026217640889013023104462618230820711dc09b80db025a06f408185d902a9040e2af82dd0b7a1ac42bc860b174e0e12000c497000103be15582670791032e06581db05b60612065c2d3059e0542051d19f04ce0f5203bc4e10221010620e81c900ee0b3c020923501a101de03b80a302520782051c1c900ee010420380ef0c8101be2f084310a0a0e02020c12d00da04a403780770392032c0e4807700de04a405182cf00de072409680db0082178403b836f0c1205a2065c1e10196141a051c2170196040a020c1290392028c03b81130832010426885c70207085c28381e08083072403b806f0146040c0898125025a106c02090148227028c03781c902520f1c081c159058e141a051c1c9025a01bc18e84d30252141c11d406f883a028c081806f012e04b414c409784e209ac1e8406f8392021428384d12496040c096906f0836025c037410383920e2c21f850681bf1bf41514077883a065c09680770206112c0a187df01be1182081c077083a0bb4081811303823e347c782b9062a0a1c1168f7704e2075a0cbc1c909aa141c051c129040901de051841d00ee065c0e3819b0885071e03b841d038e09c41e841c784d610720cbc1c909aa141c20e8077025209ac1ea4077825201dc102415984e2088203bc0a316d6036c09681c7085a04a42cf82ed020601dc0ac82c90c520a7431b90b082b3028c5b581c9083a01dc2128075032e0564231846584ea09da0acc17b02b22e5a231c4c30391109606d84270a0d01de0518077083b04b4036441384e60aaa1fdc32304ea094a1f4c42301f50eae15383aa87970ff42f0424d83b6)))) (q (q (q (ReplayFast.packedGroup 6 0x419c24e82d907ad0bb62b691b085c70104109915f06b618d41cb42db977a173487e422196e2134411042d781b6178416b40d98082148a049c0db012500de138804106a100ce08280d9006e00cc04d41e38546099c1d941bb836606ec01b816a838307040f142d7885e0a3e282828e85ab17840ad823e859f06d408a8d4c84f709ec6b342cd85a2133a164c389080610f405a83ef1f650b1e0988204858b044c40a813884e709e4139812685833bc40d38ee6827f071409f831085770d6c1338350849b01f41264255a06204a20e9c26b06b5058e0a481d307b501860308e3c81cf039c0b140fd929a03f44a8419d833a068c7334227844e09540e38f0c8573143c79e819b1e510a76773819b1de107fe0ff91768533353c0cd8d58851f10c4783428d8c62092a144c1151a0d095e12b8b3f09ae2842143c559075108ee91382a704750a162ed919284fb0a948ff423b9ede08ea13dcd61032e355a12dcd5303b235a212bc4d509a6281212ac2271e3d08d611a827504d6213a128c2a507bd0926560813882bf0af40af4245884e13bc0f38f0284830f9c3578384847f13bc2138f02844f07640cd8f36844311bc2594201806a010406d81bd07ce1cac165815483eb420438440a381b6028c15483d104422f042fd80411ede0d440fa9089055a00341a240a381b60804051820384ce0eea100c3b104ce0b020ffc27f20ed0436113810c82c7058c4bc826712d107e66b581d91aad07de6ea81d91b9907d61a8917907a1078602585f6807b347401e8e6a815b07dc0ff403d83f202ec03381f5000602bc05a8db71b060d9401e8e6d069239c405685171ce6003438e403d807a07040f041f9876a000a0fbc661040107d60f981151cd507ce05d80668383197c101410f821e45a203ec07d038207dc0f98e36838336b40fa8db080fb38c471f81f91b5d005611182bd052e070403e8ced05ce00540f2423d8cf609140618e62847718e48ff423184ea09a2116c7e902860b2c14d4213870605bc35781508417082c0da819b1e31082e78781151e61080e197838684030cbc18741ff865e0f720f1c32f063507861978318804f12c401341d98682009a0e9c3d3004d071e19d8026836b0cdc01341a7866a009a0cdc333004d065e1988026830f0d0c0134177857a17c2092cfd7024902b67b580ac80030664000417381b60f2a001c0bb00050516205814482e311640b9412f8c92036a05fc211017d04a6076844081cf09d4138826b12cd038602584ec812b02541ca812f108102560948133072d004e009860e80e30c14279400d801a04cc00685d7085201c40cb843c80e30384006830300e208f4145827f082e0c1c1fc838d071e02e47468027213207ac1ec8171043a0252070c00d047a09fc18385d7080a11b47d5865d0a92012c1c6906c80e3003411e828d04fe105c18385d700e210a42b88187032e038424d83290a063eac265817681c300340c3830700e2037407380e0832f003418384290ae20f9427283bf00a2039c84d418d8c2a009a0c3c3030019039e00685d70ae2039c2ca4115867a009a006c07107f2025c00680c5030d003606d800d07f201c4049c2a901b609c4191400d822a01c41788115042e010401080db00e219d41b7863b07c21a7c5e48093001a08120c4c2710599061e1fc807102b1060e7b78fd31ffe0a820bfc64101a104561fc806c80e304541fc8041027204541fc807105fd05f62b381fa822b10a42b885d7091619fc0be817f022a10f20bfc5710bae05f42ca80e7060e126c11e827f0512482425f8591047e154c33f8417091604cc05d86df22d20ee40d9417d8ae2175c11e828904fe0c1c0be859501ce126c25f8551049105f62b885d7047a0a2413f85950482039c0d88175804e34046d2861482e328fc10889ec81c3009c07084a51fb201446ee414987b2009a096c3111fce096414081a6818f176c06d4061876e3902025c12d0176012a00dc05900aa006a025c0db1ffa036c09684330096036c09682c508e2036c096843b0096036c09682c5071a0184099859d1f56134426e812f004a031c680864901b9031e063835f00223f8a030c0db025a0e3c013804b058a10ec7d584dd09c601842b58595093e1852005c00b0026017a011c02302e905162a28ca08153006400980a8809301241ab8026825b036c32485db0caa04cc06e83f700960b147d583e91f8e01840a28137025a127c2c484b5094204bc013864f230602d40f2831101ee0524084412d826604b20a2c0db0c92176c25b812d8b2a12a406e834d025a009a09ac041027104967cb90930405048e15e82eb1fda15cc09181448243060c13d411785aa0a4c8334113825e0102086c54302c103be1aa8681004d025e04b80ee819f033c01340fd8616009a075c2bf022d029617b82f90539009e01380fd15dd009e09b80eb014a0dec0138ac301b606340be88a10bb204d48e0908881d702941bd802715860b5406d818d02fa228407586bf026903ae052837b004e2b0c16a817d11420b94105839924722084086402782fa228406d818d014a0dec01380eb05b20b2c09a81130a4a0e648e08ba6822702941bd802701d60b2c2ec813482230e4c84740fd822203f459241118222048207ec12102fe062408980fd02e2280a089c113030e062409282a505a646bc318863905ea) (ReplayFast.packedGroup 6 0x2941858225179243e4356860708620f14171403f806602d4000803f056e362c16f858b06223f9c05581e4807f00fc0008033016a1b3c0578039008204e416186f702d604fc0f5403f8066010401f4039808200cc01c803f001a03dc000872b096e02bc05a813900f20b0c360824c807300cc0d884bb000200e417f82b70262081405a808d061612cc1334039808204fc00b8139056e1262000c03317c6010400080590072010c01f804d0262362c05882df15820a0408e825909e6049c21885050b122254753404d808200cc0008043007e016406d804d05b601ba026c04100660004021803f00b201340748579016614cc77b404d808600e4019804101b6428c026827f05ce09143f38134809b01040198001008600fc25d82ed016602bc106403f8ae60bac006803f04b9010e17f803900662f8c057813103fe010c8da82b508a9010e07c80430a6248f2021c2051fe20c2a01cc039026200cc000858b0072010c25b84bd0976010406d85e1001a37cc07b806103ce0354177804d00cd01862b380610811019e2c58d2302c5013602080330002162c01c804301b6178400680f70202015425b84bd09760a04148804d00f6019c673809680cf035411781e7197a159c22b404d85220a0407681052356377406a81e68087010406d825d02621784175800d007f096411480f48073162c00084b7006612ec01c8311026a0b7c12c82ed0452007c00d80af016a0d7201cc0330b1608145f1858d005600e401f804101b6010c02681bd007a0a6a026c0330b1608145f1858d005600e406d804d037e0c2410e8b07081e0b8406f8154809b00cc5f1858b0b1a00ac1028039007e010c01e850700662f8c2c5858d0056081401c80410a1e034c2ec8138808738b4710403f840a010406d835b07760a8418185f90792176417080df076500e606d85670776130c150402b8082010c7e28247075e028a000c039040a0004019802b007e176402681a303e101360198be3009a146c0f9404d832608140198be30082036c026847908b6479c27584bf09920d2c85e806706120fcc0a885150fe5013610280db033a141c129403f97c6036c05d803f00ce146c28a8ea523ce3a9a01fc0db0346094c13b803d839e074481e402b800200cc5f180db007a013423c84ef08b6479c2758361097e13241a58349217a00ac75b8f071df23bc4249803f038100ae01983490b1a162c2ec802b033208b2015ceab1d523acc75a83b700560e8c056404d80662f8c01e80010082036c041820f0332318c75b858d0b163acc11b804d056a0bd490d8e65048e041487c817c810700cc5f1803d00720814000804101b63c0c758858d0b1617640cc8eff074e094c13b8269043211d42938497049e0acc34482b109ee021a01cc1310003106c09a80390066020c05480010aee052c3cd84be800300cc01c80a90b622f8c0ad803d01b600041078091001a178429b4091807200cc5f1804101220afc0f78d80812300cc0548be302b600f405080908153104404180db08f2116c27584bf098e0d2c1b940a180662f8c01e80db1be60004026826f041d00067818eb1074e3bb42c68eff076e000201cc0db05aa0ff40ac40338082036c01980a9027200e4050816f1cbe194c1fe8fef05a905be01980390142036c1fd8041034a09dc13485f904c9028601c8033008204e405480810d9e0284217816f07fa04fc68283bd002d05c61948fec82df00e401980a105ad05ae065842f01b60fec25784d10b8e01040ed832d07d60612050c033008204e405482e700f20b1474a8f90807300cc0208139015212ec05082c3010204fc0f5803900f20c1a01cc0a10066010409c8081058602a425d813f03d6402c25b84bd0072055c0b581db065a0b2c0c2416b81b6178417885ab00ad051e06d85e1051e0c040364039808200342b9857d04ba137c01c83910179028605481b30066010405080b3001a15cc1fe825d060a05aa059c0db00dd028605481b3096e12f401980db05ce05c406280a10bc202cc6c4827a822f010407b8d10815300cc17f407981b60b1403c87bb02f24262019c04101b602a401980b1028e045c16c8154822f02a401980b1026208140a3816f02fe045c1d9417f8162010416c416f80820b640b741478262081406f812d8082033206fc0db21d2457c303869f02fe0822019c131040a09e46f780df0b160c2c15d85ef062202a412c82f90b1a141c2688033025a397a019c295028e341401981ba828f0a54102814700660bda093c04106a20a8c165812685ef141c268851b03d602e46854147832a08140dd8309075e051c1cf919f024d037e6f780db158204f437780df037610c42828e1c84f3010413c82d9801a176407b8d1884f304c413c42bb836606941164279840a0c2c5e48607008203348af805684cf081402082bb03c6108416c422d808209a4186827881f30a3c21880410606099c07c40a98262081402082e105ca0b7c17b86ef061602a40a383f302a20f5c20390890c0a19020a3c205008208b40a381b304d20c3616582188617010406d81bd02aa0b2c1f340a98dde02a413c83d72016099c09340a9808210c4282813b0152447472d430981b606fc10883e6860f3a54297420f81b6094c26984d5041e492c13b4303854208441eb41a5834a00f40cc8d2a85eb162c2c687b485b3)) (q (ReplayFast.packedGroup 6 0x141bf80010082002401b832c8013005c002837f00da09c40068017000a0dfc00082ab055a08ec10b8159018a0bc2002c0170e560bfa000c0230002106c00480050f12013c1fe40098046008400082d6800b009c0118021000210bc00281cb1a0a005c0138081000a03ac1f180230042000421780db07f6002437c800f017614c400c809f0196178431f8d9d1df23b9c1b2831c8033008c17f4001802e00040a98c55016a0062013c1350047009c01080170002008c560822305be35f43a885870ada15dc6138255189e186c14b80b901dd008e544813100460812013ca89004204c4185820517921ab43038027004600240028017057a036c111826102be14f40ae40278082035c8af82128033002400b82bd01b607a404d845d0de500260108017057a002400c8131040a114c8da830a8033002400b804101b6006417f85e104c6092200cc0170082021400480050002006462a800d0df2015407b80c90271006600b826302690026004804102720084004842f0032009c0028233039600ac3c4804f02e500ae004841a804f003401080170246036200cc02105ae002602080090262081400c80f7001a008e010804106162f2430380cd0be607ea00cc021002e0af4020899706162f24066811900ad002600b82bd236a00842828431004200041168e3f0352394a002c021002e0af400080410012004400c8107038601cc0118f7f000a009c1d2818b01e600ac2828431045a38fc71b819f1ca500ae0138017057a46d2013c01703860af40398f7f020e008416b90a90835008600b80350056005e00b80390066009c01080010082036c05882e1006217648da800d050603dc0928e591caa3934277851d039a39440d385ac8073008400b80b1007200c60968031040a009c06d82930856047c303869f0e32082201cc5d9001a0362019c0d1043607c2018c131002f005c036402781b600c41044021802e01b406880db00420f9c26182c68043034402082110262008417285d9001a208406c8a7f00e23822010c0d10262081402080db0042130c0de402181a20c2c1588056802f01040198021002e003401392350082036c0de81410481009e02080330042009c06d829f0536101c1ce8ab9174d00ce00b8033007203142324039802e00cc0208039018a08c201cc017001a059c166403381b6110c01980390bf20b3420f8384807301040e94033801a005a013c21d08860bcc0f3815b018a005e179804105fe015c00b815b03ce087414d82fd0311005e06d82f30bc208fc17980db0bc2072402b82ff00de009c00b803189aa0342013c0011df601047838511019a3be41c58379004e07c200bc0db0bc23e347ca8f02800300e409880010066075a000c03f040a00e406d80171882141c2fd86030d4e134c7b7800122be109c3958168802f005c06d82028003081400b8001006206b4283864109a2492c072403f840a00cc0008031035a010406d81bd06a2310430185070d4e134426a81ed24960a6a01cc017012e00ce00b82ff006204c40198205040212cc110806b0d7900ce0008031035a010400b82b503ea06bc68880170262081402080330a0e2f0426a85fb03060a6a019c001006206b415a8041002e07d40df8131040a0abc00b80db077601040de8001006206b40d791b502aa343c87f81cf0bf6042a00bc0310002005c01981ad04460ad4121858d158100ce00b8031000205ec0208039049200cc13181e68073005c1118001006206b42c68f67026900ce0008031035e352a00bc031000205ec019801703ce06bc6a58031000205ec019801703ce06040d7804101b617840068d052076344200bc033006200040c0817b094206b402080db00720b0c04080170cd607a414587e709be00fc81d822a807f00340a34039826a00ce018800102f600cc2ec830b006204c4102804100720d44019858b0b1a00040d6919f0a0e0be449584d509a60ba414d836d01160d1a01cc031026200cc2ec800102f6077c1028031000206b401c91ef0d5a00f685b805680730b2c0a180bf054500ce0188001035e352c0188131008204f4102800102f606b418480330a7605c420a803905360484203403989aa00f47524033861208140008031035a010406d85050862040c01e8ea6806300042508031006602c40c78f83026200e400984a11f06493c68040399582162c23b40338062000425080410bea39fc6c286910c960b84003804f0066194c098803f007220842c585d9078a045c6878d170a1e0744069403f81b611e41e084ea80730004250864b009e17d40098d0080670004250864b000e361473f803101b60adc01a90330dea462404280fe8063056400084a1006239fc7c1878905ad00c600080db0056056c018858d0bc2003401985f5022d00ce1118135057e0582018c02b02b600042508135193a0afc20d810d04460b9c90480988057038c17f4001807200fc20d8131000200cc057814f056e00fc05a8039006207a40f2828b05f617642c6815702ee00ac03e8272806304c40008033015e053c15b803f016a1b3c14b8039015600c402182910516071441085d90b1a162c11e822d02521aec24d825f00fa09b41eb404380660004057814f056e02d40f5804305f60b940ab813b03bd010e0008033016a16c4055800502620814057814f007e0a5c02085d90b16) (ReplayFast.packedGroup 6 0x2be2016c51d1c8500ae005805d097a000c024402780aa020a00fc05120750016005801f000a2a3200fc0030016001400f834c804301cc005401f8016000c05a802701110016005801f0056008400284ad06d10016005801f0f3600ac010807709be015c1ac879b0082065466783690d2215e4002402b80ae009e1ac86ba803f002c00f80b50082012200fc00b093e16c401080410062065425c801f1eba1324262802700a6186c0a68556804f16c40d24021832a002c01080410062127c23e801f06b23d744a380888043002c0208195002e008402580090c9a134413a8b070a0e225a010c1fd009100761a780a2800f001c726401b80aa00e2008c0511a01002e008801d0016127c0108d890035008600885b1001700740058003014602bc6e8819b1b990076008800b0006045400e80a31aee33fa00ec1b5022a004400580af0b62372a008c00b000601240088115030e02bc6e740118006012400580af03ed002e0478003001602f400d81150512000c02480a30022344a00dc0030092028c05e801b1a2a004624f832b0022417200dc0030092028c6d28de08017002c00d801d0006383200ec19b0016006c00e80030b62384a00ec01b0016000c015401b8016000c017801b013e007432280091f410076001800b1c8e000c005801b03b2393a00dc0030b62006c723819b1c95006e01780030226002480390a300e2162c036400b822a06d400d802f001616c472281130012401c85184f3009e1b9a005c01b005e061c08a800b0006027c023805f032a02d46cf80630ed2426c790401b830e045470781b5022a377c6d28e0a8017023c001800b0036007408a8187036a3af475c8df3002200246fb802f200e38ca00ec00300363aec0ec819b1d9a3b046f98011001237e401790071c69006e69881151a59002e001800b1f96028a005c01d030e045402281ab0292008470784a1035e17d400d84bf00161d34058802d08f608541d78dff1bd235e40e780268043000c017801b00650076001802102920074019cfcb013d00ae70681d91c2d009e4f7827512a100760d58045000612840d785f5003612fc804800b0e9a02c4016802f08f608541ba801d02260ebc05389ef12a2286446d83ab140d00860018049014602f434d80111a2a4174685401b808a421a008c0710b1a019a001c04d000600cc008801b1fba48c403385890db1006e05d8037009a0632008c069001202ec0198003009e02e4021804d1f96006c714836321360e4c008808b189a004c1ff91fb050e009414b894f036e01d200dc033006e000c0278043009a026c00d802500463f64192801101320e4c866859d07fd006e04b809b0151000e004804d0006006c8b4909b0079006e0268021006e02ec0ba40038042013402180910172009c00180230056006c00f84c90176002405080dd02e902860978f7f09dd006e021801a804f00dc0268027053a0ae479d819b1e4d009e010804d0b62369468c402180d2009c01080a1006e025e04d8f52804f010c01180968043013402180910042000c01180ab004e0b0428980a48157010c84c804b20d900860268021015602ec12d40ab809a146401b82c1014312940134021809a0084285851903b23b92010c04d044e096c050802081533d642898f02812302442238096814b3ca40d38f3c8137026c28585191e0d026e7aa850f1df5024601b80b908f211ec36780910136005c23c8037009a12ec05c86cf08fa010c7528f271b4e3c0c0e780fd043e48344f5409b8086095a04bc02700d301340344027809a428401340698176033a01ec0370176063200dc45901c239ba003ce49032e3942001c037006a001c05284790b16000c1df907b0736028c063843909d2132405a80af00d2006a001c007006e028c00380a50b1600dc01f80c7007a16348e3843909de082c0d881af012e02d405780030cd61bc404d8207046e09fc12c8a83042e1222003c007006e012401190a0800f00d42c6858b0b6248c40338fdb1b4a001c68083c30012030a052c037013d028e1678298814307642898f22813f02840c3809e814302840da81151e15028678a819b1e55027e0e381d91e11026602a8098813b0e4c0454099809e044204bc097036a045476e40979dd2066c76f402183b20082000c2c90001024e2cd800081234294000408d850a0002045ce97000102267d68000810f0eb4000408388d60002040c165000101f61f4800080f703ec0004079813a0002039c48f000101c611c800080df122c000406d83220002033c5a90001018680e800080b3415400040579f66000202ac4230001013e2008000809b0e3c0004043871a0002020c389000100fe2eb8000807b177c0004039887a000201bc43b000100d621a8000806710cc000403188060002015c0232011009e000843b03f1008e0f0836680430754771850b1dc900668498472802f04dc000400f886e0002002c00509d500260998000800b11e423f8592800300240988205001e002400080170082036c0028351011245cc0f640058012003c058800101b6001410182a8800b002400780b1000a000400b868703c5003e0ef812d000a00040078009026208140028c410bf61aa401e400f85960a8a004c06d000a00040a38001006e001402b82ff0002005c8d78158800b002400b800506fe00040494009802e))) (q (q (ReplayFast.packedGroup 5 0x48d434e828d1095006e015802104d609c413a80050022134408982a51ec2141c2fd88cf1382260c01c8631064e2982002c0050742003e004812f018e03740008d0c800b003c00285a500960064089892b005e09c413a802b02550066008800b0006051403b8469000202d42d78480800b003c00d8027076a0014913802f04e2181c2fe8275003200b403c83f5001600c40e6861f12ed00b6138855313b1006601880090006174c035808504a2042c1254005802200c400180050ba602d40248479003100160058011022611fc00c805d119e1504002401980160044268811300062a34234804900ca02f4035808511c23e54296801911e9009e00583b50022134400481130b82009c016853120361a9c2f6867504d609d44188835062e20b2016c00b0022134401880090226000c2e9806b016a021454684690092092c8f3852d003220c2013c00b0b8200442688009244e00bc303824b0d3e021480d85310901006e007801109a2044c49592270c0e1a7c00d87190085006e13a8032801f006c013800f005a2d7482b8005006700ac4db402d8a7e154c01880030ba6019c05a808500fe007450f80510059006e063800f004e04bc018800300362d742a98060801f002c0228033006a013402380670726161c00783c3063e00ec0dc404d8066002c00185e9075e02d42c68048808f002c004800300260774005805d090d00ce00580310012000c000801b0066004c0ee404584e22a82013c01109a2011402380270a0e010a013c0090006113c01382711105009e00582d100221344004800300aa009c04e8067072614c42c3901b07861a74279803b1ede046c02d85e2808f0024089800b125617041388832808b00c40048003008a113c13a80470dce216a023c1cd001501160208043801209d40158858808300442688506807b00244574039854a00ac09587ed178a18ea01bc2d1246a09d401586c312b1004601880031eba002c3cd80b50072012430c800300161e6c05a8037003a07740878010807300dc001800b0f3602d400e800901ba00e401e804100220772020c00b0642111403f403d802e039a01cc00300161e6c05a8f98806f000c005879b016a012402c858d012500be20f82cc805b087468840018016000402e8017006e00e40168365005d00b6005805b000600240898007005a386201cc00b000602d402d80090226001c0168d7a806f002c02d80030012044c003802d1c2100be4d0827515f100b68518071200d001e00380031ca1001e724802f000e000468c4007805a0df400385b11a3100ce0408fbc805b00b472a402f9a3202d46bf83650016017400b8e430342) (ReplayFast.packedGroup 4 0x5c57c8b0905ba191c91c8b07025e2a0a007c0010006003c03e8001002e2c1c00280170c8e2be2007c0171605001e089800d00de00fc07b800680030004006800300fa003c015800504d609c413a82a5001627044d3842106260304008400f805609ac13a8001001a004c00c8bc90c7619d400780e30029006601b800a802b0014323897c8027001432380f0801f0014323895c8003002c00280170002031c13a827104d600ac007802f244e181c7b785fd0d3e18e413e821700222fdc3ba806b01e204244a6801512b900464bb89571306038c4b2400f800a268c32389ba8003000468c80010226000c686801f0039002e08980171222044c007892b00160f34496400b822600447b086030d4e002c001807d04ea004c26088ce802700440898005081a00ac46540118226003c49580170012000c41b801104960f3404a800d00fa211c38688448023044c004804b108a005c41b844d000a20ec63a86a70bda09d41358675105a20d40148830801f044c004883d000a0024001800f011a01f4097807b018e152c01183ed0002021c0098fbb0039003e0898931022600143238924800b00440028017001e0104583400f8032003a008c005002e002444b4005800a004426880170012044c13a80210056006c42f823510c220b48e782d3179a)) (q (ReplayFast.packedGroup 2 0xa9c1898009000209ac16884d3246a09c4012888110ee22340b6824a80070024001800700fa000445940078002002c0048007001e00bc125804b005602da007c0010079001e0058001000a002400388a9075600ac42d40078002002c0028009244e181c13a869f00561dd442a4001800e003c000800b000a) (ReplayFast.packedGroup 1 0x40048017112e000400580050012001c0068003001e22ac1d5802b10c1003e0048001000a003c13a802b10a9003e00584210006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27302 : (runProg 6 (evenMask 217) (s27302,get4 s27302 0) p27302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h28 h39 h44 h46 h56 h64 h72 h76 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u11 := (R u44 (R u28 (R u12 Z575 12) 28) 44)
  have u10 := (R u44 (R u28 (R u12 Z581 12) 28) 44)
  have u16 := (R u44 (R u28 (R u12 Z584 12) 28) 44)
  have u4 := (R u44 (R u28 (R u12 Z585 12) 28) 44)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27302 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4631 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,Z5468,Z1193,Z1193⟩,⟨(R u109 Z2356 109),(R Z6168 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,(R (R Z7233 u10 10) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z5119 u39 39) u103 103),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1485 93),Z5599,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2555 113),(R (R Z6454 u88 88) u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3799,(R Z7526 u98 98),Z3799,Z3799⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5240,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5725 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2835 u120 120),(R (R (R Z6748 u4 4) u10 10) u11 11),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z4216,(R Z7680 u88 88),Z4216,Z4216⟩⟩,⟨⟨Z970,Z5358,Z970,Z970⟩,⟨(R u56 Z2042 56),(R (R Z5984 u4 4) u88 88),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3043,Z6946,Z3043,Z3043⟩,(R (R Z4440 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1255 29),Z5498,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2398 45),(R (R Z6232 u10 10) u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3503,(R Z7307 u11 11),Z3503,Z3503⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5149 u39 39) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1501 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2605 113),(R Z6534 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3875,(R Z7556 u64 64),Z3875,Z3875⟩⟩,⟨⟨(R Z748 u16 16),Z5272,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1800,(R (R Z5763 u39 39) u103 103),Z1800,Z1800⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6797 u4 4),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,⟨Z4266,(R Z7755 u98 98),Z4266,Z4266⟩⟩,⟨⟨(R u28 Z998 28),(R (R Z5382 u39 39) u103 103),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2136,(R Z6024 u4 4),Z2136,Z2136⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7011,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5067,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1354 u92 92),Z5536,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2492 49),(R Z6354 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3620,(R (R Z7341 u11 11) u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z440 65),Z5192,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1533 93),Z5661,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2681,Z6582,Z2681,Z2681⟩,⟨Z4138,Z7597,Z4138,Z4138⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5305,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1832 44),(R (R Z5795 u39 39) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u124 Z2975 124),(R (R Z6820 u4 4) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨Z4326,Z7803,Z4326,Z4326⟩⟩,⟨⟨(R u93 Z1070 93),Z5417,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2237 u108 108),Z6066,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3237,Z7092,Z3237,Z3237⟩,Z4550⟩⟩,⟨⟨⟨Z194,Z5087,Z194,Z194⟩,⟨Z1412,(R (R Z5564 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u113 Z2519 113),(R Z6402 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3726,Z7492,Z3726,Z3726⟩⟩,⟨⟨Z510,Z5220,Z510,Z510⟩,⟨(R u93 Z1581 93),Z5693,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2777,Z6664,Z2777,Z2777⟩,⟨Z4182,(R (R Z7646 u88 88) u98 98),Z4182,Z4182⟩⟩,⟨⟨Z929,Z5334,Z929,Z929⟩,⟨Z1924,Z5846,Z1924,Z1924⟩,⟨Z3018,(R (R Z6855 u4 4) u64 64),Z3018,Z3018⟩,Z4380⟩,⟨⟨Z1139,Z5448,Z1139,Z1139⟩,⟨(R (R u45 Z2312 45) u46 46),Z6116,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R Z3314 u120 120),(R (R Z7180 u10 10) u11 11),(R Z3314 u120 120),(R Z3314 u120 120)⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4644 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1198 u88 88),Z5476,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2360 109),(R Z6184 u10 10),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3464,(R (R (R Z7237 u10 10) u64 64) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z291,Z5126,Z291,Z291⟩,⟨(R u93 Z1489 93),Z5606,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2576 49),(R Z6462 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3830,Z7533,Z3830,Z3830⟩⟩,⟨⟨Z671,Z5246,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5731 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2839 u103 103),(R (R Z6755 u4 4) u10 10),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z4227,(R Z7733 u98 98),Z4227,Z4227⟩⟩,⟨⟨Z980,(R (R Z5365 u39 39) u103 103),Z980,Z980⟩,⟨Z2067,(R Z5996 u4 4),Z2067,Z2067⟩,⟨(R u124 Z3080 124),Z6951,(R u124 Z3080 124),(R u124 Z3080 124)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4704,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1292 93),Z5509,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2420 109),(R (R Z6248 u11 11) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3528,(R Z7312 u11 11),Z3528,Z3528⟩⟩,⟨⟨(R Z352 u103 103),Z5159,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1505 29),(R (R Z5631 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2615 113),(R Z6546 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3880,(R (R Z7568 u88 88) u98 98),Z3880,Z3880⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5284,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1814 u103 103),Z5769,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2921 113),(R (R Z6805 u4 4) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R (R Z4284 u39 39) u103 103),(R (R Z7765 u64 64) u98 98),(R (R Z4284 u39 39) u103 103),(R (R Z4284 u39 39) u103 103)⟩⟩,⟨⟨(R u28 Z1007 28),(R (R Z5390 u39 39) u103 103),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6032,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R Z3180 u64 64),(R Z7039 u10 10),(R Z3180 u64 64),(R Z3180 u64 64)⟩,Z4510⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5073,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1358,(R (R Z5543 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u113 Z2507 113),Z6366,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3637,(R (R (R Z7361 u11 11) u64 64) u98 98),Z3637,Z3637⟩⟩,⟨⟨Z455,Z5198,Z455,Z455⟩,⟨Z1552,(R (R Z5672 u39 39) u103 103),Z1552,Z1552⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4146,Z7603,Z4146,Z4146⟩⟩,⟨⟨Z894,Z5314,Z894,Z894⟩,⟨Z1854,(R (R Z5818 u39 39) u103 103),Z1854,Z1854⟩,⟨(R u124 Z2983 124),(R (R Z6827 u4 4) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z4336,Z7810,Z4336,Z4336⟩⟩,⟨⟨(R u93 Z1083 93),Z5425,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2241,Z6078,Z2241,Z2241⟩,⟨Z3259,(R (R Z7117 u64 64) u88 88),Z3259,Z3259⟩,Z4556⟩⟩,⟨⟨⟨Z244,Z5091,Z244,Z244⟩,⟨(R u28 Z1418 28),Z5571,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u49 Z2525 49),Z6414,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3741,(R Z7500 u64 64),Z3741,Z3741⟩⟩,⟨⟨Z554,Z5225,Z554,Z554⟩,⟨(R u93 Z1591 93),Z5701,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2781 u120 120),Z6676,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z4188,(R Z7652 u88 88),Z4188,Z4188⟩⟩,⟨⟨Z933,Z5341,Z933,Z933⟩,⟨Z1943,Z5868,Z1943,Z1943⟩,⟨(R u124 Z3026 124),(R Z6869 u4 4),(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R Z1144 u88 88),Z5454,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2316 109),(R Z6130 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3335,(R (R Z7205 u10 10) u98 98),Z3335,Z3335⟩,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4652,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 Z1205 56),(R (R Z5486 u39 39) u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2364 109),(R Z6200 u10 10),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3489,(R (R (R Z7256 u10 10) u64 64) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R Z321 u8 8),Z5133,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1493 93),Z5610,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2587 49),(R Z6474 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3854,Z7540,Z3854,Z3854⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z5260 u39 39) u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1735,Z5738,Z1735,Z1735⟩,⟨(R u56 Z2846 56),(R (R (R Z6767 u4 4) u11 11) u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z4250,(R Z7739 u98 98),Z4250,Z4250⟩⟩,⟨⟨Z986,Z5372,Z986,Z986⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6008 u4 4),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6957,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5059,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,Z5516,Z1307,Z1307⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6272 u11 11),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3589,(R (R Z7320 u11 11) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z5167 u39 39) u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1509 29),Z5642,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u56 Z2647 56),(R Z6556 u98 98),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3885,(R Z7573 u88 88),Z3885,Z3885⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5290 u39 39) u103 103),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1819,Z5778,Z1819,Z1819⟩,⟨Z2946,(R Z6810 u4 4),Z2946,Z2946⟩,⟨Z4296,Z7773,Z4296,Z4296⟩⟩,⟨⟨Z1031,(R (R Z5396 u39 39) u103 103),Z1031,Z1031⟩,⟨(R Z2187 u98 98),Z6046,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3199,(R Z7064 u11 11),Z3199,Z3199⟩,(R (R Z4524 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5077,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1400,Z5549,Z1400,Z1400⟩,⟨(R u113 Z2511 113),Z6378,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3644,(R (R Z7376 u11 11) u64 64),Z3644,Z3644⟩⟩,⟨⟨Z502,Z5207,Z502,Z502⟩,⟨(R u29 Z1556 29),(R (R Z5680 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2734,Z6608,Z2734,Z2734⟩,⟨Z4152,Z7608,Z4152,Z4152⟩⟩,⟨⟨Z908,Z5320,Z908,Z908⟩,⟨(R Z1867 u98 98),(R (R Z5826 u39 39) u103 103),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u124 Z2987 124),(R (R Z6842 u4 4) u98 98),(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨Z4352,Z7835,Z4352,Z4352⟩⟩,⟨⟨Z1108,(R (R Z5435 u39 39) u103 103),Z1108,Z1108⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6086,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u124 Z3291 124),Z7137,(R u124 Z3291 124),(R u124 Z3291 124)⟩,Z4564⟩⟩,⟨⟨⟨(R u72 Z275 72),Z5097,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5587,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3761,(R Z7506 u88 88),Z3761,Z3761⟩⟩,⟨⟨Z558,Z5229,Z558,Z558⟩,⟨(R u93 Z1595 93),Z5710,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2785,(R Z6688 u64 64),Z2785,Z2785⟩,⟨Z4202,(R (R Z7659 u64 64) u88 88),Z4202,Z4202⟩⟩,⟨⟨Z957,Z5345,Z957,Z957⟩,⟨(R Z1971 u98 98),(R (R Z5962 u4 4) u10 10),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u124 Z3031 124),(R (R Z6882 u4 4) u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4422⟩,⟨⟨Z1148,Z5458,Z1148,Z1148⟩,⟨(R u109 Z2320 109),Z6138,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R Z7210 u10 10),Z3373,Z3373⟩,Z4619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1212,Z5492,Z1212,Z1212⟩,⟨(R u45 Z2385 45),(R Z6218 u10 10),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3496,(R (R Z7271 u10 10) u64 64),Z3496,Z3496⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5141,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1497 93),Z5616,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2591 49),(R Z6484 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3866,Z7544,Z3866,Z3866⟩⟩,⟨⟨Z724,Z5267,Z724,Z724⟩,⟨(R Z1787 u39 39),Z5746,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u56 Z2853 56),(R (R (R Z6778 u4 4) u11 11) u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩,⟨Z4256,(R Z7745 u98 98),Z4256,Z4256⟩⟩,⟨⟨(R u28 Z991 28),Z5376,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u109 Z2121 109),(R Z6016 u4 4),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6974 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4474⟩⟩,⟨⟨⟨Z88,Z5063,Z88,Z88⟩,⟨Z1341,Z5526,Z1341,Z1341⟩,⟨(R u80 Z2477 80),(R Z6288 u11 11),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3614,(R Z7330 u11 11),Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5178,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1529 93),Z5653,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u124 Z2668 124),Z6570,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z4130,(R Z7588 u98 98),Z4130,Z4130⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5297,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1824,(R (R Z5789 u39 39) u103 103),Z1824,Z1824⟩,⟨(R Z2970 u60 60),(R Z6815 u4 4),(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z4316,Z7789,Z4316,Z4316⟩⟩,⟨⟨(R Z1039 u92 92),Z5403,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2230,(R Z6054 u88 88),Z2230,Z2230⟩,⟨Z3208,(R Z7085 u98 98),Z3208,Z3208⟩,Z4534⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5081,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1408 u92 92),Z5554,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2515 113),Z6388,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,(R (R Z7391 u11 11) u64 64),Z3651,Z3651⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5214 u39 39) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1567 29),(R (R Z5686 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2754,Z6620,Z2754,Z2754⟩,⟨(R (R Z4160 u39 39) u103 103),(R Z7629 u64 64),(R (R Z4160 u39 39) u103 103),(R (R Z4160 u39 39) u103 103)⟩⟩,⟨⟨Z923,Z5326,Z923,Z923⟩,⟨(R u109 Z1905 109),(R (R Z5837 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2991,(R Z6848 u4 4),Z2991,Z2991⟩,⟨Z4367,(R Z7845 u64 64),Z4367,Z4367⟩⟩,⟨⟨Z1118,Z5441,Z1118,Z1118⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6104 u10 10),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u124 Z3297 124),(R Z7169 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩,Z4588⟩⟩,⟨⟨⟨Z283,Z5108,Z283,Z283⟩,⟨(R u29 Z1470 29),Z5592,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3765,(R (R Z7511 u64 64) u88 88),Z3765,Z3765⟩⟩,⟨⟨(R Z562 u76 76),Z5235,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u80 Z1648 80),(R (R Z5717 u39 39) u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u56 Z2796 56),(R Z6712 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z4210,(R (R Z7666 u64 64) u88 88),Z4210,Z4210⟩⟩,⟨⟨Z962,Z5352,Z962,Z962⟩,⟨(R Z1975 u98 98),(R Z5976 u4 4),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u124 Z3035 124),(R (R Z6907 u10 10) u98 98),(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4432⟩,⟨⟨Z1167,Z5464,Z1167,Z1167⟩,⟨(R u109 Z2324 109),Z6152,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,(R Z7219 u10 10),Z3385,Z3385⟩,(R (R Z4626 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4632 u39 39) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1195 u88 88),Z5471,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2357 109),(R (R Z6170 u10 10) u11 11),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,(R (R Z7234 u10 10) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u72 Z288 72),Z5121,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1486 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2557 113),(R (R Z6456 u88 88) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3823,(R Z7529 u98 98),Z3823,Z3823⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5241,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5726 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6751 u4 4) u10 10),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z4219,(R (R Z7681 u64 64) u88 88),Z4219,Z4219⟩⟩,⟨⟨Z971,Z5361,Z971,Z971⟩,⟨(R u56 Z2044 56),(R (R Z5990 u4 4) u98 98),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3044,(R Z6947 u88 88),Z3044,Z3044⟩,Z4442⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1281 93),Z5501,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2409 109),(R Z6242 u11 11),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,(R (R Z7308 u11 11) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u72 Z334 72),Z5152,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1502 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2612 113),(R Z6536 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3877,Z7559,Z3877,Z3877⟩⟩,⟨⟨(R u80 Z755 80),Z5275,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1811,(R (R Z5766 u39 39) u103 103),Z1811,Z1811⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6798 u4 4),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,⟨Z4276,(R Z7759 u98 98),Z4276,Z4276⟩⟩,⟨⟨(R u28 Z1000 28),Z5384,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u44 Z2150 44),(R (R Z6026 u4 4) u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7015 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5068,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1355 u92 92),Z5537,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u49 Z2496 49),(R Z6356 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3632,(R (R (R Z7342 u11 11) u64 64) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z441 65),Z5193,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1534 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4140,Z7600,Z4140,Z4140⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5306,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1835 44),Z5809,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2976 124),(R (R Z6823 u4 4) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z4330,(R Z7807 u64 64),Z4330,Z4330⟩⟩,⟨⟨(R u93 Z1076 93),Z5418,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2238 u108 108),Z6068,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3242,Z7093,Z3242,Z3242⟩,Z4551⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5088,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1414 28),(R (R Z5565 u39 39) u103 103),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2521 113),(R Z6404 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3733,Z7493,Z3733,Z3733⟩⟩,⟨⟨(R Z511 u76 76),Z5221,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1582 93),Z5696,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2778,Z6668,Z2778,Z2778⟩,⟨Z4184,(R (R Z7647 u88 88) u98 98),Z4184,Z4184⟩⟩,⟨⟨Z930,Z5335,Z930,Z930⟩,⟨Z1936,Z5855,Z1936,Z1936⟩,⟨(R Z3022 u60 60),(R Z6857 u4 4),(R Z3022 u60 60),(R Z3022 u60 60)⟩,Z4384⟩,⟨⟨Z1140,Z5449,Z1140,Z1140⟩,⟨(R u109 Z2313 109),Z6118,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R (R Z7183 u10 10) u11 11),Z3318,Z3318⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4647 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1199 u88 88),(R (R Z5481 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2361 109),(R (R Z6186 u10 10) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3465,(R (R Z7248 u10 10) u98 98),Z3465,Z3465⟩⟩,⟨⟨Z292,Z5127,Z292,Z292⟩,⟨(R u93 Z1490 93),Z5607,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2577 49),(R Z6464 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3847,Z7534,Z3847,Z3847⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),(R (R Z5250 u39 39) u103 103),(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨Z1723,Z5732,Z1723,Z1723⟩,⟨(R u56 Z2841 56),(R (R Z6756 u4 4) u10 10),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z4231,(R Z7735 u98 98),Z4231,Z4231⟩⟩,⟨⟨Z983,Z5367,Z983,Z983⟩,⟨(R u72 Z2069 72),(R Z5998 u4 4),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z3083 124),Z6953,(R u124 Z3083 124),(R u124 Z3083 124)⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4731,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),Z5512,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2421 109),(R (R Z6256 u11 11) u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3531,(R Z7314 u11 11),Z3531,Z3531⟩⟩,⟨⟨(R u72 Z380 72),Z5164,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1506 29),Z5633,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2616 113),(R Z6548 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3881,(R Z7569 u88 88),Z3881,Z3881⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z5285 u39 39) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1815,Z5773,Z1815,Z1815⟩,⟨(R u113 Z2927 113),(R (R Z6806 u4 4) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4288,Z7770,Z4288,Z4288⟩⟩,⟨⟨Z1018,(R (R Z5391 u39 39) u103 103),Z1018,Z1018⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z6034 u10 10),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7054 u11 11),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,Z4518⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5074,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1359 u92 92),Z5544,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2508 113),Z6368,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,(R Z7362 u11 11),Z3639,Z3639⟩⟩,⟨⟨Z491,Z5199,Z491,Z491⟩,⟨Z1553,Z5673,Z1553,Z1553⟩,⟨(R u113 Z2719 113),(R Z6598 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4147,(R Z7604 u64 64),Z4147,Z4147⟩⟩,⟨⟨Z895,Z5317,Z895,Z895⟩,⟨Z1863,(R (R Z5821 u39 39) u103 103),Z1863,Z1863⟩,⟨(R u124 Z2984 124),(R (R (R Z6828 u4 4) u64 64) u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨(R (R Z4338 u39 39) u103 103),(R Z7811 u64 64),(R (R Z4338 u39 39) u103 103),(R (R Z4338 u39 39) u103 103)⟩⟩,⟨⟨Z1095,Z5426,Z1095,Z1095⟩,⟨(R u44 Z2244 44),Z6080,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3260,(R Z7128 u98 98),Z3260,Z3260⟩,(R (R Z4558 u39 39) u103 103)⟩⟩,⟨⟨⟨Z247,(R (R Z5094 u39 39) u103 103),Z247,Z247⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5575,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u49 Z2526 49),Z6416,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3756,(R (R Z7502 u88 88) u98 98),Z3756,Z3756⟩⟩,⟨⟨Z555,Z5226,Z555,Z555⟩,⟨(R u93 Z1592 93),Z5707,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2782 u120 120),Z6680,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z4190,(R Z7654 u88 88),Z4190,Z4190⟩⟩,⟨⟨Z934,Z5342,Z934,Z934⟩,⟨(R Z1945 u46 46),(R Z5954 u4 4),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u124 Z3028 124),(R (R Z6873 u4 4) u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R (R Z4392 u39 39) u103 103)⟩,⟨⟨(R Z1145 u88 88),Z5455,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2317 109),(R Z6132 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3337,(R Z7206 u10 10),Z3337,Z3337⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1206,(R (R Z5487 u39 39) u103 103),Z1206,Z1206⟩,⟨(R u109 Z2365 109),(R Z6210 u10 10),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3491,(R Z7257 u10 10),Z3491,Z3491⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z5137,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1494 93),Z5611,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2588 49),(R Z6476 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3855,Z7541,Z3855,Z3855⟩⟩,⟨⟨(R u80 Z710 80),Z5261,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1736,Z5741,Z1736,Z1736⟩,⟨(R u56 Z2847 56),(R (R (R Z6769 u4 4) u11 11) u98 98),(R u56 Z2847 56),(R u56 Z2847 56)⟩,⟨Z4251,(R (R Z7740 u64 64) u98 98),Z4251,Z4251⟩⟩,⟨⟨Z988,Z5373,Z988,Z988⟩,⟨(R u109 Z2110 109),(R Z6010 u4 4),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6958 u64 64),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,Z4467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5060,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z1309 28),Z5522,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u80 Z2470 80),(R Z6276 u11 11),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3591,(R (R Z7322 u11 11) u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z5170 u39 39) u103 103),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1510 29),Z5645,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2652 u60 60),(R Z6564 u98 98),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z4122,(R Z7575 u88 88),Z4122,Z4122⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5291 u39 39) u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u44 Z1820 44),Z5781,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2952,(R Z6812 u4 4),Z2952,Z2952⟩,⟨Z4306,Z7774,Z4306,Z4306⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5397,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6048,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3205,(R (R Z7067 u11 11) u64 64),Z3205,Z3205⟩,Z4526⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5078,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1403,Z5550,Z1403,Z1403⟩,⟨(R u113 Z2512 113),Z6380,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3645,(R Z7384 u11 11),Z3645,Z3645⟩⟩,⟨⟨Z503,Z5208,Z503,Z503⟩,⟨(R u29 Z1557 29),(R (R Z5681 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u56 Z2748 56),Z6610,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z4154,(R Z7622 u64 64),Z4154,Z4154⟩⟩,⟨⟨Z920,Z5321,Z920,Z920⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5827 u39 39) u103 103),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u124 Z2988 124),(R (R Z6843 u4 4) u98 98),(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨Z4362,(R Z7836 u64 64),Z4362,Z4362⟩⟩,⟨⟨Z1111,Z5436,Z1111,Z1111⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6088,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3293,(R Z7144 u64 64),Z3293,Z3293⟩,Z4582⟩⟩,⟨⟨⟨(R u72 Z276 72),Z5100,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5588,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u49 Z2530 49),Z6428,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3762,(R Z7507 u88 88),Z3762,Z3762⟩⟩,⟨⟨(R Z559 u76 76),Z5230,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1606,Z5711,Z1606,Z1606⟩,⟨(R Z2786 u120 120),Z6692,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z4203,(R Z7662 u88 88),Z4203,Z4203⟩⟩,⟨⟨Z958,Z5346,Z958,Z958⟩,⟨(R Z1972 u98 98),(R (R Z5964 u4 4) u10 10),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u124 Z3032 124),Z6887,(R u124 Z3032 124),(R u124 Z3032 124)⟩,Z4426⟩,⟨⟨Z1154,Z5459,Z1154,Z1154⟩,⟨(R u109 Z2321 109),Z6146,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R Z7213 u10 10),Z3375,Z3375⟩,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u56 Z1214 56),Z5493,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u45 Z2386 45),(R Z6220 u10 10),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,(R Z7284 u10 10),Z3498,Z3498⟩⟩,⟨⟨(R u72 Z328 72),Z5142,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1498 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2602 113),(R Z6488 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3868,(R Z7545 u64 64),Z3868,Z3868⟩⟩,⟨⟨(R (R Z745 u11 11) u16 16),(R (R Z5269 u39 39) u103 103),(R (R Z745 u11 11) u16 16),(R (R Z745 u11 11) u16 16)⟩,⟨(R Z1788 u39 39),(R (R Z5753 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2856 56),(R Z6793 u4 4),(R u56 Z2856 56),(R u56 Z2856 56)⟩,⟨Z4258,(R Z7746 u98 98),Z4258,Z4258⟩⟩,⟨⟨Z993,Z5377,Z993,Z993⟩,⟨(R u109 Z2122 109),(R Z6018 u4 4),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6979 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4476⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5064,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1350,Z5527,Z1350,Z1350⟩,⟨(R u80 Z2481 80),(R (R Z6292 u11 11) u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3615,(R (R Z7331 u11 11) u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5181,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u124 Z2669 124),Z6572,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z4132,(R Z7589 u98 98),Z4132,Z4132⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5298,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1826 44),(R (R Z5790 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2971,(R Z6816 u4 4),Z2971,Z2971⟩,⟨Z4318,(R Z7790 u64 64),Z4318,Z4318⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5406,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2233,(R Z6056 u88 88),Z2233,Z2233⟩,⟨Z3209,Z7086,Z3209,Z3209⟩,Z4536⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5082,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1409 u92 92),(R (R Z5559 u39 39) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2516 113),Z6392,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3675,(R (R Z7394 u11 11) u64 64),Z3675,Z3675⟩⟩,⟨⟨(R Z507 u76 76),Z5215,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1568 29),Z5687,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2768,Z6654,Z2768,Z2768⟩,⟨Z4164,(R Z7631 u64 64),Z4164,Z4164⟩⟩,⟨⟨Z924,Z5330,Z924,Z924⟩,⟨(R u109 Z1906 109),Z5838,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2992,(R Z6850 u4 4),Z2992,Z2992⟩,⟨Z4370,(R Z7847 u64 64),Z4370,Z4370⟩⟩,⟨⟨Z1119,Z5444,Z1119,Z1119⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6106 u11 11),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u124 Z3302 124),(R (R Z7175 u10 10) u11 11),(R u124 Z3302 124),(R u124 Z3302 124)⟩,(R (R Z4590 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z284 72),Z5109,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1474 29),Z5593,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2550 113),Z6436,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3774,(R Z7522 u98 98),Z3774,Z3774⟩⟩,⟨⟨(R Z563 u76 76),Z5236,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5718,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2828,(R Z6718 u4 4),Z2828,Z2828⟩,⟨Z4211,(R (R Z7677 u64 64) u88 88),Z4211,Z4211⟩⟩,⟨⟨Z967,Z5353,Z967,Z967⟩,⟨(R Z1976 u98 98),(R Z5978 u4 4),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3037,(R (R Z6916 u10 10) u64 64),Z3037,Z3037⟩,Z4436⟩,⟨⟨Z1170,(R (R Z5465 u39 39) u103 103),Z1170,Z1170⟩,⟨(R u109 Z2325 109),Z6154,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,(R Z7222 u10 10),Z3451,Z3451⟩,(R (R Z4627 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4642 u39 39) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1196 u88 88),(R (R Z5473 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2358 109),(R (R Z6172 u10 10) u11 11),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3460,(R (R Z7235 u10 10) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u72 Z289 72),Z5122,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1487 93),Z5601,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2574 u98 98),(R Z6458 u88 88),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3827,(R (R Z7530 u64 64) u98 98),Z3827,Z3827⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5242,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5727 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R (R Z6752 u4 4) u10 10) u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨(R (R Z4223 u39 39) u103 103),(R Z7682 u88 88),(R (R Z4223 u39 39) u103 103),(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨Z972,Z5363,Z972,Z972⟩,⟨(R u56 Z2047 56),(R (R Z5992 u4 4) u98 98),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3051,(R Z6949 u98 98),Z3051,Z3051⟩,Z4446⟩⟩,⟨⟨⟨Z35,Z4692,Z35,Z35⟩,⟨(R u93 Z1286 93),Z5502,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2411 109),(R Z6244 u11 11),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3506,(R (R Z7310 u11 11) u98 98),Z3506,Z3506⟩⟩,⟨⟨Z340,Z5156,Z340,Z340⟩,⟨(R u29 Z1503 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2613 113),(R Z6538 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3878,(R Z7560 u64 64),Z3878,Z3878⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5277 u39 39) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1812 u103 103),(R (R Z5767 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2893,(R Z6800 u4 4),Z2893,Z2893⟩,⟨Z4280,(R Z7761 u98 98),Z4280,Z4280⟩⟩,⟨⟨Z1002,Z5385,Z1002,Z1002⟩,⟨Z2172,(R (R Z6028 u4 4) u64 64),Z2172,Z2172⟩,⟨Z3158,Z7029,Z3158,Z3158⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5071,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1356 u92 92),Z5540,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u49 Z2505 49),(R Z6362 u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R (R Z7353 u11 11) u98 98),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z446 65),Z5194,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1535 93),Z5666,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2708 113),Z6588,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z4142,Z7601,Z4142,Z4142⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5312,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,Z5810,Z1850,Z1850⟩,⟨Z2978,(R (R Z6824 u4 4) u88 88),Z2978,Z2978⟩,⟨Z4332,Z7808,Z4332,Z4332⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2239 u108 108),Z6070,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3246,(R Z7094 u64 64),Z3246,Z3246⟩,Z4552⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5089,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1415 28),Z5566,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2522,(R Z6410 u98 98),Z2522,Z2522⟩,⟨Z3735,Z7495,Z3735,Z3735⟩⟩,⟨⟨Z550,Z5222,Z550,Z550⟩,⟨(R u93 Z1583 93),Z5697,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2779,(R Z6672 u64 64),Z2779,Z2779⟩,⟨Z4186,(R (R Z7648 u88 88) u98 98),Z4186,Z4186⟩⟩,⟨⟨Z931,Z5338,Z931,Z931⟩,⟨Z1937,Z5856,Z1937,Z1937⟩,⟨(R Z3023 u60 60),(R Z6858 u4 4),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4386⟩,⟨⟨(R Z1142 u88 88),Z5452,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2314 109),Z6120,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3326,(R Z7202 u10 10),Z3326,Z3326⟩,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4648 u39 39) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1200,(R (R Z5482 u39 39) u103 103),Z1200,Z1200⟩,⟨(R u109 Z2362 109),(R (R Z6188 u10 10) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3467,(R (R Z7249 u10 10) u98 98),Z3467,Z3467⟩⟩,⟨⟨Z298,(R (R Z5130 u39 39) u103 103),Z298,Z298⟩,⟨(R u93 Z1491 93),Z5608,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2578 49),(R Z6470 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3848,Z7535,Z3848,Z3848⟩⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u46 46),Z5252,(R (R (R Z694 u10 10) u16 16) u46 46),(R (R (R Z694 u10 10) u16 16) u46 46)⟩,⟨Z1733,Z5733,Z1733,Z1733⟩,⟨(R u56 Z2843 56),(R (R (R Z6763 u4 4) u10 10) u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z4232,(R Z7736 u98 98),Z4232,Z4232⟩⟩,⟨⟨Z984,Z5368,Z984,Z984⟩,⟨(R u72 Z2071 72),(R Z6000 u4 4),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3089 124),Z6954,(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4463⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5057,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1299 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2424 109),(R Z6260 u11 11),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3536,(R Z7318 u11 11),Z3536,Z3536⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5165 u39 39) u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1507 29),Z5638,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2617 113),(R Z6550 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3882,(R Z7570 u88 88),Z3882,Z3882⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5286 u39 39) u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1817 u103 103),Z5774,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2933 113),(R (R Z6808 u4 4) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4292,Z7771,Z4292,Z4292⟩⟩,⟨⟨Z1019,(R (R Z5392 u39 39) u103 103),Z1019,Z1019⟩,⟨(R Z2185 u108 108),(R Z6036 u10 10),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7055 u11 11),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,(R (R Z4522 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5075,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,Z5545,Z1360,Z1360⟩,⟨(R u113 Z2509 113),Z6370,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,(R (R Z7369 u11 11) u64 64),Z3641,Z3641⟩⟩,⟨⟨Z492,Z5203,Z492,Z492⟩,⟨(R u29 Z1554 29),Z5675,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2720 113),(R Z6600 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4150,Z7606,Z4150,Z4150⟩⟩,⟨⟨Z906,Z5318,Z906,Z906⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5822 u39 39) u103 103),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u124 Z2985 124),(R (R Z6839 u4 4) u98 98),(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨(R (R Z4340 u39 39) u103 103),Z7813,(R (R Z4340 u39 39) u103 103),(R (R Z4340 u39 39) u103 103)⟩⟩,⟨⟨Z1101,Z5429,Z1101,Z1101⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6082,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3261,(R Z7129 u98 98),Z3261,Z3261⟩,(R (R Z4559 u39 39) u103 103)⟩⟩,⟨⟨⟨Z267,Z5095,Z267,Z267⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5579,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u49 Z2527 49),Z6418,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3758,(R Z7503 u88 88),Z3758,Z3758⟩⟩,⟨⟨Z556,(R (R Z5227 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1593 93),Z5708,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2783 u120 120),Z6682,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z4194,(R Z7655 u88 88),Z4194,Z4194⟩⟩,⟨⟨Z936,Z5343,Z936,Z936⟩,⟨(R Z1948 u46 46),(R Z5956 u4 4),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u124 Z3029 124),(R Z6876 u4 4),(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4404⟩,⟨⟨Z1146,(R (R Z5456 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u109 Z2318 109),Z6134,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3339,(R Z7207 u10 10),Z3339,Z3339⟩,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u56 Z1208 56),Z5488,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2382,(R Z6212 u10 10),Z2382,Z2382⟩,⟨Z3493,(R Z7259 u10 10),Z3493,Z3493⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5138,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1495 93),Z5612,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2589 49),(R Z6480 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3856,Z7542,Z3856,Z3856⟩⟩,⟨⟨Z714,Z5262,Z714,Z714⟩,⟨Z1737,Z5742,Z1737,Z1737⟩,⟨(R u56 Z2850 56),(R (R Z6771 u4 4) u11 11),(R u56 Z2850 56),(R u56 Z2850 56)⟩,⟨Z4252,(R Z7742 u98 98),Z4252,Z4252⟩⟩,⟨⟨Z989,(R (R Z5374 u39 39) u103 103),Z989,Z989⟩,⟨(R u109 Z2115 109),(R Z6012 u4 4),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z6962,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5061,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1311 28),Z5523,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u80 Z2471 80),(R Z6280 u11 11),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3596,(R Z7324 u11 11),Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5171 u39 39) u103 103),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1527 93),Z5646,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u124 Z2662 124),(R (R Z6566 u64 64) u98 98),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z4123,(R Z7576 u88 88),Z4123,Z4123⟩⟩,⟨⟨(R u80 Z819 80),Z5292,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1821,Z5782,Z1821,Z1821⟩,⟨Z2965,(R Z6813 u4 4),Z2965,Z2965⟩,⟨Z4310,(R Z7775 u64 64),Z4310,Z4310⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5398,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨Z3206,Z7082,Z3206,Z3206⟩,Z4528⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5079,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1406,(R (R Z5551 u39 39) u103 103),Z1406,Z1406⟩,⟨(R u113 Z2513 113),Z6382,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3647,(R (R Z7387 u11 11) u64 64),Z3647,Z3647⟩⟩,⟨⟨Z504,Z5209,Z504,Z504⟩,⟨(R u29 Z1565 29),(R (R Z5682 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u56 Z2749 56),Z6612,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z4155,Z7625,Z4155,Z4155⟩⟩,⟨⟨Z921,Z5322,Z921,Z921⟩,⟨(R Z1869 u108 108),(R (R Z5830 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2989,(R (R Z6846 u4 4) u98 98),Z2989,Z2989⟩,⟨Z4364,(R Z7839 u64 64),Z4364,Z4364⟩⟩,⟨⟨Z1114,Z5437,Z1114,Z1114⟩,⟨(R u44 Z2253 44),(R Z6098 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3294,Z7146,Z3294,Z3294⟩,Z4584⟩⟩,⟨⟨⟨(R u72 Z277 72),Z5101,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5589,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3763,(R Z7508 u88 88),Z3763,Z3763⟩⟩,⟨⟨(R Z560 u76 76),Z5233,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5712,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2787,(R Z6700 u64 64),Z2787,Z2787⟩,⟨Z4204,(R Z7664 u88 88),Z4204,Z4204⟩⟩,⟨⟨Z959,Z5347,Z959,Z959⟩,⟨(R Z1973 u98 98),(R (R Z5966 u4 4) u11 11),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u124 Z3033 124),(R (R Z6901 u10 10) u11 11),(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4428⟩,⟨⟨Z1155,Z5462,Z1155,Z1155⟩,⟨(R u109 Z2322 109),Z6148,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R (R Z7215 u10 10) u88 88),Z3382,Z3382⟩,(R (R Z4623 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4676,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u56 Z1216 56),Z5494,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2394 45),(R Z6224 u10 10),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3500,(R (R Z7289 u10 10) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u72 Z329 72),Z5143,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1499 93),Z5618,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2603 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3873,Z7553,Z3873,Z3873⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z5270,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨Z1789,Z5759,Z1789,Z1789⟩,⟨(R u56 Z2859 56),(R (R Z6794 u4 4) u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩,⟨Z4260,(R (R Z7747 u64 64) u98 98),Z4260,Z4260⟩⟩,⟨⟨(R u28 Z994 28),Z5380,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u109 Z2128 109),(R Z6020 u4 4),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6981 u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R (R Z4483 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5065 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1352,Z5533,Z1352,Z1352⟩,⟨(R Z2482 u108 108),Z6350,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3618,(R (R Z7334 u11 11) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5182,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1531 93),Z5657,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u124 Z2674 124),Z6578,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z4134,(R Z7591 u98 98),Z4134,Z4134⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5301,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1829 44),(R (R Z5791 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2972 u60 60),(R (R Z6817 u4 4) u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩,⟨Z4320,(R Z7793 u64 64),Z4320,Z4320⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5410,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2235,(R Z6062 u98 98),Z2235,Z2235⟩,⟨(R Z3234 u64 64),Z7087,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4546⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5083,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1410 u92 92),(R (R Z5560 u39 39) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2517 113),Z6396,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3677,(R Z7489 u88 88),Z3677,Z3677⟩⟩,⟨⟨(R Z508 u76 76),Z5216,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1569 29),Z5688,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2769,Z6656,Z2769,Z2769⟩,⟨Z4166,(R (R Z7643 u88 88) u98 98),Z4166,Z4166⟩⟩,⟨⟨Z926,Z5331,Z926,Z926⟩,⟨(R u109 Z1917 109),Z5841,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2997,(R Z6851 u4 4),Z2997,Z2997⟩,Z4374⟩,⟨⟨Z1121,(R (R Z5446 u39 39) u103 103),Z1121,Z1121⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6108 u11 11),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3303 124),(R (R (R Z7176 u10 10) u11 11) u88 88),(R u124 Z3303 124),(R u124 Z3303 124)⟩,(R (R Z4591 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z285 72),Z5110,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1483 29),Z5597,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2552 113),Z6440,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3793,(R Z7523 u98 98),Z3793,Z3793⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5237,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5720,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2831,(R (R Z6721 u4 4) u98 98),Z2831,Z2831⟩,⟨Z4212,(R Z7678 u88 88),Z4212,Z4212⟩⟩,⟨⟨Z968,Z5354,Z968,Z968⟩,⟨Z2030,(R Z5980 u4 4),Z2030,Z2030⟩,⟨Z3038,(R Z6918 u11 11),Z3038,Z3038⟩,(R (R Z4438 u39 39) u103 103)⟩,⟨⟨Z1172,Z5466,Z1172,Z1172⟩,⟨(R u109 Z2326 109),Z6156,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R Z7225 u10 10),Z3452,Z3452⟩,(R (R Z4628 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4643 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1197 u88 88),Z5474,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2359 109),(R Z6180 u10 10),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,(R (R Z7236 u10 10) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z290,Z5125,Z290,Z290⟩,⟨(R u93 Z1488 93),Z5603,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2575,(R Z6460 u88 88),Z2575,Z2575⟩,⟨Z3829,Z7531,Z3829,Z3829⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5245,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5730 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R Z6754 u4 4) u10 10) u98 98),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨(R (R Z4224 u39 39) u103 103),(R (R Z7684 u64 64) u88 88),(R (R Z4224 u39 39) u103 103),(R (R Z4224 u39 39) u103 103)⟩⟩,⟨⟨Z979,Z5364,Z979,Z979⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5994 u4 4),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z3079 124),Z6950,(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4450⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4702,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1287 93),Z5508,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2412 109),(R (R Z6246 u11 11) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3527,(R Z7311 u11 11),Z3527,Z3527⟩⟩,⟨⟨Z343,(R (R Z5157 u39 39) u103 103),Z343,Z343⟩,⟨(R u29 Z1504 29),(R (R Z5630 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2614 113),(R Z6540 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3879,(R Z7563 u64 64),Z3879,Z3879⟩⟩,⟨⟨Z776,Z5280,Z776,Z776⟩,⟨(R Z1813 u103 103),Z5768,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2895 49),(R Z6801 u4 4),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R (R Z4282 u39 39) u103 103),(R (R Z7762 u64 64) u98 98),(R (R Z4282 u39 39) u103 103),(R (R Z4282 u39 39) u103 103)⟩⟩,⟨⟨(R u28 Z1004 28),Z5388,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2181,Z6030,Z2181,Z2181⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7030 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5072,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1357 u92 92),Z5542,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2506 113),(R Z6364 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,(R (R Z7354 u11 11) u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z447 65),Z5195,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1536 93),Z5667,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2713 113),Z6592,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4143,Z7602,Z4143,Z4143⟩⟩,⟨⟨Z883,Z5313,Z883,Z883⟩,⟨Z1851,(R (R Z5817 u39 39) u103 103),Z1851,Z1851⟩,⟨Z2979,(R (R Z6826 u4 4) u88 88),Z2979,Z2979⟩,⟨Z4334,Z7809,Z4334,Z4334⟩⟩,⟨⟨(R u93 Z1082 93),Z5424,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2240 u108 108),Z6072,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3258,(R Z7106 u64 64),Z3258,Z3258⟩,Z4555⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5090,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5567,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u49 Z2524 49),(R Z6412 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3739,Z7496,Z3739,Z3739⟩⟩,⟨⟨Z551,Z5224,Z551,Z551⟩,⟨(R u93 Z1590 93),Z5700,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2780,Z6674,Z2780,Z2780⟩,⟨Z4187,(R (R (R Z7651 u64 64) u88 88) u98 98),Z4187,Z4187⟩⟩,⟨⟨Z932,Z5340,Z932,Z932⟩,⟨Z1940,Z5862,Z1940,Z1940⟩,⟨(R Z3024 u60 60),(R (R Z6862 u4 4) u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩,Z4388⟩,⟨⟨(R Z1143 u88 88),Z5453,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2315 109),(R Z6124 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,(R (R Z7203 u10 10) u88 88),Z3328,Z3328⟩,Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1203,(R (R Z5483 u39 39) u103 103),Z1203,Z1203⟩,⟨(R u109 Z2363 109),(R (R Z6196 u10 10) u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R (R Z7251 u10 10) u98 98),Z3488,Z3488⟩⟩,⟨⟨Z300,Z5132,Z300,Z300⟩,⟨(R u93 Z1492 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2579 49),(R Z6472 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3850,(R Z7538 u64 64),Z3850,Z3850⟩⟩,⟨⟨(R u80 Z708 80),Z5253,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1734,Z5737,Z1734,Z1734⟩,⟨(R u56 Z2844 56),(R (R Z6765 u4 4) u11 11),(R u56 Z2844 56),(R u56 Z2844 56)⟩,⟨Z4247,(R Z7738 u98 98),Z4247,Z4247⟩⟩,⟨⟨Z985,Z5371,Z985,Z985⟩,⟨(R u72 Z2074 72),(R Z6006 u4 4),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6956,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5058,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1304,Z5515,Z1304,Z1304⟩,⟨Z2435,(R Z6264 u11 11),Z2435,Z2435⟩,⟨Z3540,(R (R Z7319 u11 11) u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5166 u39 39) u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1508 29),Z5641,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2628,(R Z6552 u98 98),Z2628,Z2628⟩,⟨Z3884,(R Z7572 u88 88),Z3884,Z3884⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5287 u39 39) u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1818,Z5777,Z1818,Z1818⟩,⟨Z2942,(R Z6809 u4 4),Z2942,Z2942⟩,⟨Z4294,Z7772,Z4294,Z4294⟩⟩,⟨⟨Z1025,(R (R Z5395 u39 39) u103 103),Z1025,Z1025⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6040 u11 11),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3195,(R (R Z7056 u11 11) u88 88),Z3195,Z3195⟩,(R (R Z4523 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5076,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z1369 28),Z5546,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u113 Z2510 113),Z6372,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3642,(R Z7371 u11 11),Z3642,Z3642⟩⟩,⟨⟨Z495,Z5206,Z495,Z495⟩,⟨(R u29 Z1555 29),Z5679,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2731,Z6606,Z2731,Z2731⟩,⟨Z4151,Z7607,Z4151,Z4151⟩⟩,⟨⟨Z907,(R (R Z5319 u39 39) u103 103),Z907,Z907⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z5823 u39 39) u103 103),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u124 Z2986 124),(R (R Z6840 u4 4) u98 98),(R u124 Z2986 124),(R u124 Z2986 124)⟩,⟨Z4350,(R Z7816 u64 64),Z4350,Z4350⟩⟩,⟨⟨Z1107,Z5433,Z1107,Z1107⟩,⟨(R u44 Z2247 44),Z6084,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3263,(R Z7131 u98 98),Z3263,Z3263⟩,(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5096,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u28 Z1424 28),Z5580,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2528 49),Z6420,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3759,(R Z7504 u88 88),Z3759,Z3759⟩⟩,⟨⟨Z557,Z5228,Z557,Z557⟩,⟨(R u93 Z1594 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2784 u120 120),Z6684,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z4200,(R Z7658 u88 88),Z4200,Z4200⟩⟩,⟨⟨Z941,(R (R Z5344 u39 39) u103 103),Z941,Z941⟩,⟨Z1966,(R Z5958 u4 4),Z1966,Z1966⟩,⟨(R u124 Z3030 124),(R (R Z6877 u4 4) u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4420⟩,⟨⟨(R Z1147 u88 88),Z5457,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2319 109),Z6136,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3341,(R Z7209 u10 10),Z3341,Z3341⟩,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 Z1210 56),Z5489,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u45 Z2383 45),(R Z6216 u10 10),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,(R Z7266 u10 10),Z3495,Z3495⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z5140 u39 39) u103 103),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1496 93),Z5615,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2590 49),(R Z6482 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3857,Z7543,Z3857,Z3857⟩⟩,⟨⟨Z722,Z5263,Z722,Z722⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R u56 Z2852 56),(R (R Z6774 u4 4) u11 11),(R u56 Z2852 56),(R u56 Z2852 56)⟩,⟨Z4254,(R Z7743 u98 98),Z4254,Z4254⟩⟩,⟨⟨Z990,Z5375,Z990,Z990⟩,⟨(R u109 Z2116 109),(R Z6014 u4 4),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z6972 u88 88) u98 98),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5062,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1322 28),(R (R Z5524 u39 39) u103 103),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u80 Z2476 80),(R Z6284 u11 11),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3613,(R Z7328 u11 11),Z3613,Z3613⟩⟩,⟨⟨(R u72 Z392 72),Z5177,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1528 93),Z5652,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u124 Z2663 124),(R (R Z6568 u64 64) u98 98),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z4126,(R (R Z7577 u64 64) u88 88),Z4126,Z4126⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5296,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u44 Z1823 44),Z5788,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2969 u60 60),(R Z6814 u4 4),(R Z2969 u60 60),(R Z2969 u60 60)⟩,⟨Z4314,Z7782,Z4314,Z4314⟩⟩,⟨⟨(R Z1038 u88 88),Z5401,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z2197 44),Z6052,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3207,(R Z7083 u88 88),Z3207,Z3207⟩,Z4530⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5080 u39 39) u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1407 u92 92),Z5552,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2514 113),Z6384,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,(R Z7390 u11 11),Z3649,Z3649⟩⟩,⟨⟨Z505,Z5210,Z505,Z505⟩,⟨(R u29 Z1566 29),(R (R Z5685 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u56 Z2750 56),Z6614,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨(R (R Z4159 u39 39) u103 103),(R Z7626 u64 64),(R (R Z4159 u39 39) u103 103),(R (R Z4159 u39 39) u103 103)⟩⟩,⟨⟨Z922,Z5325,Z922,Z922⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z5831 u39 39) u103 103),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2990,(R (R (R Z6847 u4 4) u64 64) u98 98),Z2990,Z2990⟩,⟨Z4366,Z7844,Z4366,Z4366⟩⟩,⟨⟨Z1117,Z5438,Z1117,Z1117⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6100 u64 64),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u124 Z3296 124),Z7165,(R u124 Z3296 124),(R u124 Z3296 124)⟩,Z4587⟩⟩,⟨⟨⟨Z281,(R (R Z5107 u39 39) u103 103),Z281,Z281⟩,⟨(R u29 Z1468 29),(R (R Z5590 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2532 49),Z6432,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3764,(R Z7509 u88 88),Z3764,Z3764⟩⟩,⟨⟨(R Z561 u76 76),Z5234,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u80 Z1642 80),Z5715,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u56 Z2789 56),Z6704,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z4206,(R Z7665 u88 88),Z4206,Z4206⟩⟩,⟨⟨Z960,Z5350,Z960,Z960⟩,⟨Z1974,(R Z5974 u4 4),Z1974,Z1974⟩,⟨(R u124 Z3034 124),(R Z6903 u10 10),(R u124 Z3034 124),(R u124 Z3034 124)⟩,Z4430⟩,⟨⟨Z1158,Z5463,Z1158,Z1158⟩,⟨(R u109 Z2323 109),Z6150,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3384,(R (R Z7217 u10 10) u98 98),Z3384,Z3384⟩,(R (R Z4624 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4687,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 Z1219 56),Z5497,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 Z2395 45),(R Z6228 u10 10),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,(R (R Z7291 u10 10) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u72 Z331 72),Z5147,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1500,Z5620,Z1500,Z1500⟩,⟨(R u113 Z2604 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3874,Z7555,Z3874,Z3874⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z5271,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1799,(R (R Z5762 u39 39) u103 103),Z1799,Z1799⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6796 u4 4) u98 98),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩,⟨Z4262,(R Z7754 u98 98),Z4262,Z4262⟩⟩,⟨⟨Z996,Z5381,Z996,Z996⟩,⟨Z2133,(R Z6022 u4 4),Z2133,Z2133⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6995 u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R (R Z4484 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5066,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1353,(R (R Z5534 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u49 Z2490 49),Z6352,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3619,(R (R Z7339 u11 11) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z434 65),Z5186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1532 93),Z5658,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2677 u120 120),Z6580,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z4136,(R (R Z7596 u64 64) u98 98),Z4136,Z4136⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5302,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1830,(R (R Z5794 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u124 Z2973 124),(R (R (R Z6819 u4 4) u88 88) u98 98),(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4322,(R Z7795 u64 64),Z4322,Z4322⟩⟩,⟨⟨(R u29 Z1044 29),Z5411,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2236 u108 108),(R Z6064 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3235 u64 64),Z7089,(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4547⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5086,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1411 u92 92),(R (R Z5561 u39 39) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2518 113),(R Z6400 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3689,(R Z7491 u98 98),Z3689,Z3689⟩⟩,⟨⟨(R Z509 u76 76),Z5217,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1580 93),Z5692,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2770,Z6660,Z2770,Z2770⟩,⟨Z4170,(R (R Z7644 u88 88) u98 98),Z4170,Z4170⟩⟩,⟨⟨Z927,(R (R Z5332 u39 39) u103 103),Z927,Z927⟩,⟨(R Z1920 u103 103),Z5842,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2999,(R Z6853 u4 4),Z2999,Z2999⟩,Z4378⟩,⟨⟨Z1128,Z5447,Z1128,Z1128⟩,⟨(R u45 Z2303 45),Z6114,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3309 124),(R (R (R Z7178 u10 10) u11 11) u98 98),(R u124 Z3309 124),(R u124 Z3309 124)⟩,(R (R Z4592 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z286 72),Z5114,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1484 93),Z5598,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2553 113),(R Z6448 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3794,(R Z7525 u98 98),Z3794,Z3794⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5239 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5723,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6738 u4 4) u98 98),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z4215,(R Z7679 u88 88),Z4215,Z4215⟩⟩,⟨⟨Z969,(R (R Z5355 u39 39) u103 103),Z969,Z969⟩,⟨Z2041,(R (R Z5982 u4 4) u88 88),Z2041,Z2041⟩,⟨Z3042,(R (R Z6931 u11 11) u64 64),Z3042,Z3042⟩,(R (R Z4439 u39 39) u103 103)⟩,⟨⟨Z1187,Z5467,Z1187,Z1187⟩,⟨(R u109 Z2328 109),Z6164,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,(R (R (R Z7228 u10 10) u88 88) u98 98),Z3455,Z3455⟩,(R (R Z4630 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27302 ok27302)
