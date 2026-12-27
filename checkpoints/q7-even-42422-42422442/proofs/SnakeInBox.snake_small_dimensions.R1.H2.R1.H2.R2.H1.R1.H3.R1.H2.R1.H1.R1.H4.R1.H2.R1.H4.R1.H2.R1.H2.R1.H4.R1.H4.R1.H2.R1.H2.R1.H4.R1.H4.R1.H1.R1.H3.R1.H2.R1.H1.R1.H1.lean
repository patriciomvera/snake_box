import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 1071986464089030764) (lf 57349)) (node (lf 1026919682161262724) (lf 109955995164736) (lf 7231952430489609371686) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 918821190502973470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 9150539933640156676168) (lf 7449944167) (lf 7449944167))) (node (node (lf 40133315338247) (lf 3260743) (lf 9076734907762302648328) (lf 40133315338247)) (node (lf 8707655931444491223180) (lf 963856087935844368) (lf 9076870048736472842308) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 1008918473160097832) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 1130533257969762312) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 100066497314832) (lf 936845489046421518) (lf 9346855575561)) (node (lf 101716973625493) (lf 963882476215304208) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 8264961095818015064110) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672243) (lf 747682760361295894) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1515669) (lf 100066497314856) (lf 828744799506333718) (lf 1515669)) (node (lf 1548459) (lf 7896026204447548293148) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 9372080995515052818484) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 138002669371472) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597575) (lf 3522847) (lf 8707493781512778776584) (lf 1597575)) (node (lf 1035923583015338118) (lf 136352529055808) (lf 101166881488952) (lf 1035923583015338118)) (node (lf 4899528773) (lf 9371864810638310735902) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365787996326) (lf 9150548943038434689100) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5033287691) (lf 3473755) (lf 9076473701182937939980) (lf 5033287691)) (node (lf 131403519221931) (lf 138546786926608) (lf 9076897092324469669996) (lf 131403519221931)) (node (lf 130856783577230) (lf 1144050653250650152) (lf 130856783577230) (lf 130856783577230)) (node (lf 1990771) (lf 137998105100300) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 138549404860432) (lf 792723704303091732) (lf 1220629)) (node (lf 65424767508503) (lf 1144037459110920208) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120868937) (lf 9371846805035894243374) (lf 8120868937) (lf 8120868937)) (node (lf 9372063017957968363734) (lf 1107970730551590934) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10478164980977407000588) (lf 810742501865848876) (lf 9076861016248450646038) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 9150485866255372320796) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 8265060179407863906358) (lf 1843297) (lf 1843297)) (node (lf 8523817025) (lf 936849887965347896) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 747672309632122888) (lf 4630814725)) (node (lf 3020251147) (lf 963882476215304259) (lf 134152230699078) (lf 3020251147)) (node (lf 128107132035269) (lf 918828887084204072) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 9372062998708729348180) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049483) (lf 3457393) (lf 1107982274752593932) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 918833285130780688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 963864884029161516) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389300) (lf 85221681184782) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14295408773) (lf 107212853215260) (lf 1071953478270435348) (lf 14295408773)) (node (lf 135801968320663) (lf 1008892084880736284) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 7379517383576880857140) (lf 1810643) (lf 1810643)) (node (lf 991337) (lf 1071946881670430756) (lf 991337) (lf 991337))) (node (node (lf 12819095695) (lf 954858789453594670) (lf 7231952429390097743908) (lf 12819095695)) (node (lf 1564735) (lf 9371954881531346681884) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1008916274136809536) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 1062957274601717828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 9002839845076273135624) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 1135024762163740739) (lf 8560226100085774745656) (lf 11068532865973856010252)) (node (lf 1679437) (lf 1116992771199516712) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1130485978969063432) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25839664226311) (lf 3473789) (lf 675618014128947214) (lf 25839664226311)) (node (lf 31339638579237) (lf 109955995140112) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319253) (lf 9150593961442522431532) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461493) (lf 1130504671472320532) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159251) (lf 89620801388574) (lf 738672806958759958) (lf 12282159251)) (node (lf 66524816023593) (lf 8264925057125391384604) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321693) (lf 9371846808334429126708) (lf 6510321693) (lf 6510321693)) (node (lf 1007731) (lf 1130533259983028262) (lf 1007731) (lf 1007731))) (node (node (lf 1351717) (lf 1144013272338382900) (lf 1107975676206039076) (lf 1351717)) (node (lf 17114325151) (lf 783713200876404766) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 1117010363385823296) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 138005084799046) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3326231) (lf 1108015258624950299) (lf 155655)) (node (lf 30239724199943) (lf 116559171977280) (lf 882796791127900198) (lf 30239724199943)) (node (lf 117111747289221) (lf 1116979577060065310) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 9298122893429356281928) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740061023700435124228) (lf 3391821) (lf 9076861008551869251592) (lf 9740061023700435124228)) (node (lf 1433647) (lf 1144000075715018768) (lf 1107999865461932102) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1008922871206674472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 1130537656016338952) (lf 17114718383) (lf 17114718383))) (node (node (lf 1224988445433233416) (lf 109962102112272) (lf 8560172033800502018062) (lf 1224988445433233416)) (node (lf 134702322458773) (lf 1144026463994478608) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 918829986595995694) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672215) (lf 828747553654112278) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1269787) (lf 112161125400616) (lf 7674728322658879438870) (lf 1269787)) (node (lf 1564843) (lf 900805692213428252) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1008906378532094006) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388927) (lf 129754184507500) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335443) (lf 3309861) (lf 675614715594063880) (lf 1335443)) (node (lf 22542605918217) (lf 139648916504640) (lf 1071957878195994680) (lf 22542605918217)) (node (lf 44535120453641) (lf 9298113863140357341214) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032777) (lf 9298167931624653324364) (lf 8121032777) (lf 8121032777))) (node (node (lf 13624254603) (lf 3162467) (lf 738667309400621068) (lf 13624254603)) (node (lf 105015240155279) (lf 963864884028997648) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388905489) (lf 7895990184446622285868) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 1130533258238197772) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 734173611149213724) (lf 7674584206371291693076) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 6346391615862070296604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248285167688) (lf 9298077843139431333934) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 2039929) (lf 96768030367780) (lf 2039929) (lf 2039929))) (node (node (lf 10537312397) (lf 900814494413422636) (lf 747687702794911780) (lf 10537312397)) (node (lf 4094074909) (lf 7896125283639350624284) (lf 4094074909) (lf 4094074909)) (node (lf 15101321425) (lf 9298113876334496874550) (lf 15101321425) (lf 15101321425)) (node (lf 1024121) (lf 1062950677531951160) (lf 1024121) (lf 1024121)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 96766150623240) (lf 13221568645)) (node (lf 11745468587) (lf 1135019267223158860) (lf 1099005864239333480) (lf 11745468587)) (node (lf 127557309112516) (lf 1008901980485435432) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906726091) (lf 9372062999808240975958) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3309941) (lf 8707691942095406694412) (lf 112711552835717)) (node (lf 11879694508) (lf 1116991671687872528) (lf 11879694508) (lf 11879694508)) (node (lf 16309215443) (lf 1144008871808335916) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 1071941932995690510) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117110136283269) (lf 918820090991370268) (lf 882786895523250196) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 6715389547731715719196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 900818886352961588) (lf 1827027) (lf 1827027)) (node (lf 136905775554793) (lf 138000521805862) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1843359) (lf 1135002771931029550) (lf 8707691955289546227748) (lf 1843359)) (node (lf 8523358271) (lf 819741997224230942) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 954875276826345536) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 1098986071620747332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 8707745983091911983112) (lf 2617434119)) (node (lf 130303739125901) (lf 1135030264486920288) (lf 936856480001867844) (lf 130303739125901)) (node (lf 59928820162573) (lf 116553870213160) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 96767426232328) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961448974183116652550) (lf 3383707) (lf 6789140487533087719438) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 123151745286160) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 6715425586424339398702) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150688575524852891828) (lf 137998641971220) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14429708439) (lf 900827138461597726) (lf 9002749780780306956310) (lf 14429708439)) (node (lf 12416639157) (lf 7379508363183486566428) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 9298077846437966217268) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 1107976778201088038) (lf 2056435) (lf 2056435))) (node (node (lf 55528894341157) (lf 900819991971561526) (lf 9002947946860493013028) (lf 55528894341157)) (node (lf 581699) (lf 810734798640676894) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1135030259721961536) (lf 6778560549) (lf 6778560549)) (node (lf 3244303) (lf 1130531063778312272) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3473693) (lf 1099009161364930670) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 117653516083264) (lf 936839987327451174) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 7896107270340352737310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 9371954905720602493000) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205152083120300038) (lf 3244369) (lf 639588117598289932) (lf 9740205152083120300038)) (node (lf 61026049777679) (lf 954849988058529808) (lf 1099008059235991622) (lf 61026049777679)) (node (lf 14027415695) (lf 1008923970718318632) (lf 14027415695) (lf 14027415695)) (node (lf 7449976913) (lf 698139315498287116) (lf 7449976913) (lf 7449976913))) (node (node (lf 1543675923) (lf 116559171977232) (lf 1071934784022298638) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1135023662652096528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510272597) (lf 1116988373153087534) (lf 6510272597) (lf 6510272597)) (node (lf 136905775308983) (lf 137998776188950) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 221195) (lf 116561319460904) (lf 936831191234428950) (lf 221195)) (node (lf 1466523) (lf 1008892084880932892) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 7527172402059630149686) (lf 1843423) (lf 1843423)) (node (lf 1148555359906676926) (lf 134152231018612) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 7231862342004387381256) (lf 1409359877)) (node (lf 57727112241161) (lf 963880277192015907) (lf 936856486444400708) (lf 57727112241161)) (node (lf 5436416069) (lf 9371909846634584522782) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 9372081008709192351820) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 15944059559947) (lf 3211625) (lf 792724803277864972) (lf 15944059559947)) (node (lf 131403384971407) (lf 1144008871808172048) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436416017) (lf 7896017206044386557996) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 698139315632504846) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 774704902311346204) (lf 9076536755975767752724) (lf 10182981059645083369476)) (node (lf 105015777091751) (lf 7822131141761518780444) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 9298122879135705120814) (lf 761931) (lf 761931)) (node (lf 8121147497) (lf 90164651393051) (lf 8121147497) (lf 8121147497))) (node (node (lf 103914386137229) (lf 963864884028997667) (lf 882802294994272292) (lf 103914386137229)) (node (lf 8389107741) (lf 9371864809538799108124) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 9371909859828724056118) (lf 942181) (lf 942181)) (node (lf 8389402689) (lf 1130537659237564472) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 1071953477465128968) (lf 11074183301)) (node (lf 15772016811) (lf 1144026468625399884) (lf 8560172056890246201400) (lf 15772016811)) (node (lf 1044949476249731208) (lf 954862082686615592) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 9372081019704308629600) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 3309943) (lf 936825693676290060) (lf 918828891447050372)) (node (lf 3691421747) (lf 900819985864507408) (lf 3691421747) (lf 3691421747)) (node (lf 5704933397) (lf 7822338316140471222316) (lf 5704933397) (lf 5704933397)) (node (lf 139104664576181) (lf 1130485979774369812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836371475) (lf 1116978477548462108) (lf 936830091722801172) (lf 47830836371475)) (node (lf 35737953558581) (lf 8264916049926136627228) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 1008905279020466228) (lf 1728715) (lf 1728715)) (node (lf 136905708437736) (lf 1130511269750145062) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 303139) (lf 918833290969448500) (lf 8560172045895129923620) (lf 303139)) (node (lf 4228243487) (lf 1008893184392364062) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 1135019264605519936) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 114359611818054) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 936823494653034504) (lf 10134560903)) (node (lf 103915728511117) (lf 1144050655733727352) (lf 1098986069003124804) (lf 103915728511117)) (node (lf 100344827885064449117683724) (lf 138546787123240) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930401964) (lf 882790748243132424) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938911371) (lf 85766403489808) (lf 8560027918612425900046) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 918844280247222288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 8264952088618760306734) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440148023) (lf 1130533258775068692) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7896026205551422750854) (lf 963857187447529502) (lf 9076545764274534137878) (lf 7896026205551422750854)) (node (lf 136351858475188) (lf 8264952078723155656732) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101305037) (lf 9371900851529957670964) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 101166881923128) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 963870386754863158) (lf 882802295128490022) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 9150395795362336374814) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 1144052852273938496) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 1130538760359821392) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 792710509358055432) (lf 1597573)) (node (lf 127005338427527) (lf 123151745310784) (lf 1098969576328708134) (lf 127005338427527)) (node (lf 12027736542807803314182) (lf 7822338308443889827870) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 8265096220299510841420) (lf 15638257831) (lf 15638257831))) (node (node (lf 109960357789828) (lf 3277145) (lf 8707529812508821061644) (lf 109960357789828)) (node (lf 11142328850567594852366) (lf 1144001175226662928) (lf 9003056057440805912656) (lf 11142328850567594852366)) (node (lf 130856783577290) (lf 1117015860944044072) (lf 130856783577290) (lf 130856783577290)) (node (lf 7315726417) (lf 96766419492876) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013723795) (lf 123151745310736) (lf 6051207677487115059220) (lf 12013723795)) (node (lf 31339772796967) (lf 1135024762163740688) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967255) (lf 7896107279136445759534) (lf 8120967255) (lf 8120967255)) (node (lf 140204310323415) (lf 1130533258909286422) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269899) (lf 136350381572136) (lf 1098960780235685910) (lf 1269899)) (node (lf 2056347) (lf 7527172387765978988572) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 9150485880549023481910) (lf 14967038111) (lf 14967038111)) (node (lf 8523849825) (lf 882806692436803640) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 8707601867903835865096) (lf 2483134469)) (node (lf 57728185999369) (lf 1144024264971190339) (lf 114361021104198) (lf 57728185999369)) (node (lf 57729259970569) (lf 9298275992726942973982) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 9150593983432754987092) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217707533) (lf 3162479) (lf 936845488912203788) (lf 42334217707533)) (node (lf 8781505959783715651750) (lf 1116988373152940048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206733) (lf 9297978762848117375020) (lf 15101206733) (lf 15101206733)) (node (lf 66528305913909) (lf 738668412469018638) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537312389) (lf 819744752848519196) (lf 828759098391986196) (lf 10537312389)) (node (lf 100617327796375) (lf 774704900767809564) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 9371954891426951331886) (lf 680011) (lf 680011)) (node (lf 8121147449) (lf 936838892849070116) (lf 8121147449) (lf 8121147449))) (node (node (lf 10551816850382935736334) (lf 810743601377476654) (lf 1062946280089419812) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 9298122869240100470812) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 9372080996614564446262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 794689) (lf 138001863196740) (lf 794689) (lf 794689)))) (node (node (node (lf 1105927) (lf 3277113) (lf 828737102924939272) (lf 1105927)) (node (lf 11068316684945203691532) (lf 1135023667417153620) (lf 1044936275599605816) (lf 11068316684945203691532)) (node (lf 1679563) (lf 1144013269854748712) (lf 1679563) (lf 1679563)) (node (lf 7315497005) (lf 698136016694919176) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 3219847) (lf 9076861010750892507148) (lf 1171471)) (node (lf 12282388627) (lf 1008906378532012048) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 9371864818334892130348) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 96767426330644) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10256777031044682629126) (lf 1144000075715338268) (lf 9076861015148939018260) (lf 10256777031044682629126)) (node (lf 66524816023607) (lf 6715398554930970476572) (lf 66524816023607) (lf 66524816023607)) (node (lf 1663131) (lf 7527172400960118521908) (lf 1663131) (lf 1663131)) (node (lf 136905708339384) (lf 1130517866820010022) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1351843) (lf 963869287243235380) (lf 1044925280483328036) (lf 1351843)) (node (lf 12819292319) (lf 7527046288075924013086) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1117009263874179136) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 129752774836294) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 1098953083654291464) (lf 11208417415)) (node (lf 130303739076749) (lf 810733698323546128) (lf 9076734940747651481668) (lf 130303739076749)) (node (lf 130306155323595) (lf 1008916274136809512) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735087) (lf 1130517864806744072) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671480967) (lf 94568939094032) (lf 792724803412082702) (lf 10671480967)) (node (lf 134702591025331) (lf 1117002666804314128) (lf 134702591025331) (lf 134702591025331)) (node (lf 6376054807) (lf 819750793988456494) (lf 6376054807) (lf 6376054807)) (node (lf 113039213253971786519461942) (lf 1130537656821645332) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1237129) (lf 1134993975838007326) (lf 936845489583292438) (lf 1237129)) (node (lf 417835) (lf 819740898383806492) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 9150593965840568942644) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703836) (lf 11812429894) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905692565637) (lf 1135007172595253302) (lf 1062946280223637542) (lf 125905692565637)) (node (lf 97926681115943860034904130) (lf 7896026205547059920926) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 9298077857433082495048) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 1099005862830047336) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90117) (lf 3211543) (lf 1130534364192292972) (lf 90117)) (node (lf 8412526040113556504708) (lf 109964249595968) (lf 828753595599355942) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 954849988058808350) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 9298113886230101524552) (lf 7986815079) (lf 7986815079))) (node (node (lf 22541129293829) (lf 3293511) (lf 8707908112678497615880) (lf 22541129293829)) (node (lf 8707709976289488486540) (lf 1008892084880637968) (lf 1044949469739221062) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 1135019264605519912) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 1071941932593037320) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898509) (lf 10939269136) (lf 1044931880103510030) (lf 44531361898509)) (node (lf 134702591025317) (lf 1008918473160097808) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 9150404811357684154414) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538391) (lf 1130494776001740822) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12416360585) (lf 10939269160) (lf 9002839852772854530070) (lf 12416360585)) (node (lf 1548443) (lf 8264961085922410414108) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 900819985864589366) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 127555161251944) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204363) (lf 3178789) (lf 792711608869699592) (lf 1204363)) (node (lf 1035927981061849222) (lf 138549404860480) (lf 936849889374634040) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 7896161313535881281566) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 9298122895628379537484) (lf 1908841) (lf 1908841))) (node (node (lf 80396297311661228071944203) (lf 3539291) (lf 6125057699778824273932) (lf 80396297311661228071944203)) (node (lf 105015240155303) (lf 810742494416699408) (lf 105015240155303) (lf 105015240155303)) (node (lf 130856783528078) (lf 1144052852273938472) (lf 130856783528078) (lf 130856783528078)) (node (lf 7986913395) (lf 1044920335097200652) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465171) (lf 138546787147792) (lf 6789140490831622602772) (lf 29139004465171)) (node (lf 30239992635415) (lf 1135043453861691408) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967241) (lf 7896125293534955274286) (lf 8120967241) (lf 8120967241)) (node (lf 9372063017957968363702) (lf 1130538756467507222) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10478164998020038606868) (lf 819749701120606252) (lf 792724804888477732) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 9298059818845317169180) (lf 4362575901) (lf 4362575901)) (node (lf 6510338129) (lf 9150503894947532996662) (lf 6510338129) (lf 6510338129)) (node (lf 1040481) (lf 1130517868027969592) (lf 1040481) (lf 1040481)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 8560036922513145774088) (lf 9463472261)) (node (lf 7181017131) (lf 1008918479804039244) (lf 135251742343238) (lf 7181017131)) (node (lf 114912455598217) (lf 1008900880973791272) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 9372081013107238862932) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093899) (lf 3482023) (lf 7231952416195958210572) (lf 112710479093899)) (node (lf 11879694508) (lf 954862082686615568) (lf 11879694508) (lf 11879694508)) (node (lf 5839167571) (lf 1008900880973955116) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187077582258228) (lf 137998239318030) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14295670933) (lf 900809546141335580) (lf 1098975076034707476) (lf 14295670933)) (node (lf 7010591510958326464662) (lf 1134992876326158364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 7822239241346715402292) (lf 1810635) (lf 1810635)) (node (lf 8121032761) (lf 1098968479434702884) (lf 8121032761) (lf 8121032761))) (node (node (lf 14966841503) (lf 1008901984982138926) (lf 828752496087728164) (lf 14966841503)) (node (lf 4362592311) (lf 9298275991627431346204) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 1117002666804314176) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 1130533261996294212) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543626759) (lf 3506491) (lf 882780298453483528) (lf 1543626759)) (node (lf 97318390292645) (lf 1144031961552699427) (lf 9002947957855609290808) (lf 97318390292645)) (node (lf 44535388921925) (lf 1144014369366392872) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590605) (lf 738675560167014408) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 25840603766799) (lf 3506557) (lf 9076473702282449567758) (lf 25840603766799)) (node (lf 31339638579221) (lf 112155286831120) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 9298167914032467279916) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 882790749048438804) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429642899) (lf 86865915412510) (lf 7674584207470803320854) (lf 14429642899)) (node (lf 11511308769138242404404) (lf 9150368772665060474908) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6241820749) (lf 7896125296833490157620) (lf 6241820749) (lf 6241820749)) (node (lf 1007723) (lf 1071947981182058534) (lf 1007723) (lf 1007723))) (node (node (lf 29140078370853) (lf 100066497396790) (lf 8560226089090658467876) (lf 29140078370853)) (node (lf 4362575929) (lf 7379481342685233922078) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 1135024762163740736) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 135250333057094) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286727) (lf 3375389) (lf 1108015261108060268) (lf 286727)) (node (lf 56628540203047) (lf 116553870237760) (lf 8560172046994641551398) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 1134993975837982750) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 9371909869724328706120) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205138888510980100) (lf 3457357) (lf 9076870015751124008968) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 86865713807376) (lf 1062977062656868422) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 1117009263874179112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 1107970729612066824) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1225023080250851340) (lf 109964249595920) (lf 936826793187917838) (lf 1225023080250851340)) (node (lf 6936804533563976614036) (lf 963886874261880848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135254360342678) (lf 954858784151830574) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204444672183) (lf 1130504671606538262) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 237595) (lf 112163272884264) (lf 8560172038198548529174) (lf 237595)) (node (lf 1564827) (lf 918820090991345692) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1116992771199598646) (lf 6376054815) (lf 6376054815)) (node (lf 1148555360443678942) (lf 138004548419692) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 6125057697579801018376) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 139646432993344) (lf 1098979475960266808) (lf 57727112241189)) (node (lf 7047028807) (lf 9371900839435329765406) (lf 7047028807) (lf 7047028807)) (node (lf 8121032745) (lf 9371954907919625748556) (lf 8121032745) (lf 8121032745))) (node (node (lf 11476787339) (lf 3195235) (lf 7674584201973245181964) (lf 11476787339)) (node (lf 131403519221903) (lf 1008900880973791248) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223437) (lf 8264925065921484406828) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 1071941932861472780) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801122309) (lf 711654507528044572) (lf 8560027921910960783380) (lf 46732801122309)) (node (lf 93696104730989123407855638) (lf 711654507326717980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248956272712) (lf 8265096203806836424750) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121147509) (lf 138000521789476) (lf 8121147509) (lf 8121147509))) (node (node (lf 12684861581) (lf 918828892922937388) (lf 7674593222366639472676) (lf 12684861581)) (node (lf 8389107765) (lf 8265060165114212745244) (lf 8389107765) (lf 8389107765)) (node (lf 15101305041) (lf 9371900852629469298742) (lf 15101305041) (lf 15101305041)) (node (lf 8389599297) (lf 1130533261190987832) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 936845488643768328) (lf 10000375941)) (node (lf 11611234443) (lf 1135019264605519939) (lf 1108015262517346412) (lf 11611234443)) (node (lf 114362699776136) (lf 1135002771930857512) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040943819) (lf 9372081014206750490710) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552966797) (lf 3211639) (lf 9002839847275296391180) (lf 112711552966797)) (node (lf 1450158) (lf 1135006070465789968) (lf 1450158) (lf 1450158)) (node (lf 14430134419) (lf 7527172396562072010796) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320661) (lf 1130534357884059662) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7822230220957683957892) (lf 963856087935901724) (lf 7674728321559367811092) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 774704902110019612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 918833285130879028) (lf 1827019) (lf 1827019)) (node (lf 136905775554745) (lf 828753601303609382) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1843357) (lf 819754099167117364) (lf 9002839860469435924516) (lf 1843357)) (node (lf 4228309039) (lf 86865713889310) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 963882476215304256) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1130537660042870852) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3473729) (lf 8781532959386884407304) (lf 4764917767)) (node (lf 103915728511141) (lf 1144037461594194016) (lf 1044942872669372484) (lf 103915728511141)) (node (lf 59928551661581) (lf 117653516058664) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 138000521560072) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9961448981879765196810) (lf 3408255) (lf 7231862345302922264590) (lf 9961448981879765196810)) (node (lf 64325255864357) (lf 136347495432208) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 810743594733699118) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298262528114529304756) (lf 1044920335634071572) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282159239) (lf 918823944785068062) (lf 9076536757075279380502) (lf 12282159239)) (node (lf 136901614297269) (lf 7527082315773431414812) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241755165) (lf 9371864822732938641460) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 1130538757541249062) (lf 2056427) (lf 2056427))) (node (node (lf 88253503491431971867082756) (lf 918834390481076278) (lf 9076734923155465437220) (lf 88253503491431971867082756)) (node (lf 614467) (lf 7379508364282998194206) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1144037459110920256) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 1062963871671484496) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3490077) (lf 1130537662861443182) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 117660831105088) (lf 1044926379994955814) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 9150485867354883948574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 9298276015816687157320) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205152083120300036) (lf 3539285) (lf 8559928838321111941132) (lf 9740205152083120300036)) (node (lf 11142112669538808283150) (lf 1008893184392282128) (lf 1108015258624950342) (lf 11142112669538808283150)) (node (lf 14966988943) (lf 1117010363385823272) (lf 14966988943) (lf 14966988943)) (node (lf 909417) (lf 738675560435449868) (lf 909417) (lf 909417))) (node (node (lf 82814444134824463330082835) (lf 117658683621392) (lf 1098956382189174798) (lf 82814444134824463330082835)) (node (lf 9002857884217955877012) (lf 1144030862041055248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167561) (lf 1135002771931004974) (lf 5839167561) (lf 5839167561)) (node (lf 140204310421719) (lf 1044920335768289302) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1286299) (lf 117660831105064) (lf 1044917583901933590) (lf 1286299)) (node (lf 2056371) (lf 1116978477548437532) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 7822320307239519846454) (lf 17114603743) (lf 17114603743)) (node (lf 9408965512754617893054) (lf 138005085290612) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 738665110377365512) (lf 2483101701)) (node (lf 31338833158153) (lf 963880284506996808) (lf 1044942877501489220) (lf 31338833158153)) (node (lf 57729796874309) (lf 9150593953745941037086) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 9150548947436481200212) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 24740957888523) (lf 3260777) (lf 828759097855115276) (lf 24740957888523)) (node (lf 105015105872015) (lf 95661806960656) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223377) (lf 8264952087519248678956) (lf 6510223377) (lf 6510223377)) (node (lf 68727329415221) (lf 1130485979371716622) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537312403) (lf 783712101566103580) (lf 792724803814735892) (lf 10537312403)) (node (lf 101717107859607) (lf 7895918118056491204636) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 9371909855430677545006) (lf 1007709) (lf 1007709)) (node (lf 991351) (lf 90170355925028) (lf 991351) (lf 991351))) (node (node (lf 8117414155484147122316) (lf 1008900885470511148) (lf 96768029671460) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 8265096193911231774748) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 9150593966940080570422) (lf 827459) (lf 827459)) (node (lf 991329) (lf 1107986673805738040) (lf 991329) (lf 991329)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 1098975075229401096) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 963886874261880867) (lf 8707746009480191049784) (lf 8633859947400709554314)) (node (lf 1663051) (lf 963869282075574312) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 9372081032898448162936) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828892453707914) (lf 3342711) (lf 1044912086343794700) (lf 918828892453707914)) (node (lf 12282405043) (lf 918834384642424848) (lf 12282405043) (lf 12282405043)) (node (lf 7852433477) (lf 7896125292435443646508) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028069) (lf 738675560972320788) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 30238650327047) (lf 1134996726765027356) (lf 1044916484390305812) (lf 30238650327047)) (node (lf 31339772813353) (lf 9150359765465805717532) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 1116991671687970868) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933496) (lf 91269867552806) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 319523) (lf 918833285130903604) (lf 8707745998485074772004) (lf 319523)) (node (lf 8523341871) (lf 1134993975837786142) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 1144026463994478656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 138002668585030) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 1044909887320539144) (lf 11208302727)) (node (lf 130304812916909) (lf 1144052854756982908) (lf 1107993268392083524) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 139646432968744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 1130511267736879112) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480971) (lf 89620801110032) (lf 8781388847497343172622) (lf 10671480971)) (node (lf 93091568025198314593337380) (lf 954873077803057168) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 9150395804158429397038) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975260727) (lf 1071941933398343700) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1237141) (lf 1008895937332641822) (lf 828759098526203926) (lf 1237141)) (node (lf 499763) (lf 9150395794262824747036) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 8265105214304626065460) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527069) (lf 138001058758712) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 96768163889190) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 819741997895434270) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 7822338331533634011208) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 1062977065811017832) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 7231754255613330292744) (lf 1138823)) (node (lf 127005875298439) (lf 123158389325888) (lf 1107976775717666854) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 7896125284738862252062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 9150539935839179931724) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 3293529) (lf 6051207673089068548108) (lf 1138699)) (node (lf 11142328850567594819598) (lf 100059182333968) (lf 9076861048134287851600) (lf 11142328850567594819598)) (node (lf 122059750981774) (lf 1135030259721961512) (lf 122059750981774) (lf 122059750981774)) (node (lf 893009) (lf 138000521592844) (lf 893009) (lf 893009))) (node (node (lf 14161207443) (lf 123158389325840) (lf 792716007721582612) (lf 14161207443)) (node (lf 34638441930775) (lf 1144031961552699408) (lf 34638441930775) (lf 34638441930775)) (node (lf 8120885321) (lf 8265042160611307880494) (lf 8120885321) (lf 8120885321)) (node (lf 140204310323383) (lf 1130534358420930582) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286173) (lf 138549404860456) (lf 1107967979624644630) (lf 1286173)) (node (lf 9224227824150015983770) (lf 7822320292945868685340) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2089183) (lf 9298059833138968330294) (lf 2089183) (lf 2089183)) (node (lf 8523849793) (lf 1130511270958104632) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 792724803009429512) (lf 4630618117)) (node (lf 10920940888539839889416) (lf 1144024269602144328) (lf 127555160834118) (lf 10920940888539839889416)) (node (lf 7047094345) (lf 9372062969021915398174) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129425608) (lf 9298167936022699835476) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42334217805837) (lf 3244399) (lf 1044931879969292300) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 1135002771930857488) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206729) (lf 900814488306450476) (lf 15101206729) (lf 15101206729)) (node (lf 68727329300533) (lf 96767426281486) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147990677) (lf 819740898585133084) (lf 96766955929620) (lf 12147990677)) (node (lf 135801968418983) (lf 85766202261532) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007699) (lf 9298276001523035996206) (lf 1007699) (lf 1007699)) (node (lf 991349) (lf 1130517866685792292) (lf 991349) (lf 991349))) (node (node (lf 10551960982613777399830) (lf 95668450885678) (lf 1071953479344177188) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 9371909845535072895004) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 918844280247222336) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1130517868833275972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3309881) (lf 7674674271766769500168) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 1144030864524427348) (lf 1062950674377523256) (lf 11068532865973856059428)) (node (lf 15772262603) (lf 100059853537320) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 698139315229851656) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17043571204107) (lf 3375485) (lf 6051198666989325418510) (lf 17043571204107)) (node (lf 16308953267) (lf 1116992771199516688) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 7896161321232462676012) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205941) (lf 96766956363796) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10256777044238822162438) (lf 89620801191966) (lf 6125057705276382412822) (lf 10256777044238822162438)) (node (lf 66524279136297) (lf 783712101364776988) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956932425629850) (lf 7822320306140008218676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905574121656) (lf 1044926383417786406) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1368227) (lf 1008905283517022260) (lf 1062939679261245476) (lf 1368227)) (node (lf 17114325175) (lf 7822194193255813709854) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1135023662652096576) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 138004547862598) (lf 3293449) (lf 3293449)))) (node (node (node (lf 747680011046158471) (lf 3162439) (lf 1107960283043250184) (lf 747680011046158471)) (node (lf 130304812884109) (lf 819740897712504848) (lf 9003074065242245660740) (lf 130304812884109)) (node (lf 112713566560397) (lf 1117002666804314152) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538450182190) (lf 1044920334828765192) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 11745222791) (lf 94562496643088) (lf 747675608167006222) (lf 11745222791)) (node (lf 134702322573477) (lf 1135017065582231568) (lf 134702322573477) (lf 134702322573477)) (node (lf 7986667591) (lf 7379517380278345973806) (lf 7986667591) (lf 7986667591)) (node (lf 113038991888536552793096246) (lf 1107970730417373204) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1515671) (lf 94568939094056) (lf 1044931880640380950) (lf 1515671)) (node (lf 94905178124558540946620442) (lf 7379517370382741323804) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 9298167918430513791028) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054703804) (lf 16845766726) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 810742502000967812) (lf 1144014371850010678) (lf 1071953479478394918) (lf 810742502000967812)) (node (lf 97926090784102505085681668) (lf 9150404802561591132190) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 9371864833728054919240) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 1130537662458789992) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 1099008061853302892) (lf 155653)) (node (lf 1368103) (lf 112161125400640) (lf 8560118003799113007142) (lf 1368103)) (node (lf 112713432342661) (lf 963857187447767070) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 9371900862525073948744) (lf 7047274567) (lf 7047274567))) (node (node (lf 40133315338245) (lf 3342663) (lf 8781695088973470040072) (lf 40133315338245)) (node (lf 8707709974640019669132) (lf 1116978477548142608) (lf 1062963868517138502) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 1144026463994478632) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452463) (lf 1130534357481406472) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898505) (lf 4496818192) (lf 828740401459822606) (lf 44531361898505)) (node (lf 134702591025301) (lf 1117004865827602448) (lf 134702591025301) (lf 134702591025301)) (node (lf 135254830145746) (lf 9297978763947629002798) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905775538359) (lf 96767426347030) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1515657) (lf 109962102112296) (lf 9076626829067826954262) (lf 1515657)) (node (lf 2056381) (lf 9150404801462079504412) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 918834384642506806) (lf 8523620447) (lf 8523620447)) (node (lf 8523800687) (lf 127555160989800) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1335435) (lf 3195173) (lf 792714907404632072) (lf 1335435)) (node (lf 8486322024707295297670) (lf 138546787147840) (lf 1044936280431722552) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 8265096195010743402526) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274537) (lf 9371909871923351961676) (lf 7047274537) (lf 7047274537))) (node (node (lf 9597722763) (lf 3318163) (lf 792723703766220812) (lf 9597722763)) (node (lf 97318524477583) (lf 94562295316496) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 6715398563727063498796) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 1130531059214909452) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509587) (lf 139648916504592) (lf 7231862348601457147924) (lf 46731190509587)) (node (lf 65424633159703) (lf 1144050653250650128) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449786155080) (lf 8265060175009817395246) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9150697582724241866934) (lf 747687708499165220) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164998020038606860) (lf 94568939257900) (lf 6789149506826970382372) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 9371846795140289593372) (lf 8389140541) (lf 8389140541)) (node (lf 6510321745) (lf 9298077847537477845046) (lf 6510321745) (lf 6510321745)) (node (lf 1040449) (lf 1044936279022436408) (lf 1040449) (lf 1040449)))) (node (node (node (lf 10000343173) (lf 3408175) (lf 828759097586679816) (lf 10000343173)) (node (lf 3154468875) (lf 1117004868713644108) (lf 1044949474571255888) (lf 3154468875)) (node (lf 128106595131529) (lf 819750793317302312) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960523) (lf 9298167937122211463254) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293049477) (lf 3195253) (lf 828739301948194828) (lf 95118293049477)) (node (lf 11879694508) (lf 963869282075574288) (lf 11879694508) (lf 11879694508)) (node (lf 14430150867) (lf 1116987273641459756) (lf 14430150867) (lf 14430150867)) (node (lf 112434528969722038816768052) (lf 1044920335231418382) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117108525670533) (lf 900827138327379996) (lf 7231952420594004721684) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 6420241642551826022428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 8264961099116549947444) (lf 2056413) (lf 2056413)) (node (lf 991289) (lf 1107975678689460260) (lf 991289) (lf 991289))) (node (node (lf 8191210140077751713934) (lf 1008913530592428078) (lf 7674674287159932289060) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 9372062967922403770396) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 1135017065582231616) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 1071964473856475204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 7674728314962298044424) (lf 2617368583)) (node (lf 97318390292621) (lf 1144031966183538774) (lf 9003074058645175894072) (lf 97318390292621)) (node (lf 59928820162629) (lf 109955995140136) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 747682759421771784) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603750411) (lf 3539325) (lf 6125057700878335901710) (lf 25840603750411)) (node (lf 29140480991253) (lf 116553870213136) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 9371954890327439704108) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 1130511268542185492) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671546503) (lf 107212987432990) (lf 8560027923010472411158) (lf 10671546503)) (node (lf 11511308765289750364200) (lf 9297942725255005323292) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389369941) (lf 8265060178308352278580) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 1098969578946330662) (lf 2072827) (lf 2072827))) (node (node (lf 24741763391493) (lf 100060054945846) (lf 8707800041680603316260) (lf 24741763391493)) (node (lf 1441187619047702584) (lf 7895990176750040891422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1144031961552699456) (lf 7852564549) (lf 7852564549)) (node (lf 3162383) (lf 138005219033158) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3391773) (lf 1108015258960576620) (lf 548871)) (node (lf 88858040197222780681601030) (lf 116561319460928) (lf 8707745999584586399782) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 1144001175226941470) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927719) (lf 9150593976835685220424) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605864921497911300) (lf 3539277) (lf 6051171644292049518604) (lf 79791760605864921497911300)) (node (lf 61026049810447) (lf 900806791724777488) (lf 1071984262045827142) (lf 61026049810447)) (node (lf 8707854109071898132620) (lf 1135023662652096552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 1130538755527983112) (lf 7449976937) (lf 7449976937))) (node (node (lf 1225023080250851336) (lf 112161125400592) (lf 1044913185855422478) (lf 1225023080250851336)) (node (lf 9002857885867424759972) (lf 1008922871206674448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135254830145686) (lf 963865983540789294) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905775440087) (lf 882790749182656534) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 253979) (lf 116553870016547) (lf 8707745990788493377558) (lf 253979)) (node (lf 2056383) (lf 954848888547180572) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 1135007169977516086) (lf 8523603999) (lf 8523603999)) (node (lf 1148555360443678910) (lf 130853696135278) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1089541) (lf 3162407) (lf 792723703497785352) (lf 1089541)) (node (lf 31338833174537) (lf 139651063988288) (lf 1107986675215024184) (lf 31338833174537)) (node (lf 4899528713) (lf 9150548917749667250206) (lf 4899528713) (lf 4899528713)) (node (lf 7047028777) (lf 9298276018015710412876) (lf 7047028777) (lf 7047028777))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 8560027917512914272268) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 1116987273641295888) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 810742495222071340) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 1098963530625744908) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931262867980292) (lf 89620666974236) (lf 8707601874500905631764) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 7379409283991684235292) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956256328) (lf 9150539919346505515054) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147509) (lf 828752501791981604) (lf 8121147509) (lf 8121147509))) (node (node (lf 14832345229) (lf 918841537910636588) (lf 8560036937906308562980) (lf 14832345229)) (node (lf 4094009373) (lf 9150503880653881835548) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 9150548930943806783542) (lf 123709958095056) (lf 123709958095056)) (node (lf 1024097) (lf 1071957876786708536) (lf 1024097) (lf 1024097)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 1044931879700856840) (lf 11074117765)) (node (lf 15772000427) (lf 1144026466477916236) (lf 882806686732550200) (lf 15772000427)) (node (lf 127556839309448) (lf 98960341893160) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040943787) (lf 9298276029010826690656) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907278172292) (lf 3252619) (lf 882782497476739084) (lf 774704907278172292)) (node (lf 1450156) (lf 1144013269854748688) (lf 1450156) (lf 1450156)) (node (lf 8929188018558074372242) (lf 7822320301741961707564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320629) (lf 1098963530759962638) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 8560172037099036901396) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7379472334386467536924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 954862082686713908) (lf 2056415) (lf 2056415)) (node (lf 136905775456441) (lf 1130504672680280102) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15033680028) (lf 98966985769012) (lf 882795691616272420) (lf 15033680028)) (node (lf 4228309023) (lf 900806791724859422) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1008918473160097856) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 1107993270875504708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 9002893888271801679880) (lf 4765048839)) (node (lf 97318390243469) (lf 1144037463741677664) (lf 1062957271447289924) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 123151745286184) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 828747552714588168) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961448981879765196806) (lf 10939293736) (lf 738668408912248846) (lf 9961448981879765196806)) (node (lf 64325255864341) (lf 138546787123216) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 7379508373079091216430) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 1130531059751780372) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 918821190502998046) (lf 792724803948953622) (lf 14429642887)) (node (lf 16711622839) (lf 7822230220953321111580) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 8265096207105371308084) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 101166881374235) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044227608610) (lf 918834384642531382) (lf 9076861023945032040484) (lf 88255274414894044227608610)) (node (lf 680003) (lf 7822230222052832739358) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1135043453861691456) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 1130533262801600592) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1108016360619688046) (lf 1204357)) (node (lf 100617059360903) (lf 123151745286179) (lf 1062940778772873254) (lf 100617059360903)) (node (lf 12027736550504451858498) (lf 9298059819944828796958) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040927463) (lf 9372062992111659581512) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004103) (lf 3178841) (lf 6051198665889813790732) (lf 13490004103)) (node (lf 11142328850567594852390) (lf 1116979577059786768) (lf 1099009158747635782) (lf 11142328850567594852390)) (node (lf 16040730767) (lf 1135024762163740712) (lf 16040730767) (lf 16040730767)) (node (lf 909393) (lf 747682759690207244) (lf 909393) (lf 909393))) (node (node (lf 12013707411) (lf 117660831105040) (lf 1107963581578133518) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1008923970718318608) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120885333) (lf 1144009971319963694) (lf 8120885333) (lf 8120885333)) (node (lf 140204310421687) (lf 1130531059885998102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1302683) (lf 123156241842216) (lf 1062931982679851030) (lf 1302683)) (node (lf 1400987) (lf 1134992876326354972) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 7896107283534492270646) (lf 1827031) (lf 1827031)) (node (lf 8523849849) (lf 135251742646390) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 7674584199774221926408) (lf 4630585349)) (node (lf 57728185999397) (lf 1135017065582231619) (lf 1062957276011003972) (lf 57728185999397)) (node (lf 7047028805) (lf 9298167906335885885470) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425608) (lf 9298122900026426048596) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 24740957921293) (lf 3309929) (lf 882802293383659532) (lf 24740957921293)) (node (lf 131403384938639) (lf 963865983540641808) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396644407632368042000) (lf 7527091331768779194412) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727597867093) (lf 738668406630473742) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12147925139) (lf 810737553593761820) (lf 7231871355800711905300) (lf 12147925139)) (node (lf 135802102669479) (lf 9150296715071022415900) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 9150593962542034059310) (lf 778315) (lf 778315)) (node (lf 8121147497) (lf 90168208441380) (lf 8121147497) (lf 8121147497))) (node (node (lf 1302559) (lf 1116987276527599660) (lf 936845490522816548) (lf 1302559)) (node (lf 12685058205) (lf 9150539909450900865052) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 9298167919530025418806) (lf 942183) (lf 942183)) (node (lf 991297) (lf 1130538758749208632) (lf 991297) (lf 991297)))) (node (node (node (lf 13221798021) (lf 3178809) (lf 1107982274484158472) (lf 13221798021)) (node (lf 1417261) (lf 963886879429279828) (lf 9002893914660080746552) (lf 1417261)) (node (lf 5167996939) (lf 1008905279020367912) (lf 5167996939) (lf 5167996939)) (node (lf 8389501005) (lf 698134917183275016) (lf 8389501005) (lf 8389501005))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 1107962482066505740) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 954863182198259728) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 8265060173910305767468) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028053) (lf 747682760227078164) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447049751) (lf 1134992876326379548) (lf 1062930883168223252) (lf 47832447049751)) (node (lf 66524279136309) (lf 9297933718055750565916) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728667) (lf 1135006070465888308) (lf 1728667) (lf 1728667)) (node (lf 136905708437688) (lf 137999849930790) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 352291) (lf 954862087988478004) (lf 9002893903664964468772) (lf 352291)) (node (lf 8523341855) (lf 774706001621647390) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 963886874261880896) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 127553751547974) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 1062924286098456584) (lf 10134610055)) (node (lf 130304007577741) (lf 1144052852273938499) (lf 8560226106682844512324) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 954873077803057192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413527748780) (lf 85221278531592) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11745222795) (lf 86865915133968) (lf 9002749776382260445198) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 963880277192015888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9297969756748374245422) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 1130534358286712852) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10134659209) (lf 1116982328389730334) (lf 882802294054748182) (lf 10134659209)) (node (lf 499755) (lf 9297969746852769595420) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 9150548929844295155764) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527037) (lf 107763951951940) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413499013) (lf 1008906383028650038) (lf 936845490657034278) (lf 99517413499013)) (node (lf 1613893) (lf 7379517371482252951582) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 7896125307828606435400) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 1130533264412213352) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3473695) (lf 630578719320277000) (lf 1204359)) (node (lf 819750800901554310) (lf 136350381572160) (lf 9076861025044543668262) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 9150503881753393463326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 9298113888429124780108) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 3342681) (lf 792716007184711692) (lf 1006739467)) (node (lf 97318524510375) (lf 4295294992) (lf 9076861061328427384936) (lf 97318524510375)) (node (lf 130855844003982) (lf 1144037459110920232) (lf 130855844003982) (lf 130855844003982)) (node (lf 860241) (lf 828747552983023628) (lf 860241) (lf 860241))) (node (node (lf 14161436819) (lf 136350381572112) (lf 7674521155976508391444) (lf 14161436819)) (node (lf 31339772698647) (lf 1117015860944044048) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510256201) (lf 9150485876150976970798) (lf 6510256201) (lf 6510256201)) (node (lf 140204310192311) (lf 1098963531296833558) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 33537050976269) (lf 138551552344104) (lf 9002947939163911618582) (lf 33537050976269)) (node (lf 1548349) (lf 7896107269240841109532) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 9371846809433940754486) (lf 1826975) (lf 1826975)) (node (lf 1040505) (lf 101165472202808) (lf 1040505) (lf 1040505)))) (node (node (node (lf 2483200005) (lf 3440941) (lf 6789149491433807593480) (lf 2483200005)) (node (lf 1400875) (lf 954875282128011340) (lf 129754184122438) (lf 1400875)) (node (lf 5436416009) (lf 9372080983420424912926) (lf 5436416009) (lf 5436416009)) (node (lf 136355080093896) (lf 9371954912317672259668) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 1062946278478807052) (lf 80999653353768227677749252)) (node (lf 8781505959783715651726) (lf 98960341893136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556937) (lf 918828887084367916) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 828747553117241358) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295474325) (lf 89620667170844) (lf 936845489449074708) (lf 14295474325)) (node (lf 105015642742935) (lf 900805692213231644) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 9372062977818008420398) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121131113) (lf 1044925283906158628) (lf 8121131113) (lf 8121131113))) (node (node (lf 10551960982613777399822) (lf 95662008434734) (lf 1098975077108449316) (lf 10551960982613777399822)) (node (lf 16980091037) (lf 9150593952646429409308) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 954873077803057216) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 1044942876092203076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 8560117987306438590472) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 1144030866671910996) (lf 1098979471933358136) (lf 11068532857727317475340)) (node (lf 1925323) (lf 900819985864507432) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 1130484879457419272) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25839664226315) (lf 3391869) (lf 666610814874189838) (lf 25839664226315)) (node (lf 8929043885775664726162) (lf 1135007169977434128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 8265096202707324796972) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 138000521658388) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10256777044239291965446) (lf 810737553727979550) (lf 792723704437309462) (lf 10256777044239291965446)) (node (lf 35737953542185) (lf 7379481341585722294300) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 8265042163909842763828) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 1130531060959739942) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 1116991674574110772) (lf 1071946878650204196) (lf 1400995)) (node (lf 12819226783) (lf 7895981169550786134046) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 1144030862041055296) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 130852286480454) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3211591) (lf 8560226073697495678984) (lf 1122313)) (node (lf 6936768500368374268044) (lf 85766202163216) (lf 9076861041537218084932) (lf 6936768500368374268044)) (node (lf 121510062301381) (lf 1135017065582231592) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718443) (lf 1130531058946473992) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745353871) (lf 95662008287248) (lf 828759097989333006) (lf 11745353871)) (node (lf 134702322573461) (lf 1144024264971190288) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839052823) (lf 7527091332868290822190) (lf 5839052823) (lf 5839052823)) (node (lf 113039213253971785714155574) (lf 1130538756333289492) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 12416376969) (lf 95668450738216) (lf 1107982275423682582) (lf 12416376969)) (node (lf 1564861) (lf 7527091322972686172188) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 9371954894725486215220) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054572732) (lf 114361021718608) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1026919682631049378) (lf 109955995140131) (lf 1098975077242667046) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 9297978755151535980574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 7896161336625625464904) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 1108013062084804712) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3293463) (lf 1130537662727225452) (lf 90119)) (node (lf 30239724216359) (lf 112155286855744) (lf 9002839861568947552294) (lf 30239724216359)) (node (lf 117111478853765) (lf 1008893184392560670) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 9150548940839411433544) (lf 7047274535) (lf 7047274535))) (node (node (lf 40134926016521) (lf 3162443) (lf 9003074032256896827400) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 1134992876326060048) (lf 1071971067906097222) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 963886874261880872) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 1098963530357309448) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 109955994902544) (lf 882783596988366862) (lf 44531361882121)) (node (lf 134702859460773) (lf 1135019264605519888) (lf 134702859460773) (lf 134702859460773)) (node (lf 122060220809366) (lf 900815587818078254) (lf 122060220809366) (lf 122060220809366)) (node (lf 140204444672231) (lf 138000521674774) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 101165137297544) (lf 109964249595944) (lf 882787995034877974) (lf 101165137297544)) (node (lf 1564851) (lf 9297978754052024352796) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 954863182198341686) (lf 6510338079) (lf 6510338079)) (node (lf 115457101795695841518534718) (lf 138004279984232) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597579) (lf 3260709) (lf 8707529810309797806088) (lf 1597579)) (node (lf 31338833174565) (lf 138551552344128) (lf 1062950678941237304) (lf 31338833174565)) (node (lf 5436416071) (lf 9150539910550412492830) (lf 5436416071) (lf 5436416071)) (node (lf 7047258153) (lf 9150593979034708475980) (lf 7047258153) (lf 7047258153))) (node (node (lf 11476770955) (lf 3514795) (lf 6789140486433576091660) (lf 11476770955)) (node (lf 131403519221927) (lf 900814488306286608) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448841) (lf 783720897457799212) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 1062934733606715404) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 139646432993296) (lf 738671707447132180) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 1144052852273938448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549291054145634376) (lf 9150503890549486485550) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9372058511608756486326) (lf 96768029392923) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127663780156267462668) (lf 94562496806956) (lf 7231871364596804927524) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 7822338307344378200092) (lf 4094074925) (lf 4094074925)) (node (lf 794705) (lf 8265096208204882935862) (lf 794705) (lf 794705)) (node (lf 8523620417) (lf 1130531062167699512) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 882802293115224072) (lf 11074084997)) (node (lf 7181033515) (lf 1117004865827602499) (lf 1071984266475061352) (lf 7181033515)) (node (lf 128107132035209) (lf 900815587817930792) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 9298276023513268551766) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 3277173) (lf 8560117989505461846028) (lf 112710479093893)) (node (lf 11879694508) (lf 1008905279020367888) (lf 11879694508) (lf 11879694508)) (node (lf 16309199059) (lf 1135001672419377196) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187076642734132) (lf 1062934733740933134) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 117110136348821) (lf 918823944650850332) (lf 7674674278363839266836) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 6641602571436743295004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 9297978767246163886132) (lf 1810587) (lf 1810587)) (node (lf 8121032761) (lf 96768164585510) (lf 8121032761) (lf 8121032761))) (node (node (lf 1302685) (lf 1116988376039227438) (lf 8560118002699601379364) (lf 1302685)) (node (lf 4362592287) (lf 9372080982320913285148) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 1144024264971190336) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 1130534361507938372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 8560172030501967134728) (lf 4764852231)) (node (lf 130304007577771) (lf 1135030262339436640) (lf 9076861034940148318264) (lf 130304007577771)) (node (lf 44535388872717) (lf 112155286831144) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 1130494775062216712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961376916589078724614) (lf 3359103) (lf 792723703900438542) (lf 9961376916589078724614)) (node (lf 64324987412517) (lf 117653516058640) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 9372080991117006307372) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 85222083837972) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282224791) (lf 900809546275553310) (lf 8707601875600417259542) (lf 12282224791)) (node (lf 11511308769138242388008) (lf 810733699129049116) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6241820701) (lf 9150503893848021368884) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 1130537658029604902) (lf 2089211) (lf 2089211))) (node (node (lf 29140078338053) (lf 107214598045750) (lf 8781587017975575740452) (lf 29140078338053)) (node (lf 565315) (lf 9150368773764572102686) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1117015860944044096) (lf 7852564517) (lf 7852564517)) (node (lf 3211535) (lf 1044949473161969744) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 1130538762238869612) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 117658683621440) (lf 9002893904764476096550) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 7822320294045380313118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 9298167929425630068808) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740205152082650513412) (lf 3178833) (lf 792711609138135052) (lf 9740205152082650513412)) (node (lf 34637770711055) (lf 918821190502694928) (lf 1071986461069115462) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 1144030862041055272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909421) (lf 698136016963354636) (lf 909421) (lf 909421))) (node (node (lf 1225023080250834952) (lf 112163272884240) (lf 1062927584633339918) (lf 1225023080250834952)) (node (lf 9002857885867424759956) (lf 1117009263874179088) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 1008901980485582894) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775440055) (lf 1130511268676403222) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 221203) (lf 116559171977256) (lf 9076680872263355498518) (lf 221203)) (node (lf 1466539) (lf 963856087936139292) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1144014369366474806) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443547838) (lf 138004682637422) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 872488965) (lf 3211559) (lf 6789140484234552836104) (lf 872488965)) (node (lf 57728185999399) (lf 918844288233209928) (lf 107763951255620) (lf 57728185999399)) (node (lf 57729259986953) (lf 9298122870339612098590) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 9372062994310682837068) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3178857) (lf 8707601870102859120652) (lf 1155085)) (node (lf 131403384971431) (lf 1135001672419213328) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448785) (lf 7527082324569524437036) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 1107970729880502284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981046450943836164) (lf 774708756574732316) (lf 9002749779680795328532) (lf 10182981046450943836164)) (node (lf 135802102669491) (lf 7526983236581629083676) (lf 135802102669491) (lf 135802102669491)) (node (lf 778333) (lf 9150548926545760272430) (lf 778333) (lf 778333)) (node (lf 66528440393785) (lf 882795697320525860) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14832607389) (lf 954857689941966892) (lf 828759099465728036) (lf 14832607389)) (node (lf 8389107757) (lf 9298077833243826683932) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 9298122883533751631926) (lf 843877) (lf 843877)) (node (lf 1024065) (lf 1130534360702631992) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 1062946278210371592) (lf 13221601413)) (node (lf 11745452171) (lf 1144026463994478659) (lf 7674728341350577111096) (lf 11745452171)) (node (lf 127557309112456) (lf 900818886352863272) (lf 127557309112456) (lf 127557309112456)) (node (lf 9224444023324234301610) (lf 9372063005305799114848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918820095354028164) (lf 3277175) (lf 8560172032700990390284) (lf 918820095354028164)) (node (lf 1466419) (lf 100059853537296) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8265042159511796252716) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 698140415546802196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650327059) (lf 1116982328255512604) (lf 9002893894868871446548) (lf 30238650327059)) (node (lf 1515577) (lf 7895981168451274506268) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 963869282075672628) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 882796796832153638) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1335331) (lf 107214463828020) (lf 7674728330355460833316) (lf 1335331)) (node (lf 8523341879) (lf 954849988058611742) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1117004865827602496) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 1130538759554515012) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9076680864566774104072) (lf 9597689991)) (node (lf 130304007577765) (lf 1135043456478969976) (lf 1071964470836248644) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 136347495432232) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 1130504670667014152) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9961448981879698046982) (lf 89620666875920) (lf 7674584203072756809742) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 139646432968720) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 7896017207143898185774) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511223) (lf 1062934734143586324) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14429905047) (lf 954852741804097566) (lf 747680006213517334) (lf 14429905047)) (node (lf 16711622837) (lf 7896017197248293535772) (lf 16711622837) (lf 16711622837)) (node (lf 15101305045) (lf 9298113875234985246772) (lf 15101305045) (lf 15101305045)) (node (lf 8389566573) (lf 101166882185272) (lf 8389566573) (lf 8389566573))) (node (node (lf 88255274378863047984037892) (lf 954863187500105782) (lf 828759099599945766) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 8264952079822667284510) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1144050653250650176) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 1130534362313244752) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1130538762373087342) (lf 1335429)) (node (lf 127005875364007) (lf 123156241842240) (lf 1071947978161831974) (lf 127005875364007)) (node (lf 12027664485213765386246) (lf 9371846796239801221150) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 9372081006510169096264) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3211609) (lf 792714907673067532) (lf 13490004101)) (node (lf 11142328842320922066958) (lf 1134993975837704208) (lf 1108016358136594502) (lf 11142328842320922066958)) (node (lf 16040681615) (lf 1144031961552699432) (lf 16040681615) (lf 16040681615)) (node (lf 893033) (lf 96767426265100) (lf 893033) (lf 893033))) (node (node (lf 14161191059) (lf 123156241842192) (lf 9076861011850404134926) (lf 14161191059)) (node (lf 1499191) (lf 1117010363385823248) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 7822320302841473335342) (lf 6510272585) (lf 6510272585)) (node (lf 135805995245751) (lf 1062934734277804054) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269907) (lf 123158389325864) (lf 1071939182068809750) (lf 1269907)) (node (lf 2056363) (lf 1144000075715313692) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 8265042165009354391606) (lf 17114587351) (lf 17114587351)) (node (lf 1040509) (lf 138005219508342) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1409392645) (lf 3424553) (lf 8560027915313891016712) (lf 1409392645)) (node (lf 57727112224777) (lf 1135017070347386952) (lf 1098986073030033476) (lf 57727112224777)) (node (lf 4899512329) (lf 9371954882630858309662) (lf 4899512329) (lf 4899512329)) (node (lf 136355080093924) (lf 9371909876321398472788) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42333143965709) (lf 3342697) (lf 96766419058700) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 1008901980485435408) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 8264961094718503436332) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 738675560569667598) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295408787) (lf 810733699330375708) (lf 747678906701889556) (lf 14295408787)) (node (lf 135802102669463) (lf 9297870667660967264284) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007711) (lf 9298167915131978907694) (lf 1007711) (lf 1007711)) (node (lf 66528440295481) (lf 137999715713060) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 34636696838159) (lf 1135001675037114412) (lf 1044931881579905060) (lf 34636696838159)) (node (lf 16980091061) (lf 9150548916650155622428) (lf 16980091061) (lf 16980091061)) (node (lf 843811) (lf 9371954895824997842998) (lf 843811) (lf 843811)) (node (lf 8120967233) (lf 107762541969476) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 7231862348606289805445) (lf 3211577) (lf 7231952413996934955016) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 963886881576763476) (lf 936849882932101176) (lf 59926403915789)) (node (lf 12175328511995280900106) (lf 1135006070465789992) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8389500973) (lf 1130480481410842632) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828892453707908) (lf 3187075) (lf 8707800028486463782924) (lf 918828892453707908)) (node (lf 16308936883) (lf 963870381587218448) (lf 16308936883) (lf 16308936883)) (node (lf 7852433429) (lf 9150503889449974857772) (lf 7852433429) (lf 7852433429)) (node (lf 139104933028021) (lf 1130494775867523092) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10256632915856606773254) (lf 1144003926019784732) (lf 9002947938064399990804) (lf 10256632915856606773254)) (node (lf 35737953558569) (lf 9371720694350722990108) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 1144013269854847028) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933496) (lf 936839992360697894) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 417827) (lf 954870335466537012) (lf 936838887815823396) (lf 417827)) (node (lf 12819292335) (lf 7379472335485979164702) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1008922871206674496) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 138004279394374) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 1071931485487415304) (lf 11208351879)) (node (lf 103915460010125) (lf 1144052856904466556) (lf 9002947964452679057476) (lf 103915460010125)) (node (lf 114912724082885) (lf 963880277192015912) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 137997836664840) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 10939072528) (lf 9076536752677232869390) (lf 96217938911367)) (node (lf 101716973740197) (lf 1008916274136809488) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839151127) (lf 9371756733043346669614) (lf 5839151127) (lf 5839151127)) (node (lf 113039213253971786519593046) (lf 1098963531162615828) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 12416376981) (lf 1134996726899245086) (lf 96767090147350) (lf 12416376981)) (node (lf 516139) (lf 9371756723147742019612) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 9298122882434240004148) (lf 14832804045) (lf 14832804045)) (node (lf 139104127525053) (lf 138001864065092) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125906229502117) (lf 1008913531129298998) (lf 1044931881714122790) (lf 125906229502117)) (node (lf 46734412161093) (lf 7822239229252087496734) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 9150503904843137646664) (lf 15906676901) (lf 15906676901)) (node (lf 3358995) (lf 1071984265065775208) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 8559919828922833928200) (lf 1335431)) (node (lf 1035927981531652258) (lf 136347495456832) (lf 882806693846089784) (lf 1035927981531652258)) (node (lf 1646665) (lf 9298077834343338311710) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 9371900864724097204300) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3359067) (lf 675616914617319436) (lf 5033271307)) (node (lf 97318524510351) (lf 109955994943504) (lf 9076870070726705397868) (lf 97318524510351)) (node (lf 1071978771065159822) (lf 1135043453861691432) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1657385143260479568) (lf 882790748511567884) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7748434236364146507923) (lf 136347495456784) (lf 6125057704176870785044) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 1135030259721961488) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967253) (lf 9298059828740921819182) (lf 8120967253) (lf 8120967253)) (node (lf 135805189939383) (lf 1130537656955863062) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478020865789331144716) (lf 139648916504616) (lf 9076734915458884042774) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 8265042150715703230492) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 7896125297933001785398) (lf 17114587295) (lf 17114587295)) (node (lf 8523817057) (lf 138001057890360) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 7231871349203642138632) (lf 4630683653)) (node (lf 3154485291) (lf 954875276826345539) (lf 130853695766598) (lf 3154485291)) (node (lf 7047028745) (lf 900814488306286632) (lf 7047028745) (lf 7047028745)) (node (lf 136355080077512) (lf 9298276022413756923988) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000834017453136196747268) (lf 3309935) (lf 1098975075497836556) (lf 81000834017453136196747268)) (node (lf 8781505959783715618958) (lf 900818886352863248) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123159329734856) (lf 954857684640202796) (lf 123159329734856) (lf 123159329734856)) (node (lf 112434676557187077582389332) (lf 882790748645785614) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12147925125) (lf 85766403784732) (lf 1062946279015677972) (lf 12147925125)) (node (lf 135802505322663) (lf 918820090991149084) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 9372080992216517935150) (lf 1827037) (lf 1827037)) (node (lf 8121131065) (lf 1062939682415673380) (lf 8121131065) (lf 8121131065))) (node (node (lf 10671546511) (lf 900827139535339566) (lf 1107982276363206692) (lf 10671546511)) (node (lf 1135011022027194524) (lf 9298167905236374257692) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1990885) (lf 963880277192015936) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 1130531062973005892) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 8707691939896383438856) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 1135024764781297750) (lf 1107986671322316856) (lf 11068532865973856059404)) (node (lf 1663115) (lf 1008906378532012072) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 698140414741495816) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 17043571204103) (lf 3416479) (lf 6051207674188580175886) (lf 17043571204103)) (node (lf 1482805) (lf 1144014369366392848) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 9150548925446248644652) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 828747553519894548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546515) (lf 819744752982736926) (lf 7231862349700968775702) (lf 10671546515)) (node (lf 66524816023605) (lf 7895990175650529263644) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321749) (lf 9298059832039456702516) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 1062940781927301158) (lf 1040507) (lf 1040507))) (node (node (lf 1466531) (lf 1135006073083625524) (lf 1098968476817080356) (lf 1466531)) (node (lf 17114325167) (lf 9150359766565317345310) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 1008923970718318656) (lf 7852630117) (lf 7852630117)) (node (lf 3391755) (lf 138004682096710) (lf 3391755) (lf 3391755)))) (node (node (node (lf 22541129293831) (lf 3227975) (lf 8707800026287440527368) (lf 22541129293831)) (node (lf 8707709976289488486564) (lf 900805692213133328) (lf 9003083072441500418116) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 1144024264971190312) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 1062934733338279944) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783713206178758790) (lf 98966985670672) (lf 96766553276430) (lf 783713206178758790)) (node (lf 103916265447589) (lf 954875276826345488) (lf 103916265447589) (lf 103916265447589)) (node (lf 7986667543) (lf 7896026214343152943150) (lf 7986667543) (lf 7986667543)) (node (lf 113039213249465437307715638) (lf 738675561106538518) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1220745) (lf 98966985670696) (lf 7231952421693516349462) (lf 1220745)) (node (lf 1548467) (lf 7822239228152575868956) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 9298276004821570879540) (lf 14832738461) (lf 14832738461)) (node (lf 1139548160517701820) (lf 114361021456464) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026915284114751620) (lf 109962102112320) (lf 1107982276497424422) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 900806791725056030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 8265096218100487585864) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 1130538761970434152) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p33707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c360ed806100b601640bd91050e724bcc88a510f80c2016c7618ec100fe02040b990dd262221cc1599107073643b4887826303fd2eb6030805b1d863b0403f808102e64374439910d059a4afc13590ed0f260ba45d6910690e701fc040806100b64c44159910721da443c4394c8b99164c2e15282caa613076c30c8220a60f09ac16148738bfa21ca645c06100fe020424a849319160d0419e924308fa125491f878518fe31cc25d87b91939322e24a923f00b2076c349930a975b110462742ad81560ab407f48e38bda18da006c00d00024c2245cc8e30ab522a636e875690e709ac0ff4859854a08823fec82510ad1f163e288990a511ef60048001261a0d923c9c5e9001a000426a82e907fe21cc1b2448599ae2eb405c8b5288fb1d9c3c941af917a2162005c31700ba017c030805b00b2002c8709177023645ba005c317020e017c030805b00b2002c88592392422046e15292f880171ff418b805f00c2016c02c81af24123d4c87d8f5507de06fc00580ff0922124c0b9817b0026008c89b8171023611042f79305262d046e27a805f00c2480c02d90fb092612447aa8f5300fe484c3a3811b0ab6140c262829f0bf248643ab84d719150a7e1f7847c8237017c030920324261d1c02d90fb092a485c1f7811b090a1a3490a411b8102017c03084cf09c63b2c17692188017017c03081af23e6016c87d829f055206fc7aa8f53062e016424884930236017c030805b035e43ec3fe920923e603d424984910556485c14483ef1eaa3d4c03f808100b20034005800102e605ec0b1913724064c648d482e9260e484c22085ef260a156c28184c52436102c304847f242a190c12b85e303de208c3de88a9117216e4379867aa6330fbc0ec805500554c5e2089315898a156a183c2fb060e0e6a0d7c31700b2076c0d7821c88fb104c25b8410835f1ff4030805b035e441c87f82a708fa4442887c07f0102018402d805500a643b415990dc88fb076c18b807f0102018402d805902e605ec86e9105044616ec2e28619221a1a34887847f0cde09bc87682b385d24c1a0d7c061054a3dec7bc87fd245e0ad415982ad037e0c5c03f808100b2124424980f508fa046e0b8811902360e6c2ad81af0b560732986c1310ff6215a23ec17b244205cc89d83ef247e3dec7bc81db00b213d40b1802b00aa46cc1749307247611042f7861908fa156c26484c50ba6102c23f864e88fb17bc22083ef08fa102c26787451d954c1e00580010c021d1c2ee9306890b17d42428412a5ab15dc2ad4ecb8012000496a47fb91b21fea464c7c911913b267658ec90ab54c1e31781f1104a22c2982c5ab08fa12fa981c5fd00aa103a96dc8a510ed1ff63fe831700ba017c030805925b645bc97cc1db04394b6e040805f00c201640b9817b25f206fc07f8023004a05c427a9303240644dc3a284d50012000496d530380b2087296ac13125aa14a2412c8d910494be603f808100be018402d805921f6437488281db044a135430e861922224c1c8864b3d89ea14a2415c5a10a551ff618b805d00be018402d930d0ffa4c123e6c7cd10551ff6986810700be01840b9817b0ffa4c0c90847fd82f605cc986808100be018402d87fd260643ec89b920309aa2cf40df92f8967b01fc04085a103961d1497180b716794be600680090002073425f819b08c24be2981c07f0102018402d805903b60a9c152911121ba441426a930725fb4bec88640ad833202b23fec173261a0fd402f806100b601f402c87fd01fa4c0a3fec4bb07ea020402f806100fa01640068009000207340cd92fd226e135409787fd0f8a21d41fd83ff08d617a490a91a9262709bc166531189aa4c1a987c2a3053a0e6a986c05d00c245dc083930d00c248e2986c17b02e601fc040805f00c2016c02c90ff23e6488489d849503b6135491f930726174bec91d5307801a00042ed86010e8e4c1a984c5db260f18bc96883fea5b714a496d889711b202dc3fd812ea60b4384152916ea6074bf487d5301917a226297fc1db04454bf60ed844d25f7186411152f9825e4bb41fd52f78ece1e4297ac767044a187430f8792a5e7187c11147e383b6089209bc137028200aa05fc00d000e000405f87e307f54bc62bb84eaa5df1d9c2cd86890f2121ce43888d910ad1d0e2b884bd09151a7e3a1869e8fc721cc46687e2a5db21d4975c8bd0ff94ba635286e4a5ab4b543fd52e78ae60edc972c7650efd4b8e00680010a5a4b5c1fd52e191b221c241dc8df10754b7e43b88a510514b762be848ea5b7003400083fb25b314a496bc87125ab236444b52d3909a2354407478d8ece1e32968c87111b222c2471c6a7099918fe30b86348c7b18f42dd863e91834aa447147cf8f9e2302967c1dd03be0e6a966c24905054b2e3b283bb0cd21e02964c7cf0fe2042a406c8690fe7237c40647d18fa21fca963c8691097237c42552c587e20fcc2ad52c39216242401552c18cae097a95fc2d3257b09241d9839aa577062c2b681a2a5730ecc1658282a56f0b4419552b58bf21042959c8d710594ac63de88a90b71211e4618846908723a442152af898a13b246ec8df11b94ab6433881791d2205a40fc8a7103d239e47488e6a5570ecc13f52a98fa2204a953c18b016a0694952c10b2547203446f87ec99af4a8c66b80b715594a8e05a80bb1609) (ReplayFast.packedGroup 6 0x4efe19a8222a77b0db411153bb8bd618da9bed37d0cd54ee60bb9162a76f0604894519b89a6135c8e7919b22514ed63f98818a76709441cd5257a4ae21c29d8c1b102951bf629587a70df31bf42da86f8a75f00d49bd539fa73e478a9d6c1d30c2608423efc6190671028e3ef80a2a757183c90852fd83a60c7497e8090a7530fa40e986130422106c18b93a789ea1c929d2c883270e083a9cfd1d7273e46ac030809127471f74432888526354e7e8eb806101221f744328885274247ac30c81db273e458c1a08222a7430fa430784fb08354e7e8eb806101221f744328885082f0fa427e8416a73b0a9c984539b80a6061a9ccc7410c5d4e5e34b91e4a72b06048e253578c0e0c743a39357242e4e029c9d379011d4e4643d88d70fa6023a9c7c17322c54e36138826507354e2e1f38181225213f426a841b07fe4e26970887ca70f229441953858a9612229c1d33b10dd0ff613a80d108c2121c8e7803507f9175e008801b0bae47942ed8275239e121c06853818bae18ba9bfc62f262e44dc457537580624dd29bec5cd0dc94dee1f385e509a60ffa9bcc7dd26ef21944429316a6eb05cc894537387d2105a286c3e91102105a285c50b0a9214329b8c4c50a114dbe0248098a6db05fc894536b89aa0ffa9b4d35f26c2056a95ac3ef25694d9e02e815b000a023a9b2c033005e42aa9b1c3e9083605649b0c31511014d7e307850108354d769a0806126b722d43edc08f069722943ed434986920e1c1a553598bda1d3c31d50ff83a243fa9abc1d326a54d5646687e8a5c7074c116820f25c6023a9a9c60700d208429a8c1d302220c74108815b269f20c418ac8bd10090c4618a837f06214d362ca8504919716e437b88ab11b2232a977c3df25dd4d2e22093498bde18d29a3d3470f621e9c651534799361e6c64e53458a8a14fc1ed878e85671c2c159534383b201340fd467588b2126a338c6750b7a19c23c8c38506fa1e42470c8e1107f230c41f53418c0a18ba99fc23f05314cf62fe820289bf137c2ad53398d4a1b9a94cc3d70685498699c92992672498294cc73f25312eae05c8baa916f219445b533b91ae21ec98b41ef83a200e412b81eea6731d1c39e9262a66f029407f5335814a0342999d2cf07361ab416e53318d4a1ba2112c61f04494cbe1f7856f0ae2104a429c8d510a5092e13f82870496033a996c0a5019d4cae0cc8193019d4ca643e932791b22312992c1dd049600aa991d31724060242990c72d1d0d48460309210a63f0c7c108531d803e174a98dc613262f0fa420c531187d201b420d530d904e231e45e88c6a60f0b4c1cd530583b618742e952fd84224b8e95987d2a50f164424d525791b21f5290bd2b3115d223e89b888ea4230fa420c808d240721ec46b87d2a337014c20851978c2a18da8a8c3e707f910561f48414a26f235c43d51118a8e15642454c5d863e3172887c1d103dd44163b4910488670f9c2ed843307f9442e133839aa20b1a9c2ad50ff85d2177401e81f0a1f7176c21a862e90ab074c034831d041e20b61b2882d11ae2152870c249015603fa86ec6e30ef93f460b4859903893b062cf83e10f21034e069801301ad1b3e256810a8a631d9c2cb871d0f1d11d636f86cf0ba511c6238853108e9322e3b285790daa1e025d6c7970f52393a471c8e31bd61e5c6f448e38f4a1ebc728477f8afa1dfa439c45d0ed6166c33e87910712193a3ffc7650efa1dfc35285f30ba51f260ec80470bf60c0c10047c18faa1efe00787c10f7d1ef63b387010f1e1524357479387be11f2398c5ef0815138e2f8863889274c043ec433d8bba07ba19cc1db0666088a005c10700ba018402d800b2322438419c8495232d0ce6005805d00c2016402f916f22ee016c87082a506724c248c981db0442187c398919a8673002c02e806100b2017c8b7917700b6438415293090cee076c03f8221043a187c8cd8785056632841b6875885670f6c3c640818f921ffa005c10700fe020402f806100b60164005910b247248440df82a503b60ab407f802308be0acc47192868567016498492831fa63f4433b84990b2a05c40b9817b067a0ce48a8925707360acc98391d68017017c030805b10e643ec0058495242d002e02f806110e62eb4005874524060cdc399921a8017017c030887323e6002c16540bf89ba138c2ad400b80be0184439800b02f6480a005c05f00c2016c43990fb010201fc00591f3175a03d42498491037e01640b9816f02c244dc64592130f2646a40ec85f12632482426a87bd05be07f412a826f242a11ac05f92e3033622e62d081cc8f27018402f8f551ea60ba43c987bd2412133c26b83ef0882486498288b8991701fc040805f00c2016498882b324124c648d44bad801601fc0408c5d0976317c3dc8c5a90e7018402d805903b6322c87f887322220a9c471c61d044121ce030805b191621cc1998341220a44545d687290e6e1cbc88691130c32238a5d6cc8b00c2016c4398333220a0ce419e90ff03b6002c02c8bad2612443411085bb221d2eb602d80610666441419c833d1d863b040ed8bad261d21ce645930d03b6016410e806100b6322c87f800b10e605ec882487380b601840ed805925fa188c1a7806100b63b0c76081db00fe020402c817321ba21cc159822318c24c3c87685c70c3e1d5c08c82fb05b9)) (q (ReplayFast.packedGroup 6 0xc11691ab01de46d2001d1c523ae000c2d885af1156035c8f548aba38a475c9b391b48bbf4f948d5822d0bbd20ae1f7804f27b9143628693e7235608b48e291d700c220ac8f593a109f606040bd88812252458c45e8111064a20140ad482ba7be000a286d1d7236a14348e293c90bbf018400185af2725143600185d50bbe0014018912927b646ac286938e8bbf018404793c10fba46ac43288850bbd0cee9d093870df1035e03093a109f61ce4441887b114a235c46887d30df6023c19093cc8007035c001833b00fe475c3a691eb0e9e47a439487e9a74213ec37bc87b11ae225429484d7276d0cee00191c5236a08b48d580d727ca42ac03f91d701df18640ed8223062e4e748f3930905461ca42ef8883114a234419d91eb09f603ba19dcf3b1e720cec9c682cc8007035c39491b50fd2000c8e2874d0e9e47ac8f486a323ae0fa49d084fb0c1e21f444188d9114a22ac41988d10dee1e0c3c291e70c2a4e748d581d3041e16e414486410d151fa602f805b272246aa001c00323ad1be60e9931e81df1e1437c4003a36a4d9c8f58003264646aa001c0d7236a4d9c8f580610e524f9498488bf21560a242ef90ef10f621fc46b88cd0fa622543f48061011e000c01880ef225206d40d484fb105607329b3d3a30c2e01840ed8223062e0d042ef916310f6220427e88d7117a1f4c4029366a647017c18f932327594fce0bd9162a7e321c426a88d9112e14b2991c83510ca221499153ef8e6639229c5c1a9019d035e06b93e7010601fc9c591d6a7db18dc31e93eb8bde112a9c5d1ab0c260fa411691c5030205ec8949163022213f49c5841b239e22042f788bd100a056c19293d123d54fa6088815aa7cf46d49ce91e70c324eec34791e481af035c8eb53e5820246d49c8d0ef117f0a9498440d7917e4e44016803500624d948e79129236a121c0d4827501ad4f8e2e485cb00554c8e030931a917f018499191eb23ca22fc8d593d322c64dd48f28061117e4ef48d553d387d20c949af93ad270f4e1c4415391a64647ac0309391274122fe99191eb0c1e01848da9309273a0a242ef91e71106190c45288bf0f0a19ea9d1d1ab00be4e8c9e953dd890e103a991d1d7264646ac02f93a300be4f4c8e28181011e00c489453d380be4f4a9eac5950ab54f4e04780050a1a4f369ba91628a1b017c18e84fd02b6201445e850ca79300c49db53c180be4ef69c8931aa647475c0ed861700c2088c18b834122c64ef4047800509fa056c40288bd11024c8a9dec0610fba21944429323a36a177e9ce91e70833182c98b4339a3c60ce42d785b126464f2439493d323d6177c8f28419238a4ef48d5805f278218548eb91e7274213ec3c293d4a78346d402f91d7274213ec441887b10fe229446b88cd11a21f4c3f486fb0dee081c3c1878523ce191c9e645dfa7924c8c2ef91e90e9e4f048e253d3a7924f4c99153c9a7be4c8c9ee91ab045a47149e491d6a6ef4ddc41a53c9a3d6017c2d885af274213ec441887b114a235c46887d327c647ac02f83252792458a9f1c7330df54f8627d93d591064f5437b53df8baa4f429eec5d527b7186431b53d98e02174a9cfc06127410cfe19d833f07354c8e8eb80610b5e4c8a19cd1e3273e475c19c93d323d610648e293bd2356184402f874f23d21a8c39493a109f64f644418615114a479c46887850ded4f6619c93d3083247149de91ab236a47ac308805f03a61d3c8f486a30e520fa49d084fb10fa220c43d887f11b2229446b88cd115623443e987e90b721bdc37d86410f061e1410391e7279b1a2c15593cd21dd4ef60ed861927794ee602e93b8a78b183c9e24419845a46ac30c8418a7a7185c3a691c5083310648eb48d390ca234a19cc33927a647ac2f5807d23ae018430793bb0b9218648d5822d238a46d431e844b2742220c43d88a511ae20cc3e993d906e2022c016803126ca44a4243814308254f660e9831704264f5e14482caa21719ac337877522151bfe30783e926be140444186ff27ab229446853d38bd64f4630b8636a79f17bc31c48c9806a134c9bd86bf10ef232443b53b9806a4dec9d3d25701150ce68f291d707d24e9c39483390bfe186430a86172356479c8f581d3045a190c8e2874f23d213ec3c286a311950ce63948061083247143a6874f067247ac8f491ab0c1e4e8427d86a30ede21f444188d9114a231446886bf0df6135c19293b92251106603083e9045a46ac8da81db04424e7414482a523ce43bc305841910f621fc46b88cd0fa61fa49e6c08b000603a29d3d1d723ca4f048e2833923564e9c2e385bb0c2a185c8f3864323d6184c0e9806107d24e8443e887b11b2235c45587d30b72022c3518035006247a48e791292797139c18286e8a74f01849d391eb274221ec46b87d327994e9e19c91ab0c264f2c03093a7279b022c01a86370bde473a9d3c3e90fba219444293c7274e106a9e5c31700c24f148b1833723d64e8443d88d70fa64f26045803102ee44a29e2c06107d213f49e2841a84cb21f498d40a7809606a4053826501994f1e2df8636867301841f481db0c320ce41119163062e0cd48f5935f0a024f1643d888111ae22f43e98805011600140ad53c3804603529e0c22d235646d49ce868f23cd466e267919aa63f184498f4093862e088a048c6470cdd000604880010125) (ReplayFast.packedGroup 6 0x8748948003206a001411c939487fb116424c422383b6088c110832d261d0876001903523ae001411891ab03b608e48e291b5043a01dc1fe91eb066a187c9d2821e87fb000c81a8005046246ac03b90ef002210bc1f4935f0a0221f43f488d9020221c41fe90aa843b40d4088800323ae10bc1f48005046246ac0ed8239238a46d443d91eb26be140444088bd100a056c18b821d044521ee0ed92fc800b40d4001843f000913963a5934888230f9c2ed936a800b139400284f5206a000c31191d7089e0fa430280610836220c43d88a511ae22d43e993b9272247a4894935b268243ec2ea91cf07de014c208535ba72244a400187290e6a47ac9a491cf23cb00d404744e5a38a40d40018747000a13d431191d7089e0fa4302806108361394441887b239e229446b88b50fa618bc9c0808f0baa47944159364800b00140bd935b22c54db640683e4a6b7000c31191d7089e13f463b4d1987d24db2272c03526b643ea26fc4e509bd001681a91c523ae01840029163277e4dd2002d03523ae01840018623089e46d437e84fd2356001468c82a527490ffe1f383fe9157074c10840ef83a6181c07740058512000c30283e9206a018420d887b11ae1f4c43e88d910e20004047802d000a4d949b183fd036a038c45553a5854e127210ec21d0c3a0a9424e539783a6106414893a48baf0404046422580f2076c1a0822487fb46d481a80030036175c1fe9396a77f1f74432888500064ef63029316a773176439e9340a72300c4047538f81ea00aa9bad375011d4dbe2b785aca6db13f420d53498d4a17e49e552fd8c3e4efa134c269073522de45b87dca3cf1a243c951e380d24d4242ec57709d910462738410905b107c31c4003a3c6475c1f4936f00b24bf43948003206a01c403991632356184c42e91c50e9a1d3c8f591e909fa0c94416485da3ae4dbc001903500e646ac30981d300de43bc038916300b20fa48f1831d2692185430b91e723d60a44280885ca6934db48eb482d8d461bec9a488ce8007475c21680028e5f0bb4397882ca6df475c001841f085a108481a936f239d217642e8212a6db478c0018421239e107c9e744a188b2156a24ec49d0a9612829b4c5e509b21b12416c22d063e20b437c5349917a220420e532381d21f9646b87e49177233445d52fd8006107c31e91e290bb20d4432888508391bde04d80e8814f23a442e837a8007000c8f180a7030a1bda79dc1111e73135401f81308def478c37b800285430a841cd48d189ae14a244dc5910b59226635287208def475c37b91ab0c2640d405388990e521d343a791eb23d24e7c27d86a31106229446886fb064a4fca44cc0a702f61bdc8d580a700b2458c8eb861307d213f420d8881117a20140c091290222056c19291eb0c2e4fb237bc0a700f21bda42dd32308311bde8b1903523ae2264394874d0e9e47ac8f484fd0dee4e7a3f4c03106c5029e8eb80a700e646ac30991c500e2458c18e83e900b24e3a37ec4fd0fd10d8e1b1808a88f717ac04843638fba21944429372814f40d48eb8059014e01e48d58173238a08b4894815d80624ef2053d035238a475c02c8011003a006c79d8f3922c6057444d8187089613f42f787e9235601dc44c90ef0e5204048da90ab0352029c06680cf04e209d4201847b02960b7c97e91eb273e0c84441887b114a235c42d88d1112a1bf41b152fd8c32007c0108749067e0c3410f86ad054e193c2e947e987d21fa28cdc50106424da244dd1d722c640d48e28059030e13f444d872926e621ec44088d7117a1f4c44a8805011614ac00293650b4205640d488c5836a073244dd1d7206a226c8d588998c324fb2400c3b7061505768b19035238a475c1f480591002061c27e815d23561fa611687e882bb475c8b184fd00b2004400d861900ee43bc08091b52156029c0d480cf019a09c413a8899118a47ac285939f064222046ca88bd042a201468c80e302b923168f28f3b1e721d2419f877f23d21dbc6cd8c7d06ae371244cd1e51e7618ec3a285ed0efe47a43b78e129003458c02c8021113646ac30c92fd0c761ca440091e90e9247ac19093c4900313f41f4919b0a52225c44c889511b222f446b88c511021f64400841b0002022c2d785b5000a1b141a9815aa5fb17bc2f691cf277247a244dc22d0c264bf23f4c61326920c749d644f387ce226a001c003206a478c0c28179238a475c3f4916309e613f40358445239e4f249b644f3862e0c7427947e98fd247140358099002e012402291cf22524f043949391235613f430c8223062e4e8a9e0c099008a44a402491cf002e01ac1f484fd278246ac18e93c98e8a4e8a9e0c619044618ec18b85d50a194ede3888348a5f71e6429244f3a356076c97d44ef89de1504279489b89aa00fc294889711362364452887111a20ffc2d886fa867701b419d53a3822213540ad85291012219444e5391a38a0c74309806b07d24e3e27e841b110222f4402815b02224db29b3c3ef08214d269c3841aa64703a49aa887ea63f15442a5850484cb21c446c806d04c922ae99b90ee8fd305e48b145df888a4d22286c03f09aa04441ff815b10de0ce646b88008007478c001833881df0c7410840d78aa21412001c50d0e52475c03080030e9a1d3c8f587e923d1000e8eb91c5000642ac9b285de8007471428691d700c2))) (q (q (ReplayFast.packedGroup 6 0x230c0bc8a3102fe027c0c2804323563ad488c915b23d621f4970939721eb17bc2f6915f22d242b601f937a9d6b4e5c8e191270bde17b48e684ef06224d448ef48c3918601cc75a50a789f645aa461c1851462027c0bc817f1186437c86d90e921e2439489490eca11b13f48f148c38006230c8e19123238e46948f5887d25c221948e0882b0d324722461d08d00c6230c8d491ad09fa1d1c9b98af511024c04851c4b30a55230e031831d118608bc8ec912b23d613f484dc881062a4fa2461c31d26b64764893874711864d748e2508da2c244648b2915b0e8e08bc30391eb000a44dc8af88af10564e048b34eb9863a4d6a75ac09f1beb010c04c40a98152033a518c00322164b0244cc6170e922262410c615279d047e0ed861d25fe00ac16c811e8b674bd48d7409f82fe000c04f92c102f2437499e84eb0b4605fc41085b309fa37d42578af48b67473485485b3224d208684d915f223216ce23384d51be5168e22c848a89a318149c1431b80e64b8a108c4fd15e9056627e84ff23c1027e0bc8211211a442c001809f273e43c204fd0df1d6a3ae402490ed07d201ac27e86051462106c43e8881062a4c042d985a30b4a05fc0c290db21d2044401b93e90e8e05643df831b0a52027c0de84d1104214f22d9c52b0a4e1cf426790f484234e7c024817f0422437499e85910cea103c20685f909d90846885804902f2000c10891ab0b6542568ae84fd26e6220418a93e9224116ce0c2817f212a040c2d95095a13642b48519095214e44a6117831d09fa44a22d9c5a715ed08460c2817f22c2476485491c3224e018c04e8747022200dc10891ab235108460e9831d01de08bc108882f0b661efa95ac4e725694ea65e68bf506b6304a9d2c5a70a59442e885939f8bde4e5e450849ca72b167c0e253878b2616b2885d10b00054dd67998f370ab5003e18a800ea6d7119c8a853658bd618e29b1c10321494d7e3dd886ea6bb20ac8ed535ba3d64e1c96553578bd618d29a9c46708654d4626a82ed1ab54d3e98191eaa69317d4207533d8a92154424d50f5a6ce17e487a531b862e1c9a981c88525fb202410752f5a36e4bce11791a2a5c70a9c968c61d04414b0621884272399437629f90dca54f164433a412d825a458e975800ea21710ec21391d8a1df1d1c00250dd8a86126a474c06d2751237e2f9910a91b301ac9b148c9886e232246bc05f25c52356217935c919f0eb495347378c0e1cda466c60b272d1bfe03586fe8dfb01b437e48c3845e4d5a45ec1db25e922b61d792c0914b0fbc8b148a388564ee2450c6150c711cbe02f872e913f01b49e9489187d24d7a19ec1d1067921b63b290dc8347062c0d141b9831a06e20dec18d03791dc63ae877083db07440f641f383a207ca0f5c1d103d507c60e881f0834b062c0d241a78316069a0cfc18b033d06860c581a087f30f9c1fc43fb87ce0fea200c3e7080106ee0c681ba8427074c109420d83a6083220dc3e90835083e0e9820e8f0f1d7c3c3441d87d21072432c43521dd20864368820902b21b440a47f590da1fd23e5c8650f951f7643287dc8f8f22943e34807914a201a445c8c311151fc646187f0909b2354426483791aa20da3e1c8df0f85028e46f80a29113237c444485f91d2217a089c8e90225213e474884e910f22f44674863919a22423f0c8d90fc1115e46b84568f77235c3dd45b9915a16e229ec8a30a792186450853c90bf227c29e4457910e115a1bdc86306f51fde430837a8f87217c1bd41138fee044a007c7c3001d1eee3dd800e8f8f1f1c00747cb8f96003a20cc06708314b2e03693aca57f10b49cf521783b24cf20f7c5e303dd47ae036931a8f23164c3c84fd1832a3f423bfc7650efd43fe11a90fe8e630fbc39851e98c32138a156c0770559047e0cb811e8d5f1da4357425383ba094a3c5c7670f151e3e3b3878e8443076c110421f83b6087a0d9c1930365080e0ec82028403076410041fd83b207f20ffc1d903fd10361f7840c88270fbc209464f8ed6193a3bec7650ef91dee3b2877a8ef31d943bc42dd83be0b72266c3f3099907ee0ec81fa838b06540e247818eca1e02207c3ef081d102e1f7840a868301e41a051e78b36479a3efc0790fbd22fe03b88be8a630f6c2984ec18ece3b028ebc3ef2605473e2be92caa38b46a48e68607000946d6033806d21c9458e240840e91a7131428248838fca21ba002c43511a5000e00281790005084630381d311060842001d163000601ac8eb485980e6076c42c428788be156a140c28107020a1a8d5c0730131466e9bd92d70a5944a603481d327d24d3c9a94411886a1042877c03f082142ae01180cc914f191c335482b8bea20aa438c3d7257d204e409837b114e218a41ac07310f52026432883481df08bc0774003800a05fc0018185000920161928808812706d498b936102ad000e894800323ae18148e28093235608bc87790aa8127475c00191c5085644a430283e9000a076c03990ef22c6044427e8871083647ac440861f117a201404993e8a1df05e400250aba2c613f49a850358c8e174a469c03f21f64b44208480982b61bec46988088e6f08bc39b86f91107485c317434183b60d04979487187d2466a10ec7bf10f9001681a800500c2475a002c003206a001411c91c502f608723f4c1db066a187c10f421da2c6) (ReplayFast.packedGroup 6 0x4fa418e84568f8b04bc27e86f78f8a2202286c111013a00dc10ec3e9043a04ba27cc607104a22c49cc441d883a4a7427bc42b2525107620e84f3a4fa10849494465807e0f9c08891631e75107613d929b083e046c88b806503a605fc8ac80490bde1914452863900e243642ff92932342027401b83e9022213f43e58885083909ee2139292823713e4037846504f649f4322929d00920264949850d083e05e48d0806b09fa04bc440831527d20c5c0c29267045e046c90e427b88ae119427991ed04f64a74117930b243909ee02384f7083e22fc22385f1243a4a4c94d81ff0c2609b486c846704f613e60bf915884f709ec27c886e89ef11940378099008e47b40c2926709e708d4113929d117e4872232c06f02fe4564232929d0c8a49f401f84f3008e47b42f4818524ce0ba40f8882725d63cec27b44f380de026420f84f28c8b012422280988b4b1d0400244f389e64a7445f921d2526184c0c2817902fe499c8d0908d22b114362ff860710b24872279d2930c0a13ca232c4650d3a4a6a279c4f309f344dc09784f782f24682279c5db10de22bc432934122b21d1c0c1926688cb1254231c693253d115e0c29266855f181c118820e853b017c118939084f700fc9c14159856a18743f140e5856a4b4204fc4fd214d001e00390ed000e039404f841f02b243cc305817921be01ac27e812f11020c54039817f030a436c87493e9062e0c8497f861f21ed05661f48073083e187497f831702fe05e486d90df00d613f49f48315110204bc2d786050a1a43c422290ea825f01ac68c411f8d92174a050c73909e5026e351937b0df6221c43a400781ca2364039861925fe0c5c04f841f000605fc0c28179000e040c04d8067093a4e7484a409b80e6186497f83170442111420f91cd224e470c8b091b307ce00fc26a874500c64b8c14e93a323ba13e404d86450142118c22b92c0800f027c20f88d901ca01cc30c817f02f2001c04b8221051212749ce915d09fa019c9b9891510fe4cf49aa86f7023d001e0bc818502fe027c04b80e511b201cc22280072385026e85481111e6e3cd47988f33062e4e8c0ac84f7067e0e740d5809b08c21194069827b23b5026e01f84d507f6478443a85a525d614f409788150349001e8b09127239a186411092ff0512107c001849d055e1d1426a803f00c6220c85481111e6e3ccc18b93a302b20cfc00387e725c21fec1fd937b07fe04c423291df0baa0b7c8ed87490d4a1dd43734007835603a4003809b036a033c23088b923c1220e04e84671105426e41f87f691b346a48ad80670006039404f841f0892012484d9363236e2364302931711024c0434c91b90bea121c20984cf02f214a427e915ca13746d48ad809f00ce039424e861d00e6107c0bf817925fe44ac8b2831709fa426c9b951b5813e112424e915b01ca1874033809f083e181498b887f26aa01241f7807302fe05e4110828901d2026c99e811ea35303948d3c07325c612728afc2d30615456e001869d23b144c612885d281db15242a8849e81d7116422f938a800f03b400380eaa25f153c2ac849aa247139c209511f8c0a176c9bf51198b8a19aa87ac59d038943960ac916091b31d1c39a91af106a46fa447c6dd09d103be30a93ba81cb039407781850e8a43a2077c0e5013e107c0778445111e46a48d3806702f2456c27e937310fa22043fd8315030a05fc8d2911f1e760d549f4488f81de0394032809f083e23648f5887d11024b8418a9301013e111420f818502f205fc8af888f0e52000c87a84b30a4e134c26a9123225e1ce42f693d12261223e394800321ca223c23290f50a4e127426a91970bd644b287ac4fd214e446430b90f50c6d439628c851f1616437499e84ea91b31d140c291c281b7184c1f4806503a6044401f87bf01b62362072c09f083e03bc22280e521ca43b487591b50c2605e486f84fd083622049809350a72f1354294535182fe14a426a90daa3c314b496b83fa911f47ac44784b481cb027c0778445083e03948d491a700ce05e48ad84fd26e62204980817f0a52135488f40e5813e03bc20f800301ca47840bc817f23d62204980939709fa4d429cbd11909aa4e929c1c4d507f5478604f841f23d6220418a8065088a457e0c2817902fe47848af9125270313f49f453618bda3ad630b87490c6d039604f80ef088a473420f80e50005230e2b885ac81cb05e48b0818502fe470c893831d01c9055e1ed839a81df027c20f8eb521ca43c487688c3236a05e486f84fd0836221440480ef02ad4d4e980888086734e8427d83389d6b3ad49a991ac9d6b061475a535d8ae61de275ac09f083e4d4c8e391d923d6220418a806502f205fc8b2912b09fa3ad29a9c69d00054d462d3852a86732204980852a82af061487440e5822200fc26a93a507ce01940e98897112a4b843df833925660ffc0ab85af01ca084a97ad3f110c94b0643783faa3c3457c18e91c0a38b1d148d7516b8ade13aa8b4c1510f7d220e074888307f5459e01d9352a25317941ff510b89fe46fa851c049146317bc20748c38c0e184c8ec463b8c2e1d3431d409f9462027c02181791186437c87684fd00d605fc0c290db235643a4872831d0c264fa49b0841a9d6b0c749f448c39462230c0bf81851d6a000c885806709fa4dcc57a8881260218f439490a2a217)) (q (ReplayFast.packedGroup 6 0x4acc1658289253d10e6033908900b6458c04781010872436294fc0e7243a019c844822d222e016c1078613252502260339089087a44ac93380e7243a019c844822d22b200c488b805b020a02243e9913723c944ae033908922b244ac94e924b01ce487421f829d222e016c3e992b327ae0aba93ec5d50bba17648f692a100aa4b028b4c5fd253d44ae073921d00ce42248b491ed045200c488b805b24fa44ac047527da2561f4c89b80e7243a47968f59292a2d3024c30a8067211200c488b805b0be2492c89591970e521d3c95084d722d2022c3ea87d925c24c049bd852d24fa169c42d929aa2d3019c844810121b209b4166515b80a2469a893c6a905b9118e033908900b6107c23150ed8b361e3a073c0e72495403e02593b08fcb088443892fe8c9b01442fd8309040116de027840c882f019c0009088866317f402a8412865b00bc90840e7a22e039c20b42238c9a094a073c093054e187410f92cd01260a9c30e822100f2004410f80672112403c80580e7253a08e411b926723da0cc4196912681cf4a4c1f491a100ce422402d80930446465c1b69267046647b487690d9005e0274080808b0faa1f4c89b87e5262e4dcc07385b722d1105e049861d222e456c94e939d00f24a4c8d0822323ca1f4c89b929300ce422488b805b082d4b362de868b0b364c22111c0672112107c21282230c71456e88b806721124b348ad91e580ce422402d85d721b247948f68033011d4796033908904da01340ff85fd23ca49f2966c0672112445c02d92cca6130f6c3c752d1822e1332966c06721121f4c89b9293085e4ef2163c2a5058d175e017805b0bad002e0058000a5830c0c100529f80aa4d9a231d3172525024e0498463253947862f487e6a3bb17a48a8910f08c2095499a51c3a676208a8dac5ef088246d28dcc053256946d602788a4a35311cc430c88b10c1469e2f891658602080287bc2eb21ed024e049924aa2c7019c0449088a2c317a48a850f78bce07c2874c425262d09de3ee808e84d717a49b54093a256019c844826b21b200bc13b8093253e4a4c30593928ffb182c3fe485b888218e23fec02f020e4842306c143061d116e22d864e84d7019c844826b005a00cc87491ec84d709dc049806721121ff490e826b0fa610e4047426ba53e183413b9137252609ac98b47fd84ee024c94f8067211222fc88b8439011e1f4c89b8419252510e61359292883b1ff41b2427780ce422402f805b243a22fc88b4271a40604ba135c06721121074212804f24f9088e2f7927c81274a7c0339089201e402c13b801101264a74895826b21b201348f682290466487492592670c32088c13882cc84d7492c049929d005a004421c921d0c1a4a4c1358439243a4a4c30680672112017c875426b80ce422411491ed00aa49f42f8822d24ce017c0168015201e402c080911705960b3414482a9049207d4135839b10b6171c16e831726ee084a42dc6370e9e4a849bd886f226e04bc0bd91a08873019c84488bf2612445c144805b013a040404593230fa5024e008801300ce42241188601047208dc90e9267249647b402a8051009a49f48ac90d908724a4c030809323420ccc97c8289054a445c04e810110b5024e033908900c204448799117054a4be407f8317012509de94f827721b244ac87b515b885e4a4a895d29300ce10b4844411b80f2046a87bd29300ce4224807900b21e6445c87b929d046208e411b921d24ce492c8f68077054a4be4110832d066216ec893c20103fe0bfc131839aa1ef019c844900f2016492c45f921d045208b48f692670be208040ff826b04c60bdc1cd82a9059543ce017810121b543c63058061005e041c875d0a9262d09de94f80672112403c805827723da08dc114823300664a7490e924b24ce22fc3ef8619222e4684875825504e2088c949841d083221f444092e1104a4c0486d810525360b2c10a90f10c6e0dc42ea82df03e543c620e87290e9e4a8427e937b0a5249f426784810882103220ec0672112107c21484250839436e02d90daa1d70b34925427780ce4224876926704ee487411890eaa1db019c844823921d7492c94e90e984da346213bd00f201609dc92550df86de18da13bc27704da07fc9a185bb0b7a0bdc111930f0036087c12983310735436e20c90a9a406022a13bc2ff04ed429e23093172712454284ac03f05d207c2846c0471e6f17ec1004f358a7e1422798c3b3259934662f881fe91b313149ea4883808217a43f382e910f21f340f847e789aa0ffa3f1c7fd06cd09de13b81fa883b4a6c93e85ef1149046e30c85f125fe0884100887103fd03a62fe820080cf492c20e921d00e6019c3f388d909e5019e20e921d06364a7c039811b222e4a4c033841910fe4d5444190d9013a346494d810301d20a2497c831702f21f8c8d04d19883a487403988d924fa05fc8ac888321b200dc08d911706364a7c949841910fa4b8426a841107fe4a742ea8619122b111c31c48d98092110c04c48838236445c20e921d06364a7c949841910fa4b84039817f22b2010c04c87e7088e110c94e886524f91f9e20e921d0236469a3f1c11b222e107490e831b253e4a4c20c8881062a05fc8ac811100ce13f40ad400f8222003c0ad445784da07fa20ec17923424a4c0bf9159083a046c88b80650c2604bc27e8881062a) (q (ReplayFast.packedGroup 6 0x39a40168091174e186430b8f471ef23e5427d84628123012473485eb083e10142208f7d1ef243c40488f8c974f012473480530a8e15545d3847f26961cc433886d509d92e9e7be8107087a00043eb88631efa064c2a785470b4e16b45cf8ccf017612d2234c23304523dbc7a3887b0fbe186497f8f951e0a0c5c02e84ff27d20c5444092bf1ef1101e1ca8383050611a47c48e97174e3dd40248e69080e10b47bc4407809239a40298ed900aa3ca412b802d0326153c2aa8c3f046e08cc11484071f063dbc7a3887b0fbe18647ca85091e0a4bfc27f8b4f19b604a41b48cb0987f4fdc0f74407809239a402a8f2900a6151c2aa840709da30fc11b823304523e0c7b78f470c324d625d3ce971f1211a42ac81930a8e15541fa846b091e334412b8f2900a23b6427584d515ff2e9c05a8afe99a3151c2ac83f5091e3a5c7c4846b08d20e0c1ca828325b6014476c83f50a8e155466852db8a8e15641fa848f1d2e3e242358469005a0e0c1ca82831996015c0c08e691e5211ac2f08f6f046607bc41492db086e4542665cf29008a3b6466582e9030a3dba665c38307224fe25a6caa7169a02dc66553fd85be3ce29fdc41f00014fe665781850615334627584d519a14fde414834b00154fd62208498a7e74fcc02a80491cc54fce73880471e5d26b60cc819501fd11a61c18395050615640cb854703323e2474b93f31e52095c234848d091e0fbc01581db1e8e172c2e1897b0456216c7c144699e52095c0cb8199135a11a42358f7d1eea0fbc01581db0b863d1c20784431cd208a44bd53f387060e5414193f1832e06640ff81d90b8200aa4d6c197033226ac4d6802a90db15e41db886c8def13ec37b93a0a7db0c0c0fe53e7817606929f2c097153d4f7e1f98506a7bb17d42f984e8a7ab1dac325c64b0ab505260a486dd09dd4f4e36886e10ba54f3e2e385bb0dd14f362b093ca84c3021c087425d84c20dd412e53cb875a02d40d245858b0a161c60653c9a43e10dc82253c58af61b549e0c3bd0ef94a7e2c0929ea77f04ec18853b987424ad215fc7090b2e1e3a15dc2bf07120aea9d8c59502c614229d6c70923cd4e9688284cca6d71c749b553a38b264e7e1ef92f6a7271adc35c8e02a71748ac0f591aea713210c14953838c3e087a9bfc6bd05e94dde03b92f8a6d705bc1a35363909a0bca22fc45f01594d562fb81fea6a3029c41c825aa6834c3c14c483d874e0b441a981e305e220f4130533b8bee07f2991c70b0f1d4c3e40f8848a617078c12d92d986f20bca966c5fb0bee1e0295ac23f04bd4a8632d85690ee14a7e1de92e4907b213441e529d8dae1df294dc5f301214a6610a9298a5271f1c2dc527d8eb6191c2f9866aa25715cc1dd859307b64b943c792f70cbe44aa933c2d3061d492e36a9202a43b17d49b35203877647b62b9877ca3cb050c27646b58ade15cc6de86b51b89469e429881aa34317e4207516f843e1a0c24e51638c3a087a8acc077057944ae30d87fea25308a48fb511782760c3a86cc4c50a0d0ca61038328a11301dc01547f785a2081c3fb88470529403688286e8a0130e3c13f48d7898a13a2468c53508e522de16880a68f9f1f3c23748ab8252069a3f0c619043d1f3e44588108d9f13b4274805326911a7e2f881fc89f302e407181bd0d9e13de3f8881c89e7017402f806122dd118e02f842d0c26023c901841a887313542969301007e21d43f3441789aa00fc96c83fe8633045c01543098c26083a0acc07702b1002e005808e860f0a6442387f6855f164c3c7427b8e7a2342073c4d92251039600980ab060e0802049c07701c9019e033809324960aac16540898c0e1d1c87d406780ce422413d808901ce48740c0817324ce468437e929284f713cc044805304f60224073921d00ce4224114822d046247b493391a7253909ee15790d9222e019c8448309253a46d494d810504f60c62184c2af21b20224073921d00ce422488b843f06120c64082924b253606a424080d304aa09b48f6803309f20cf218cc319082d0c2615790d90112014c2ea85dd0bb247b49508309040609b4925431981ce48740339089222e016c3e992b308c64a743038319115649f421c926688c71f4c89b82af21b2039c90e91b5253609ec8f24319869622d4073921d00ce4224303843f27310abe044805301ce487488b806721120abc94e82310c0e0c6495a92a10bb210fc39e85d7116e18ba18cc0e7243a019c84482af253a181c88b8231083e175c3e992b300b622ac21c831924cd10e6073921d01120c740b991a08633039c90e80672112445c157929d0c0e08c42eb834b116a49f49cc42afa22e019c8448101005e039c90e805b2526184c21682af2152118a157c5ef1142024a147c031086e1f9a0f5c5fb03f902f62fe805503fd022604485af22b2019c844912b24ce039c90e8031249602f49eb88d6833b0ba40f540bd81121754049841f09ee228494e4089a2b2019c844912b24ce039c90e822d0062445c02d8439253a022421f808e8113039c90e8439253a181c044924b22b2019c844912b24ce08b4018911700b6024c33b9009201a1f543e987e1104a4acc87f82af115647b4144828b051e0c64164825504da436404e8101017a06743fb87cf25261a7c46a4439a496456403390892256499c073921d045a00c488b84390fa6) (ReplayFast.packedGroup 6 0x64c0cc80cf01a6013413f50e980c221bc7c4d13721d120268f08809179b37d473f4809a81e3fac8f091b51f82065401a93e51ebe017c7c48fd9084a184c8f58bcd24222214404820f0512038c99b8ec69f1308a47c48f3f009a09b49f853e5a82e3e228f0cfd9080e3a9c0cc8195282e3d7c0368613283247ac43e888525c220243ee91e1041e0a2407f8ec70bae39fc04c93e501c62f328f0c63d283a39fc04c864502fe00b40238fc11dde478479f541d832e066411682291f523cfc3a79319200a4ebc7e0541b885a39faa0cc42d1cfe19142108fc0a82f15642a788bf273a128a000c2390001503e252940ea82b0a9407f50f1832e06648785413a5820804a08c30109d91ede2c681bc8f3f1e7c5748b1d0f422c823cfc79f15de1edc592479f8f4e1e7c575540f8326153c2a381950b5a0732a06cf83085e3de2a05cf41046e3fda66bccd7150950260c99407832a0732a02cd211e8e500e1038d9ca80310a43fe53ff803e008430a8cca99a3191c30e838b072217ac66880ef260a1c141a353fd8e12141237ec42d0df9118e27e8462a7f300c40c08e9097f31d349e847fb8c26478a10ec00b072a153c1c585551d2e087475d81011cd201c40398f05056e3de428384fd030a3d1c782838b072206547b78343063a2fe40718cfe843b016400881930a9e1554037807700ea39a47bc8f471e0a041c01781d30c263df43fd8507085a13f437e8b9d1ede02c40c0821d02223b623fdc02f083e184c09784fd0dfa21f42318f6f0ff608c411481811f063ca476c85f10882080408893fd1ee94fde9fc843527ed4fe67db842b1f794fde2108fd484d717d4024844304d54f8e2a785470aaa05fc0bc818509d63b7c2838f091f323e7426a939989fa295a9a5c5c10cdd4b6e049912e95e3065c0cc83ef009200aa553caf114fe02ec55350f183b2011c01550a9883e0262073cfc5206a3eb407393ed202140d67a08fad22b63bca668c1db199717ac1c885550c8e03bc2e9874f0e9a1aba5d3c6c90ef928ce3a7863693230e0c1c8869f27e2014418748ed806600bc749488380320802350c4d31321177621b842d1f6d0a762158e74816715642a784988123018420d400b880e3a5c0488f8301663dbc3a3829d1cd200bc11c843f00161f541a592e1104a22d42ee83ef1eea3de430290fa8bbb1d1c2ee8f750bb64dec04490fb19a23e447a385ff0c023e542f986a503b640d47c645dd832e066498c8ba71e5200ac2ee81db0c5e181c7a3429d81223e0c0598f6f0e8e101c14e888303b2076c7948f470bba08d4303862f115e1a847bc488381223e0c0598f6f080e0a744418747032e066401583ef1eea3de42ed817f02f23b6478284fd082d220e0248047008a3dd47948ed9046a220a14ec43521e24b6a059d0a901223e0c2038ccb25b605ec7828197033206140c08e691db2017408880b300560fbc7bc844d039f13f451940b39d2e39a40178f83072a0e0c0c981d9039e076c13e8f291e8e08ac14e892d12f623b405950a99d2e02447c1840719964b6c0bd8f05072a065c1c181930a9e06649ef802b03b2073c0ed827d1e523d1c01c822b00d206140c08e691db2002c496897b11da0444059c7d501661efa665c0911f063a5c8548f4710f63e549a58f05199610ac7bc4ccb89fe1cd46659399030a39a29ccccb1032e066411b8f29263201447ba8ed9051e4b5c9cb4ccb9962332c668534b832e153c2aa819506670ccc2828170a5b7107c21a843b25973dd47be91118bea09aa854d0a9087e10d473490f180923dd2854d0a90c0e32c474b9399199700b445888b525c20d2c665800b1cd142a611582311e52011c7344cdb8c8e4bda668c6030e6a18ba665c049008a3dd44328ed89963176c2ee8f7500aa3ca25d3c05500a63ca487f8ed8880b01847bc426b88fe103a048ce970ab2065c2a38199012209ac01583ef1eea10147be848b08ce3df42a785470b5a169c5214405812210145d3840695ff1d3431b49858326065457f482d9ef20fbc7ba854f0a8e15543a7874d1f2213a47ca850509a613ec52b45df845a023a234c6d50ef909ae7bc8091080a101c2f5882d08d239a474b81d91e5200e40ed8f4707060e5413e8091080a101c2f586a110de26141138f6f0bbe3dd4135937b1efa3e4422393588bbf10142a385550bbe11143a79367030613b24c2c5590326151c4bd892d130a02ec222844709162622350c1db1e8e01b430981d91e52065c0ca92b3226e04bc9d0841b1e0a3e5427a8171066e0c5c7b78227259511a674b81d91e52076c7a38383072a09f40c9822912f624b405a88f6880b065c0cc93e28123101c74b8395071600b40488f7508d239a421b86a1174e185430c86171e8e0ae47bc8f9500be101461fd0a9257d2e9e2f58193032a18e457fc4bb0399232621b87d50fa64b8489b93af257e3e443a48f948d4302447ba84691cd2005c00c84070bd6444457f8ba70c8e03bc2e9866b0e521a843b686c91f2217944644ba79f1a1a547be4aff8ab2153c30a849888d3101c0488f75008e011476c8383072a09f474b81930a8e155426a84eb08d23df4888846715fe332a234c5eb0a9e155422386390c2e3de47ca8505084213ec6fe4091880e3a5c1ca838300aa0124029827d1e5239a476c8469012110160cc8195020203fc75d40918092))))) (q (q (q (ReplayFast.packedGroup 6 0x65c2a785470aaa066422284eb1f32141c7ce841189aa13f452b8a55012a00aa203cf0900d2074c76f854f0aaa02640378ebd0a0e3e7427e8613080e09ac4158fa11d3a109c28644079dbe151c2aa84eb1f3213542108dfc81630614024840701623c2476f8f991e9601a426a809726ca18f47ce86170e52108437b8fb2880f17ac30c80970c7102c62aa8547009213ac021838307220614023830b00fa15642a7838b068602c477f8ed31e4a4fcc26a831d012e364c2109374816315542a384eb032606540e882271e023b547a78e9505d213546a18ac316da2fb40a980b108c902060c28407008e02042088fa51e7a089c7ad4411882208d41178f2488233cb41158f4a8103010c0238049005a020437c8f091dbe0044021800b06363eb430080491f3200b4208843510de44dc0978f9c8df3011c03e82351dfe3b4c9f985db0e8e10d420b84fd1e6502061c1839106163c4c7758fa51e7a3a8c08882e91f7a17a477581930a8e15542758f3909aa02045618b6d105202d40f94407830a065c1c18547072215540cc84071dd63e947c181cf06163cf411382e91eb6076c0398af100563ef427584d513ad101e0c284070df23d1c1178f6e8df3076c0398af100160d2c204c4490131101e0c281970332073c203823504563d2c0ed807315e24f8c01544078ab2065c2a785470aaa066477f8ed31e5a08bc79281db00e62bc401584eb1e5e4f7c26a939926e90d2e241932a839f011c04441258bd619ba06dc5590a9e01bc24d408984de4d52042d2572721003e007940f130a3faa01cc7390ded003e01c80db001e3b1c0378124801f036c01c800f1e2e01c4092400f81123f0401c8011281e3fac00780851cfe00cc0178f3f1d4e17f44524085801e0d2c06d80891f82503c7f5808521e239fc7538037039d0d2e1a58fd9029a3d7c2a7838b072215540c285071f520d0c27e831d15ad003e01c84071cfe3f641f4834b1ebe074c0448fc100b2503c7f590f11d4e02740c2817f1f523bbc27e831d001d101e1a5814d0072036403e807a8697036c01c8073024b506c7ec40db80720d2c03b8ec7024a39fc06d80891f82503c7f590f11d4e040454f434b824a39fc06d80891f8200e4a078feb1ebe0d2c763807521e23f6478b8ea7005e118a1a5cf5f024a39fc06d80891f82503c7f58fd90c2643c4753802f02024842092c0db032a00e402c854f0aaa01bc03980711d8e3d7c7ec8f170a0e184c27e812f18222bd444280e325f9036e0448fc100720164a078feb01b639fc037807300e23b1c7af8fd91e2e43c40bf81d30c263a9c2868eee81b702247e08039281e3fac2a7838b072215540928ff3236a17bc06d8ea70202216c76386190c2e01d47af8fd900ce0d342878f170a020c946ca412581123f0401c80110a8e155411b82391e7e3ea42fe8201258250449b340db81123f0401c8011281e3fac1c1854f071617bc9b3885b0c7a185430b8c8b08fa2bec3cb8afc8113049401c854f0aaa022473f806f00e601c47638f5f1fb23c5c283861309fa04bc57a887d01b6073e0bf8eee811304941fa80390a9e151c2aa80891ebe01e47ec8f17039e3ea40c085071dde13ac27e84d51bf9073e0448f5f039e08e41198ff323d23cfa0e7c0891ebe049401c80791e2e3f642a7855509fa141c63b4089806a049401c8059039e3ea411685df0faa1f4c1a592e1256644dc45a8fd9275e1be4044900520163fcc30b86a50e9223a20e7c12507ea0e0c2a3855503024b9477784eb09aa36f43d78e02824b10847ec403990123fcc01c8fc1086a073c75388091fe6101c01c8fc1024a1024763809d0bb600ec1f385470ab2123c1ca83830326250c73f8101154e29fc483828500a207d47778abf0252048c1ff805b26bd250e09280391f82151c2ac81cf091e3a9c1ca838303261554022804709d63bbc14284d5173637cc05d8ccc8813503c7f58199032a125407f9001054a3f643008f5f084601b45518231045639fc0238f3e824b00e47e081cf080e20247f98199032a102407f8fd9054a18142118f5f00da2a8c1188124881300e47e088091fe63b1c20484231fb110260e78ea7032e06649618101024b026473f4039839e3a9c4048ff3072a065c1c1819303320fbc98c8285007200ac7ec842b2586250c05a89a8807306640cb93191e7e01240298e7f1dde2f342048fd910123fcc11b81cf1d4e00e40e8840703260fa4302842f00c22a8c763809d0202175c53f8af30faa04943df4aa3833206545514bcd8332065c98c8f3f10123fcc0248e7f046e0e540e78383050a101c7538193032a3f64302842f00c22a9c0808ec7154703fc14482a5262e4c0c7af4277954602ec56041cf9fb220247f9940f1fd643c47e085db032606640e793e51f12118413b80cd04aa09b479f804122c221e43e6910f046e2f3213bd3e5281e3fac8788fc10bb600b4021804d22a239fc79f887900c208dc13b4f898c0a503c7f590f11f82176c0c98199019e034c0168043009a095473f8f3f00c208dc8878f89104543c602790f0a7cb503c7f5842f084639fc7e0804321e3120499541cf90123fcca078feb23c212047e08423281e3fac8f084811f8211844048ff3072a0e0c0c9854f0aaa06649f28e7f008603340bc827f1e2e141c0e790f0a7cb176c302803521d245428f0c3950706) (ReplayFast.packedGroup 6 0xc5c97f821f1cea00849ff82890c1e22442e98e8310fe19043c288bb0cf5062604085eb026e2fe4745809b0c3228cc74386a30fbe397c300841f282e4ffc73a8e830f0a1bfa09bc09b010204dc72f8079282d04de04d861901020d8c2ac854f014204dc10f8177854e128a09bc08103ae398c0a68e6d0bd6026c30c8637032e0e0c0c9838b0a8e0e441a387490e163a1c186877d05d604dc0a580531ce2134c13d4137813618042ac854f0a8e1554274844125b61262050c14d030d026e04085eb0142026c0c38e5f1cb60444732806917f23a2c308832509fe056c403883327ae084a04dc0810142397c73285eb072a153c1c583910aaa075c4d48bf90a120d347458611064a13fc04d885b27fe3a0c23e8db10cf233fc07d82c0813727c44f980810bd62fe47458199002200b40298e710312026c31b8dad26420c1409b93ce8143020405081771352075e028808881371ca43a7809b1d0d028604085eb0706153c1c585470722155472d80a103aa26a47318bf903ae0c4c74384ed09ae0bbc3c7877d04f735c43cb8d6e83af15642a7874f0c7a03bc9fa41d580aa0222050c0811cb617ac2a3855509d639c426a818903aa075c4d4808900223ad47368e65032e0e2c1c88195068a3a2c0b8831f0c2213d405041d7810217ac2a7838b0aaa2fe43a78e8b01de3a0c23e8e750a0a13ec3c28e3683ab06240408e5b09aa00fc1f38e6503a617ac74385e526f621bc43a88c7036e2fe4745861126421a8c9b486bf25620bbc3b68641120e398a0dbc08107060e444d4830f04de1a7a0c4c081084239d202ec00f0102065c0ca82c700ba07842fb808904de01449f68011005a01540fe82df031206dc9f98e7b1cb63a1c2ed84350fce135439e887525d64c044638f3b26d2397c3518e8b066e2cf40b841b7836e07540bd8f1283ab08c40bd8f00836f06dc7758ff91f7a17940ea41b7846210fc76a8f65036e3d3a0c4c00f00ba17dc13781fd05be0b1c9f6808900aa0144277802d002201340f080810a9e0e2c2aa833306c621ec971847d0a120a740eb81891d8a3ac47668ebf087e06de0db93ae83af3c4c7868ecf1e42104478e4189831213fc7fe8fcd1df6176c0eac28f036f4bb479d41898312064c0ca827b03aa075c4d8894b12e2298c1d681b70ebe4d4213dc4651df609ec757446580b613bc0ca84651dd63bdc7718e91087e180c39a93af09a6026c1f3809d10f2308c0a787ca88cb09ec7518ead1d3e104621f8735275e1a8c54f427b80b6040404e84651f7a3f2421f827b0926022a14ec54f0aaa142401693f31cb6395472f8e591d160f9c79d84d50222027403184ff0ff2294c3dd405d858e0204474805d1cc639ec0e88081053a39641b1c07708210a7604083331cbe0a7497186931d050a760318011080e39d414e8e550c0a14340c08e5a80bb0b1c04088e90666275c40488b5002201dc52a805d0202101c751405d858e0204474833313ae20247ea84fd085a3cf4019805d06c522d6163808111d20ccc4eb88091e7a00cc02e887b1ffa22d44c287d3011610b47ea4985a26e4afc7ea48b5858e0204474833313ae20240c9841114aa04040828ea31fce229613a848301a50cce0cb854f0aaa065403c83410665202611b808111d20b1c404843f114a004402792e31d26502c79990f308223ada452c05d046e020447482c710122294769803107de10fc0ed8559032e153c2a38555033200ac9ba80770c0a295409788850fba022c08084071d2522962fa83ef087e076c2ac81970a9e151c2aa819900a600ac9ba80790c0a3bfc27e812f11024c04452921d082611fc22748a5899e139c294873d1e85202611b88e91e5e20240c08ed2901310fc11b85590a9e151c2aa886510de44dc4048f4510f61fa403b82a726ea295420c940a90134afc79942c781020b1c45288091309229673688a51cf50b1e04088b5011209bc028804d002200b402a92e3058e2bc474186931cf52bc65788af516da3a8c7de84370202436c7ea4b6d80b610fc11c8edf1d3a3e644328101274d22d645a8e7b1cca08bc7364af59f5a08e47fb4af19d8a08e475e49a99352398c73282271cd9101e0c98199080d2a8e7b182291e81250e00182291ead23a64a188e91cf52a7e43b936894ab3b1411b8eb693af3c4c11b8efe920f09bc33648b5916a241a4d4c9a9046608b479249a99e9608a479649859f4a08dc7964809847220224a1c9431eb608a479e4943846208dc79249079f4a08c47a548e99cca08ac73148b5847208b47ad48a5846a08e473148099cf608cc79e46018c324d92208c199032a5052203c275019902c62fb827903fd02060bc817f010202c40c281970a9e15540cc84071012111c22285070822076c039802b116a22942aa854709d606147678f0d09aa3c141c183910c0122d62aa854709d606141c183911dce3edc26a8f790c03073c300830b05d2275a452c5550a8e13ac0cc819700e6076c01584fd14ae505c76c84d51ee918060e788bf000d10462a785550a0e06141c5839106861804208831d044e229427e809510b522962ac854f0a8e15547bc81cf26e9216e0cb819913e227cc01544118aaa151c275819703323b547a984111e9d202605885eb0ab2153c04c806f0df3228425146019e02089c78281cf1dfd101e30091ab080e3d2a300cedf1e12)) (q (ReplayFast.packedGroup 6 0x121c04640db812a0206007854f0aaa036c005821d00e2141c0408f831ef23c1410893f704d610ec7be408181b6002c007802d0101036e073809901ce003c1a580da81cf0044021800a8193064c0cc8279019902367948f750082039a045c0410bd2443a040c5590a9e01bc251405d80424c72016c5eb11410006016800100b6003c7bc805d01163df4046808103123e340db800b026e03220dbc00f011a02040168f7900ba20ac7ba80e780b6003c0c98199019e0334230825504f23ca42f480e68313003c040808d01163df40168f7900ba018402d81930332182c3fe9211262e3a5c082887d1056033475d92e1104a3dd413c91dd1e5104de30b801f00423df42f583830a9e151c32385d30c6a1ffc2d687010b4e238a040c02f01023a5a073d15125be443a064cf950192041475d807700ea3d1c44f8f0481934eac7ca408d81163df4007802d1ef2017403080010bd601f402d83830a8e112c1f780c90016087474b801f005e1ff404693ab1f1a1f5c7ca86470c2a218c3ff85a70cd6118425a40c9801e00b4243932a8117003c0168f7900ba00042f5805b01123dd41a580351ef2018410e808d275623249e88f9481131104888405d883e109421492ca805b0044005804f1eea10dc7bc80110016012c76c804d1e52013c7ba802d001e000402d806101163dbc0448f470192185402e828901cd03267a38f8d0192233475d408990f60222045c08b0fb620a2073c613269d03261ca838b057226b202ec017003217ac1c185470c8e1a2c02e866b019219b2045c5e921290006045843f01160004007841f105610dc7de408b81163e0a059c6a50ba5022e000808b1ef102060c981990101022e030800f03260664040805b001e064c0cc808b019e0d2c0668461090e3df412a82791eea10cc79488790f9a0cf2045c60500b6064c0268f290116013c7ba8cb10c0a429a045c0d304aa470c19e4081805a00d40198f751e52121c13c80d48003016c005821d00b2000403b807501023e0c0458e951ea63c04017860504e20232058d137025d022e0408f830116181c10e805b24223de2045c02f1d2d00060008f7880bb1ffc2a7838b0f1d00060058059043a016c7c1842f0c0a0cb4302842f00b63a3c9bc805d00023a72040c42d087e3f5202ec08d0bae4fe202dc00f00b601740408e6880bb0174a068f791f06101411b86051e524c5c04d8885043a3a5c3ee802f0115017604085590706153c2a385eb00ba026c0058e690166185c07380b100ee04dc32380ef26ca1d243be81890cd504de7c6808100ba39a407380b11ef204dc20f91e8826f182c040805d013639a474b802f0016016410e90ea81cf02cc2f58bf88167039c0598f9481cf020402e809b1cd2002c03c80b127fe002c2ac854f00ea128a059c54700ba020404d8e6901ce186405885eb00160044100830307220e2c1a6854f0c2a11f409b85c507061df41c5854f08fa017404d821d0bd6156431e866b036e110405941b78e861e7a09bc05d0bd6026c005801104020204734861901620c0c8ad86151f1a0e541c582b90a8e155431884ed243a17743c2940481cf017404d800b002217ac10090df0bd6017404d800b0022080401080811cd207641ca838b072215541a393bb016201dc10f82bd0c8e174c36686ae81633d1c1168f6e81370134058405d810239a4040805d1e5208cc7b780e701120e541c587e922b221ea044c38b0a9e039c97b8f8d0fbe3c140e8861903b617ac1c885551f2a022430487851ef2143c7c886af07d2140435185e70e56026a073c61903b603bc4168cca8137232c53286410ba5022630c85eb146501767a38f29045239a202dc00f010215642a7838b0a8e155402e809b00b60224073867708fa4c4c4d481370e9e14140eb822926ea06dc7a241d78716153c33b847d1ed23d4c0dbc4fb0f0a4fba09bc09b00b64c4c1c5854f0112039c33b847d0ab2151c2aa81370bfe14140db822926ea3d1421684fb0f0a1ccc70586311c9106de7b28f691ea61a8c396878527c24afa09bc09b00b64c4c04089a90716153c04480e70cee11f42f583830326151c0ca93650c6e1df409b8943088222e43948547083e15642a78555030205ec27981b726ea0ce47a241b784523b547b28f4f0bce10e209bc54f0a8e12942d385ad11c5022602d85eb0102185c5fc863713521d240448051036d039e02d85eb010215641c1854f0716151c07386470c2a03bc9b2813713521d3c3c7877d0d1619ac1558189896e126a09bc6150c8e17ac1c1839103b202241378051003207f43368ccb27a60c3a073c05b013617ac7b18aa3202a08a4116808904de07547d69035005a07f47e293ed05be10dc80880e70d461cb454f405b80b60a740eb85eb0c3218dc04d86ed17f21d2409b808904de00444c8405b83ae0a747ee80810c0206242ac83630a8e153c2aa8ec9083e026c13d88ed00b50a7630c92e3054e008403c8cd1043d016e02d8eab202a040461f427b8bd6186431b8601083e0d8c2ac854f0a8e1554044826f00a2075400881fd273a4bfc1b58ec91fba40547798fc51f5a016c26a803883af0d8c2ac854f0cee128a0c4c19304ea101c069804f0906112a09bcf41202a08cc5fc8fac813717ac04083910aaa026c0ed83630c02186472c841f026e2fe43ef8a331d16397c35780630312) (ReplayFast.packedGroup 6 0x3b0421481670cee08140d880d9052d39a61e881bc9177071c60340f795e2330c50b8a1b117619f407b48bb8cae343c11f8e63103239fc7608709180e22ec6ef4e63875e1fcc41d882904be196c5c880af1b9a0ed409d8a6495e31d9c7348c07116a398c57888709cc70b4c3958ddf0b160f6c68780e307a206f440e88471cfe1c2c1a28205053619dc3c648b5a5de22d207dc0fb271d065e0cb82d5257922d67348c071a1e038c731867d116a39b273fc7a91bcd39b633b8d0f1b120f3463682cb22c6081c8f791ff05360c84424881f0371398e2cd878b1cd2166c97b83871a1e362463682cb040e07340ce87a91bce1c1c3a4821f1cc61a4c8fb4e699d8219f421c88b5942e286c07bc7a91bce22d40db40f181ee03c2732c1f5027e0c42731cd0f18da0b2c10391fa9cbf43f49bb91ee9cb7206441d87c304b20b3c0f0830a9cb3038c1e88884999710a40b38ccb044139569bb916e9bfb4ee46d8c83f102136b606c81b09b4320a45c14ccd9b42333464c4da186c20d5c6d94d9586520de41494d2596c208446924d93a44e1dbc9154d198dca0c3a668c53f036533361ac8c5e917b059c28040f381e600aa112c225117a332e03b81b09963056445e8079038931de6d08d251822320261fc20723dd308e11e839a916b1b6c45a4c11840e2fb61ab91ee872b4bbc4714381871e0e041ca8a62979b0e3c1c0830c81e303c40154bb385ae1aba0ffc30d061e01440ff47bd85ae1b343de4b9b87be2db6466824901fa14041a082c08c9f11743274b3d85aa00aa57ac9f706ae265a0b2c59f02ca0712578c19303992a7e2cf8a9e95470ecc95e92cf05ae174a54fc1730389241e483889e86470a4c19181b894cb15fc0d947db8e361f6a531d2cf22620e6a52ac04d1a3127ce1e289f294a701dc97f49f3878634024f8c0e30379275e0aa81b893632ecc1088e18935b34d40718c32935316fc2dd87249323201c189498587e212624b8cc8104222d024a5d2ad07c9241e3d789068d571aac2e949438b361e2a483c7a906de379a476d2ef1a1d23a603992f891ab100c27742f785ee0e6a466c59f07c211f20a3c1470365232634285d28fb71c542e9465b8cb61f6a45dc0e3110922d63ad87550c6606da44fc87b1af522463d58d78910b162c0de487f8cfe116a43dc7af1aa1218e33b8ec090b70f141e18d3910e236da22bc04d08ad20ce0aa882d8b1606ea415c14309dd20a62b693ca9013174c3f382170689201e1c782848ffb0a04142824905951fe60f0825c8fcf1c1438785d28fb702e412f47d782760ed40d947d58b2a127a072c19901c913e61e884f88313108c0c445df80be177a3e6c43525e91eee211911e8e570f6c9b546ff89964ec20cec3b5222d064601e819c81d7012c075418f807e1f9a089c18f0225028e0c880a28d6b08d4979467b875a175a14ec591053910961db8424880f0ec420343918b360e42196c57106590c2603683088cd310dc9d74641875e4a82280c59d0a01045617e811481cf17e407346358b024f02304c4452145180e02a92168c0313242e945dda5b209622ebc56b27cd169e2b5936d27cd05160a281b28b470edc0a186e3061d15662c993088a9f0e841f2450d8ace4f2a108c56b042114061ee80fd038913de36e84ec89e7174c3b482d7257912d60de84f70219124e06c81bc88cb11642be91cf0cd24b7424682810bf2015414f86e3040110e62cf83e10f1d10ce29f8549085f1b748f2442982ce0f641a144258dae1dea052c2b9057a029484444118766402418644078ada06921c8c6830e0e1e2a19ec0e3101620443f9881710861fc443481b902160f9434a831d05350cb622c84b90919075e19e832d03ae37042c983df07c22ffc1e0837d25ca0e446e24405895e042a1c8cd0715c2038c2d684a50972072c6dd8b890caa0d3219ec1d71b82164c1ef8d0707c22ffc57080e3078215042ae85750ae215cc5c48dbb1b8a02dc1d881a51016205c0de81b90b1605346df85090e121ea46e1432d83ae37041ef8d0707c22ffc57080e3078219441968dbb067a15742b785750ae636f45c48dc5016e0ec40d2880b102a205c47281bd0ee2162c35886bd0d6a36fc6a48dc306de0d8e3848754867b075c6e0833d065a36ec32883df1a0e0f845ff8ae101c60f04199834d8ad602dc1a5c10b0fd61fb440b888911a206f219ec1d71b82164c25285ac8667072c5c4432d83ae37042c9829d8ae212e42d641d795c20f841c5837d0ece1684196859b053a075c25284ad1b7611642bf85a3091a06cc2fa84df02724d9a196c3e111710a761f08bff07820f7c6838ae101c6161c0de881d0fe220643f9837d02160a745c493cd016e32ec6dd87ad1b8a0b1e334877e853b0f845ff83c107be341c57080e30b0e06f440e87f1021602bc1be87ad0f6637146e18581278206cc36a8dbd02e614446df827b8e12142a138c67d0ba509ae09e81b2842302dc0d241d797fe0f041ef8d0715c2038c6e08587037a20743f881d709662b820ebc0af02162b820dbc70727b106c61f09394831300d42ed8605011e23543ea87d325c244dc1ff8515012104de02581b12786403a08ac115224d039e029912281b7187c97f40c98aee116446c408da046440c11890f8810317cc9be400b896e19d2000c0011cd2039c0078081083e036c005932b0192))) (q (q (ReplayFast.packedGroup 6 0x1b5c8e783b70efa151c2c1885a88fb1ebc72892ef0449098e342867f15450896232836f0f5e089416982630dae0edc2d1819d061e0c3409081d9067a29b45e08d391c7a0e8c2b381a3102220fc212877d0ca217dc2be8e2b016e4ee474f8ce4867b1c2c9a2877c84c7394469b83db0e561c2c1e28e45068e0d140b38205186a038c72c881d108e0a6c33b82b2844b1194112826305ab1b5c31a4263844a04ec1da89f308ca1ebc7288db51a6e098c67183a1047e0b540e38c3501c614dc3f5883902161a6c95a42d5815e02e40d9857f1c51098e3d78d371b6a04ec1da89f306de032c7368e29038e30d407182630ca219ac2e2864705aa1b7471d834b015e06cc29f92f7070e0c2c1378c9b1d8a087c5f642d582760ed49df833d04f23342131c7af02760ed40658e291a6e071c61a80e3095e36d44f9836f05aa1b7471d8263015e042c1a587eb0fe21a3c40b884310d60a640dc829b06ea3a2a131c3b503664ae429f826285ab29a4533819d1cca0e3c16a92b90596326c76280c106ae00ac8f7807721f90cf66da819d277e0e1c137847d19364e0c19e42639cda29a45338db5071e0e24126830b036e098c23e8c9b22c60cf67628bec844b27cc23282250dae0edc19e8db7178234e43008ce5016a10943be86511bfa3b32300cbc107461b5c8e78e2b04221fcc43483e50b070d5c64e433d844a0edc23286d706de1ebc76c84250efa14fc2a3857d067a160c09a813f039a3b041f08a9f0c8e4b3c9a580f28b070c4418785f7070e336c337433d844a119436b83b70efa15f42ae8547084a0dbc3d78ed90cca197c19e81cd02423b0421c83e1153e186c38092cf01b2174c4a68a4307463aec0d1433d884a197c33286d7076e1df429f8311061e076413783870f1e06dc9c189c513ee2bd461f8996844b11943d78e51067a0b243d7836f039a36d42cf83e1044a3b145f68c9a867b1ebc69b8bbf074629a45338db513e6160c0578601026a04fc619833d0fc230d2300c36f1cda07345348a671d8210e433e81b68b0727cc3d78db51a6e2efc1d18a6914ce31dc09a813f1866202c40b87e1186a038c19e85371cb206f40dc80b7047a39142c1814d1c524ae41c887090a12198433386008fc30f843f04c778f5e29a4533836f1cda07347608439036e093432392b8986704840a181a30ace38ea232cc3305a611941b4813b076a0c2c3d78c770b0206cc04d929e986732c49778c328c9f09443274c3388ca04ec1da89f3116a16040d981c7015e21b494f86510f6a36cc69a8c33135a38e41a58e27019633841d0823f1d8e4ad21a5c4af0ac60d2a763c8390a6f205c07183230a6e06f2232c465196207341b482d302ce10a47608d2b812606c2692d2c50ffd11962328d2b0f5e11946928ed310da4bbc6db8bc119ca38f41e183a307ca203428648cd87be1a1415c861f1199369e09081430346067c2b380b519b934962328d2b1a4a3b8a695d2ef1b6e0d647274d2587661ebc76c8465116a0b1ca0392ef10b70e8c715885b1a374db410848b58f5e31da232c7af13e61194692834f1d9e219c68d8b83116a2f0268dc46513e61ebc692834f1d9e21a43f98c7710da346c672850d1c7934964f98c771a5634947714d2b8f6a34d2692c3b71a4a204441f87b519c202d49dc86510cb21dfc7134d2590da3494695835919c2143471c4d2b996e14346d34d2587463b3c43387b51dd522d65b088b51681346e4f9834f1d9e21ac3f888690fe60e8c7638c491a4a32ac05a850d033e34ac0908eef1a36098625882609d8f27cc1a78ecf10d21fcc7638ecd8afa15e47664ec7874627cc1a78ecf10d220ec3f98867076e3bcc45a8cb7016a143495a8ec71b4d22d64f988b503993bce1db8c43016a08fc286825f1d8e322245ac843040e05ec0d880d911693b1e3288ec69dd7062c670850d279608fc71c85331dd51fe63c083110ca21fe2775ceeb014d3bbe37188d49dd70b3c2d14ee787c2167c112d163044a2332232c46519631ed4727446587661ebc232834f18ee0b1c6588ee288cb1194771c7b517793aee2578ccd816e4a92658c3a313e60f9443487f30f6a3aea63bc7b51c9911961d189f30f5e333416583e5039a21a4760859f07c21fcc658821118ee47bc3da84651d8a36ca3f0c0f3153d119666682cb0746473c3718465015e06942b38d2b1c72369c64482070c5647bc3f0922488cb0b2c2324edf87120a1276cc7670eca394276ad40710e13b4e9778e509d9f0f942a783a316a13b361d189b10422143466a4ec987460842763c6e30f013b1664d82071a6d3afe2b381a4916b0a6c45a86770dda233275ec17b0a013aee5de82111c4d3ade62480e317a13ac60b881869d5f05b42854ead829a0d0a74fce9f03993aae0b485009d4f22f40e64b9b8d122e6a751c79b1a713a7e0ca83d902ce0d1c3f38e9d8ed609341cd4e97876607dc36d830c8647063440b88430646029a4f8c58d13e13a5603780989d1f1c2c876425b8cae08fc12d4a65908e0a6a065c0cb14c93a2e18e83e49d0f05fc1884e8387660e6c18581f5264939b60fb86db062136862cd92f69b2b4b2440e4af1995620a45b040f99b4232da079c0f901e523b63d58d34916b213c421820706ae365244fc7af113e238c48388b515e2330c32b88ed05a61cac6ef823f1cc620644228e59180e) (ReplayFast.packedGroup 6 0x1d403b8d0f07660da40c08d8907961fe46e680f10ca2086c2c081c70366301c05780e3069621b46eb421b8cbe19946368d0f06de379c3158d89040e0ecc0e6821b060a1fa48fe91f70e5a2fe48ff421b98da194402d8a17191503c66368d0f00ee0da46c482070796060403a83b31b9a03c42578581038e06cc3c08c07015e0c0c071827f021608f49c487ea81e331b468783691b12081c0c083b301e21e042bc8dd704361fa489984d723f9086e1d9838707120c4c14181f50662033c00d92f91db103c66368d0f06d23624103818107661b8c1818dd704fe0a041258389009e1fa489984d523e102b622f868700560864160407780ea01dc10d82fb05fa089403a8765032e092450b8a1b076607343008e6501e20b5c2798a9f02ca0c4459e826f04da02b42a1878085af089450b8a1b05ae01d2300c0750eca065450d86d70dc213cc1318b6c89e70be46f342fb859601da13cc1731da9086e1c3821b039a0f74165421b8766160409d81b304da0c2a052c16b253101de1128a17143601dc03a876504f2065c12484f31bce02943008e65039a03c415b821b05f10296112807500ee09e42798de7142e286c3b2819704920ecc37082fb0326160409d8aa30366029413182f885f7285c12480750eca0ecc0e69407257a0bec13f865f19171dcc05082f889e7285c50d8765032e092436b86011cca073407884f3057909e603b807507660e1c1ee8ee281431d9421c8ec10b3e186c69240779d7601d41d9822518da343c03b80a11b12081c8f7835b1bce1b5c8e786011cca47f46e681cd172202dc858932d21ea05cc188913304f2135c6458dd69d770e1c03a83b31d760f64771c1cd0b0204ec0d9830b04f24a7a76cd1f109a647f275dc389076601d441b82c710da32c41c3822518da343c6c482071d763b6436b8de70c560d6c91293db23dd3b661d982c71b9a21b46eb8635061a2e4413c80b7217e134c85a4ebba53e10940e683059bce0f8417cc79d1bd509a63b283b30b0218d494f830505f209a40d94e39a05a08ac81d4cb188260cc4027827c95470ecc0fa8aa285fb0ecc16387650326160431a929f0cbe09d446f82fd036530fe30e868a852347bc1489228920f166c97b878f0cfa1f6a474c68327a520de1d986e10cca1dea16bc3b30dae1094332865f04de0c3416b875b0ba6185c3aa47ef843e458c474861920a248a411c9246869b185c9e38722847712bc1a640db8a1601cc06d40cb8762084203ac07501960f7c47140cb85be32c4483822500ea30fc63683e1039a089403a8c3f19620b7c44f8dc11a1e0f6c6c482070d6a0f8460380e3070e0ecc065813b1b9a0c2c25481e1021a1fbc41b862d0475336e1d892ba987f08946f587971961239626487030d9a2eca466c597273d1f9630f875881970ecc09d80ca80eb0e5403a44f3832a1404340868702e639b427946b5810e227c6e044938b16124a10dc19504921d9c46688710fca294c03c81b081ef0b4c1a1407580ea32c416f890681cb081c81d40b391ca1dc203ac2cb044a01d403bcd0f142e286c1d98c6d19b603dc1698077180e073407181930276067474e830b03ee039403c821b01660d1a072c2210c32369c0728eba80ef01dc16982210c3e059c1a340f79a1e31b410f92f926ee186403c8ebb01c643d46034075844a0b2c03a8d8901430b4c1a18a1b18da05e474f8e39039a05ac0b08193187d01d61128d0f05960ecc636820701ee301c0e680e3027643e406591330d6a01d403780a122d91ad67a38f490766438499b839b04fa051c17d8dd7066247f426c91f081ef08946368d0f040e0b2c8f7835b1bce0f2c07b86b49dab03cc87a46b5a3fe10e41908deb22da1bd40b48dde81ef0b2c1128f47142e286c1d980f71d3a3a5c0db88e281ef08946368cb10d6a1d2430b91fd0ede47e42f5863901ee238a35ad1ef23ee1ad417d875a9d9b408c847810722013aee8118ebb21f9369e7358f7304723e1a66dc8e900e60b4c6d3407780ee336a081d0232032040c8254ec78dca0c32762c45909453aee11c91029d3f3a7c7b940e581ca03fa74fcf49045a39aa59ec3b306220c3c0fa8b3c9a6b165424c49f781c6301a3f4cd0f0fd24be49bb8d8900f20dbc6f389f71bbe1bc469a8c0701c605548714d2b868234aa745c637232e185c3c64e838dda1d5271dc59b072209c497b4e3985a610a26d3c2210c3e05e41a347958f2a379a69ad2f926ee336e03c90f499a30b4c3858344996308946f44a6581c627c433c8a65103931de7b790fd055a0e6a61fc3b307363a0c09f93249867458c9c1878c97db01cc97f426387be098a57ac70b08712a8e062827c828f15ec0a34a43a67a141a4fbd38325f201e428549c5a61a1b124a6cec51b69216e7608a9f0cee036414c48078cf24d02300c13b076e18023fcc3b7058d08963d282248fc30e8c68d472b8dba050c18845a38a1a38ea2c1c3b3100e0c2a23ec07d030d11963d08e4c844b1194112847d0dae168c31a92ef19ca0e841db86d706de2f0405a85831b6e0b4c187830d1b4e0784408883f04ba19443bd458386de1b5c9778ce517821cac43483c30b063b3a395c0b507420edc3f9883b1d9a369c3fc45a388fa0edc23286d706de168c09d86018b024efc0d982790f01168e232822508fa4bbc3d78ed91782168c76a8db68b47)) (q (ReplayFast.packedGroup 6 0x1d436386b10c821aa408e812d07560b442d886b48d5346bc0f187af198516c60f185b11051190603a8d7b16e232cc161c0b50cae02ca07cc01d0d6201d435482c30d8e1b9c8f7894d0c8203e46c487f313e621a4767464180ea081c67882d10c811aa603a8c551886312464d8c5f16820b4411f83af10520f2c3ae87f88c830eac6558af103c616c69b1880e803b01d40e687ef0b6201d43208c5518be31b41a8801c8c8301d4363801d0b63238c08ec3dd0542167c760912702320aac0e2401d87ba09240ca85b11ee617cc1cd86a9022a449c08e81190dd6005400e8f370c82061c13e80991caa4cb23f7c2cb0fdd1b9e9c1821f0c32171c2dd87590dcd04b60968bc0916b35f43cd8d508fdf07343f788b5119331b43d78c9a916b01d436388e3186610e48f7894d116a1d2491282310456411484691ae8fdf07341f088e28d8f1b1c6a2835d1b111b1e1a983571aa10a36103835305a243f47b691ef0fde0a3405342f5a5a60bd2361c6d90ba502ce2b683b10166101a2d8c28304fe013479b45018132061a1cac025002e033a1adc3f307de13a217cccc3016a2e42112c6c70b621b0a0ffc67f1191020e32484a280eb08941ca8075010618d436b8de725de0be203ac083039a3af403a822519862e4405a8a1b010607341ee8395076e1d940ca92cf059a23b403a822501060e546c482cd18da330c5c880b5039a0f741db8765032a4b3c0ff8de706b642cc069879d0fd237aa0ffc3dd076e1b5c28081fe91db0b4c76688ed27a6308a76ac741218d3b36169821701ee0d140df861b05753b16858831d21393afe00d801101a139fe2c683d503751ede1ea87b6916b22d473f42a1832a1d9c1508ec09d473a243b78e8083ff07fc18685f10eb503f62cf80fd0d123b12731c3c307c90e561ca80829cb717c42f68310948716545214e5588064bc25d6c24f08bd2eae22e88d8967b469c193466d8bee19b24d8c6f50f0d202616986db0d9a2022476c76b2765227e34086870ba51e5611e82bc8a030e3c03cc0fd0a02190403c82b68c830af415b861d25fd15de1db929c88cb22d473f8de884f315dc98a42238f2a34da10dc64116a202dc66a412d8f362e42055c0ab044504365d6846481474b3c051410382063b3408081052171028e2c08193253e02843238ec0810709e410d8581033601d41db810d05be089409d81c706d2343c6618a151432362463682c30366301c11f83cb040e02bc0718293108a212440f87d113e206e40de8109021637ac0a9814f0a6a020c2528e55014604b4899421b84f204340e6822502f6343c03a8cc3172202d41d683b710da375c2868811107e4ad42ce86510ef6086c97247e98afa1dfc32e80a08c8302d45d5427984f2071c320479591da343a232ce5108ca37a235acce50f36330a320c10d00ea08941b48d0f198637a46038d8918da08fc07183d1040e0a4c42286571cc509e608681cd04f20f8403a82df044a0da40c287e91a1e37a46c482c318da1ad40724279821a08941b78deb0f2a37a20cec0b90695043613c83b5032606743b3810d0b024a7c32083e11d824b3c32380a08c83043413c8635253e21b40ce87d7044a286c50b8dd70b360b5c32047d78b021f5a320cd0f180e0f440718651015e0d2c6e6845909061262086c225021915fe1ed932288fb0c2c2fd830e821b09e40e38d0f04f2301c1e880e300ea330c6f48657047e0b7c09d889f1cc637043f68819096206e4086814d08f906762bf819d044a09e431a86d70f3a379a2bfc2251bd506760ce81c704f1067603a82791d462cf4320857f033a0894603419d831a08fc112819d1bd237ac167875d075e22b44f8457f8d6215fa320ccc319c61e6c672457f84f20ed403a8225027637a46878cc31bd61d741d7823f07a619046e6857f038e06cc60380af031a396c4f8480781c6201a2b4c5690caa1dc2403c80713e122b640f837a8dc714bc3b84279915a3a8c13c83b70dc621b43bd877d0ca215f44d88ebe9847308c76a49b1875a02d411f89b11dc736c412f4279915a089413c4ed9841608249494ed5875a0c3418781e10242393c0cf427983161b8c03a8de91a1e330c3ae83af105202d411f880b102220fc12c81e1062204fc09a8ed5061a0df450b8a1b04f13b5616782d3014e0f2c6c446e38dc622b61128b908dc722b43718ebe89e70bf427946e3816a0eb437183b7044a343c6eb850d102220fc95a86510cb21dfc6e64ebf80ea08946614ea3844a343a10dc6e31bae1b5c6f385410435168e41485a291c3343c7518d36915b01d41128de91a1e22b4661465b8cb2435a320c3af0c82238432d4ebb87960f4c6db4537902e14dc4f88db693630eb428689b08f831f0404748ad847e02d44148811107e22b2727cdb104b138e63768758991705cc1854b6d846a47da059c81501652cf61e883d3186d2a8e67180b5177d2a7e5e080b519c923a681e902b046a410a409c7590dc91fe60c588128c57154c2a284ea8c03204441f825c8627204405a823f107e0962182c7f1021d0bf63da87a51c9d0bee2cf92c485af19f4474427984f20732134d2a3021d092e1d18ebe81e34cdc008932c80eb089403a407780ee46dc894904c80ef38e41188237234501d6078807700ea0dbc6f38ebd039a064c13483df05f103c616580f0843714542838dde81e3) (q (ReplayFast.packedGroup 6 0x216c08f82170691012e27980750ff21e5c6f480790ebe012c3f78b911986343c6c4818b075219e411f87f6908b0b445de404b99860db402547718e06132428246e3a09a10ac82443af87ee493a1d5c23f074e1f0a183c3ab0ee10b9e06281b284b7195c11f83af0eba06341838299108a212441d88dd103e096c0de82e70dc527ce1dd8ba692e30d444a5439ba59e0eec53342c787760e6a03cc9f325de073403c82c707762322163cc6d18920f145a0807518aa0ea44f980790f5e326c16389710fe62bc44348b8318bd2bc657a8167036203645784c2385e234da320c6411b692efe2fb866a977b0ea417a8328909b343c6038dcd01c621325cdc025003e03fa3edc65f0cca1f6a050c3e10ece065496780a125c92bc640887f10f6a2bc47134b8386a20f925b8caf508c92d861d4884c8143197c0504af1816e101245bc3cb116d168e63b834286bf0ea419492d30b450d661af8d5106b235121afcaf106b20d7a578cde706aa3622426c0b7109926c62c489b095471944358877093e731b43d28c9c91db0eec163480d901a0ca2475c3d900ea2e446a88dcd075202dc10884af10221fc408580d902ce43d2448c49521e91bbe388875888d315e423442f582520bd22a7c043019d0b6616c834680f301e4621435986a20d646bc435f86be36ca102c3c3079236da03cc1cd168231b403a8c55040a0f74166889118be0f0c1a8854f10d201e437748e1836e201e2be8806916b22d43c348d58daa1d5245ac6770581224645e820490f73b04155886382ce06c2419c6b11065216e387811e90a31a9439141138246044a426c211095e4a92102c2050399201e33186d30ef1047e2be877f0efa1974331811e8fa30f444034205840a310a170c6d50eb50a4e36a8778840b01d416482e1040a2dc45b08b91047e0f14426854f0526219c172884301b21f42426c35f06a22ef457a8b8285272e441e2823f00ea2dc41d38f6d1ee2153c43388691086029c1688b8302ce36b4149420580ea081462a48338ca21de2407c7b51af1081662482e1040a0b9406c880f078a31b2407c23f0dde21143e8c86305311bbe05a87f30dde14cc9e542e582f606c2102c2e10592232411f80b5075a0654760867705ca0f141e58a171b1220cc1088dcd0fd20dfc0b384290362081406c8297108a212441d87d1101d20ce17283c50796362411f80b5075a20443f8883f101f097c34d81671b5a042a172c4390dda3b0433b823f016a0eb40c582e52796067c29986ef108a2144434829901b206c40a6816711220f9495b8d8885cb08fc1f0880b1022210c41f885b04b2213417482e51ee2029a170c07505c21fe66a887a51af90b86464804b0ff20b84414823f016a0d3c41993cb0a661bbc407483390520d3c3f9880f90d2153c636404b80961fe65e087a51721012e02582e19a1e1e9469c404b816a062c164823f105220cc2be880f0ff2012c74c82e121651fe6414823f016a062c1d3850d2796067c29785330dde23ac43487f910f6224617482e32136096243dc8290a9e37ac27986790f0e1b54741404b816a062c1d3807510221fcc41f886904be0964328877909e61b54025884d02520ba42a78dd6909b44e476d82e08097012c855900e906720a411f80b503160e9c0698e9921660b841088dcd0f4a38aa170c3a705c120a61e283d31bd5203e11f80b5074e15f43bf877d0ca2097c42092a90a1a1fe436a84f28ff338f43d28dd68baf4ad46d885d68fdf3aec68083cf1a711bbe1d6818b0fe620ec3e1819f0dcf0b9412c46ad90ce153a167c3db1d1d03e635680f8852708fc1e282930f8608141678428856322446a840ab856202aa170c80b1022029c41f837905c2096203cc23d00f11ad613f804d0d5317c410045b18cae16c214dc04704010a5e14d8377052d0436388816f0a150076464801d00ea04340e683bf1736238a2d1c12926fd0cae36c86cb03fd0bce42582f2825b17b4375410d803a0e7403a86c7021a35ec69b8db5129a37a41e583e510ce0b2c096410d803a07341ce837d05960432111c6d90eb5043603a832b0c821b1c168810d0d621b9c8f7820711c2343c111843913e60f943a48869244a212c11582f286571b1c6a28cf1116a081c61991ee86530ea42b3812903450a868599343235d09861e68832825b0f2c7b88e5f01b20a3200ec8c9003a01d419481cd0d8e04b45df8db51bd20e8c1e183e510d221ac3f987f1042238a41508ce31546168c0cf812111aa098470742a180ea0a82096c0750d8e0734194801d0fde1aa40af832b00ea1ad40f1812d016a16c43b786ee8d53364c99d86a910f51fbe03a81cd06520a863f788e302bf0f741508ec108720aac35681b102be0b723f7c24907ba01e2377d0cb2686472a08cc11905b916c605a860110510ca600e8075039a1b1c2d88d7b1a6e2efc6da8de905a20f2c1d183e510ce213c19486ed0872394437787551c9916c62d886418f5e36222d8c075039a0074165810c865701d445a40e980aa03a2086c6c705e2081c8f79383043e1864773875302190bc63d78d0e8587203c42682f0823b05542c5832b234e06ea07cc01505b90076358801d01f2310c64d82c3168103e600e86b101f232dc6da82c3170503e603a801d03d603e435881cd0d8e04746bd8ce31bd20b440f183a707860f9496382f2823b) (ReplayFast.packedGroup 6 0x19dc33e868304fe094c0fd81f90d8e0ab4171837083f32f4462a8c431d6e31240fc8c9a84a7004c00a825326650ab605691ee8543012c3b3801d03264b3c2cd92f70f1e15fc33e868308ca09fe0c9827e851b02ac87e89ad0f6a27dc687427f8b023492138c2ad067d096e5cd82a10ba507e61e8825a82cb1d9c5cd859b07221e2c962827082bf25cc07189c281f3308c0718c070f5e30d2077c6c718be31541a88c6c815b19044a682f10f5e081c63640a387c2064c3b383bd014502ae0e3801c80f3377c3d78e44803b073403c815f00ea02ac0258767032a10e476083e10c36007469584650eda0eec1cd80ad01de0dc419782b50e2a3a740b2801903f2174a077c76707c206543b6839b077610e47608d2b01f21b1c8f78167244902b674580ef0159059e1158231235e4114023816481f323b41dd8ec10872059c21481b1071e0a3413f80ef01f10a361dd8165003201343ed828282cb3cdc10085f70ef503e603b827d00864cb200ec04b1d8210e430d83e1032a01e40af807501561d9c15f8af50d8e059400e876d0776086c1cd80f9051a0b8e3a682b4851b47bc14691ae803b012c03c8ec108722bd40af801d05ca1d340c28243892a113c1218e0f0f5e370215ac18500ed03e607c8883036d090e04386e281f316f474e80f90401057e025815f04860b2a151d2c50d56156a0afc15f039908ee1e880e304750a8602e802701fd057e055804b059621ec0af42438486073213ac5f90dd5090e76082ab05c9057e03a801d0776057a10dc6650da61dea102c1e3235d02ae0e6807900ea081436382cd0156012c21c8ec107c2186c0b2821b06e247bc12182750541086e03c8075057e0a8c3a6818500ee4d0c0fe880704350a8e8f7828d054346bc34f81fb008e4894118904482cb0f8497f8a5302c90a361158229244a41143a4817902fe48849159173227213f41778d72840b08140e641eb83d64cec3bc427583c6330c3da8ce08487203c6a8420580960f6c21c8af5040a0b9419a8337030a012c7608079059a01d40558891092e090c03b933b2686180c96e821b843642c480c82312175090e31e93eb1d15081602584390e362bd476083db01560814120837f02ce332c21482b5036109060ca8767259e1fa2102c079059a01d410d80d3216623ac1b0835d1af105663a091b6823b0f341a982d1023902ae0e6807900ea012c1f08ec108720654166876704860074172818506e21d340ac80ab00ee0814120424396e2012a120c3bf266508f61e6811c840b00540fd41398752159c455407b8af213a2025c075009635f464e8205186e37ac1cf83c706ba0f94434886b0fe622243f888e3048223b471584af04222f0431a823d05fa092494f865f0ca218d42f9858111da38ac1dd8a6b14da32744f985d304ea02bc0d98243027204cc0b980fb00f509d6087847100fa021c1fa828d1c2108f664e80751afa37ac1ae839f186e0f1c1f288690fe608445e0858107761d9443587f110ce205c69c82cb01c610140dc80af029a06cc1218181047a0e3c1c485a30a6d090603a8d7d06ba0e7c1f28869109620ec67281e3048218d494f86b10ca24c2a102c1c700ea012c6be8c9d1bd60d741cf82751782238c4768e2b04221fcc43483e51052081445e8d3884eb071c03a804b1afa327467281e3153e2f042d88e511bd60b341ae84f3048208141b682a084832f0454f80751afa33941d38ecf0b4e21a4715883b109615f412e88330bb908660b981b2809701d402587f8828b15ec1dc80c50289054e05b8269042102b62f6877a80971e94025407b84924a7c2c083bb04ea06cc22f8139026605fc015821900f5012e0258a1b142e31b427988e311da0eec2348dcd1bae12bc0a985810c6a4a7c4f986d30ca2197c2e982410492071c60383d50b1a02b46588243015e0d2c06c86870576186430f849d097e11340c28758815b301c1248a17143618d4369929f0cbe16044f985d3077623b413a81b3027204cc0b980e702fe02b425a80871b820a36318844c815b285c50d80d908be02b401582a300f5090e0d9864d04f909063588dcd095e31b46878829038e301c2c687d113e2038c532837506f2206425a8229045a0bca0a9c04b11da373425783bb08d2375c5c8818b0752084405b81291016204440a88e70fe2042c06c8153039a158c3af83dd1fa2377c2c484c30a7a114c2ce88bd0946362433b83cf1361054e6e684af172202dc1d4821110221fc408580d9101631b43af8d0f109a0b2c414867911d63624103828d0302054a0d4c0e30969054e8a091632265053e1e989f082571ac45de404b8f4a13cc03a87f900961d7c03a8a15143231b41668cc311c6078c1d383bd0c6a4a7c23481eb0ca2375c79381c7180e0f540d486c71b1246bc168817b03021d3c3a5935122ba44848db91bf0482090c0a781530256189431386f3252506a60e38c07253e194431a86c90da60ef42c08cc3142e286c17c83d706da46bc0d480af017206cc6e681730fdd06a61ea8f27074e285c50d875f214a09740d488392242205c44f82e30f6e4d4406c879485f3330c687823f0fa222ea025c4f300ea1fe43cb807900ea012c6f48b910d8e0b3466182f91b12078c16887f71bae1b542bc87790ca24cec41e90a50242034c24384ee8fef0ea409482c30a19012e753804a8fdf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a7e34f87b91ad91a7e1ae81e3239219643dc8e18858b0b143dc8cdc858b0b143dc8cd4858b0b141ae87b919650b161fb921f0a3a1e9416292ef19c907e60fc8cbf0a3a330a0fcc1f91a9a37245c6833383c602b20fcc1f90cb20cca0fcc1f907ee0cce28e8dcc83f3474c28e81f8826f17ac2f886330e920ccc34f8dc518ca4a7c21280ef04361dec4038b891a9236f465d8dbb0252078c05d8659225a04dc857469f866617ac31987490d3e31f43bc85730f7231e234fc7490e9a18cc2f885eb0bde0ccc34f835d10961ee442787f903c6216c10d87790ae6333a427c7490c6617ac19987b910961e9442780ef0ef215cc6ff485b8f4a213e6cd870b1c2d212e3a4874d0c6617c42f585ef06661a7c3dc835d109603bc10d87790ae637fc667884d83c61fe2425c84b0f4a385a425ce0f05a20d7437687091c1208f4427469f8f4a1ee4426870b1096216c212869f18f9216e6af935d1ab91a7e1ab87090e5210941888e0f1c12167470187f90d3e0554427c1c918291fe68e584d323811a7e42781750ff208a40198341240e1a7c900484fa2fe134c8c1484d9c2e10946b0484b9b3610946a043338be218cc3a6874906661ebc6a48c650dda1eb43cb8dc11b8e1c2c3848d831b7e0d4c16881c9047a2ffa199c31102421ebc4258d830f5a1e5c6e08dc70e1236fc426833317fe0f340aa858b0c4921363d681c91b81212e38587971b8d21261698e96907b0a746c847958f2a474c1199068905320a4175876f23a520ce92a88298ede494a407d255084249723fcd05709a641823fbc80d07c91fbe906842124291fa682b842120b11f8e8208421207d1f6e09084ee8fa340c421090328f2b1dbc83691d5046649523c6c437085a493411991cc8edb1dbc395d06d084241e238dc5510a8613a238ac58f21b11bce2b784e90a9315242d646e382fe13ba24bc4971be91b1e929822724191b0e394908720d240e43d680410d3e1aae21090748d3f134c8cd46818fc607c2327d30d044919062b893850b59189e2b792ae8c4b336c9da81ba8c0703bc21c865d11c118061ef878c88b7197422d45dd8b4223122ebc3a9034516c61b58cd0831301840c443b587460ed210dc3bb0435169e1e689d686b7094443f40f581ea2eb218cc6810c9d052636e835b0292223c18c84ee8b470eb40d243b5875a0ed22cec36f0e55162600a80111d6114de82391f1045a487a291c54d093514662fc84128987038c73444998b2a141a120c5490481125e00d80110199121e6ed85111bc50ab6156840c88fb15442a184ec88bf0edc3c040d781ae128a1e9c023002a03421e7c5810f010b8e03b82e31f0e39ac1188f48877f15342ab8498876b0ec46634147876a051a1cdc561119d0e3e2f7936686ff2e5c6e980b715dd0ab602a82ac86f30eb42d34371876e4f4c3c0427f8a7e09fa1a5c0b716510cfe20780170ba50cbe5ea867b16550bfe024840e85fb004c00880fe85f317d420542f7808e0262179c0b9016a2cba172c0471d290b8e17f82f682af1d9c1698156846f0b8c17882e5045608dc47442f185c608e411788e885cb40bc11891a485c70b8c1728227046623a2172d20504524172171d1c7235a08b481b42ad8766013c02989908487090c6f0851f1ba903ee09a813f01f50a8676290b2852702dc5a5428d9a1a098467c428b84c22b3a12dc1d903be096a13fc5430931096e2e885c31d8d094e1298dd90a3a370a129c5230a3e36f2121c5190a223762120c5510945085623e8d1883f71504357419d8652059e9da8260803b0f440c6801c82cb1b2c361415f87c2090207cc5790b3621cc3bc92e508ea0df434192f681df15e414940ad81761964300867a81570e442cd80ab0cba21ca055c11f11c20df43c7408d817619642eb40798c6a4a6c94f404b8d722ef200ec817109e029c0dc828b064d002e03a804b011a0f6c07783df05960df400e859b00160dc414680d908ca397c31a929f0be601e40b39225232e18dc30b878a80f30854636400b809602341ef83db0722087c2cd82cb003a064c3b380790b0218d436492c50da6002c3a5874f0f1619f42e981d9056a2652005c079003a18d436981930096166c3b38581258a1b2494f8391011a0f6c07783df059602ac005865f04b6174c0af90fc8017012c04683db01de0f7c1658391043e47bc00e8079253e194431a86d30326166c3b38581258a1b2436a83c106fa02ac0568167244a1d249b2878b02ca002c23d40ad97a2265475b8c431912047c0ce8c8080f3012c055808d07be0f6c1c8821f01f20f7c16583db015a19040bd916d03f61ebc03c8c3483f70f6c3208c0700f3055413d807881f3012c04683db01de0f7c16582ac811b07ec12986c700961d9c00e819301f20ee496780ab25de166c1658c3325ee1e3c33e868304fe0ab41b8874d030a090c0464253803a03e41dc82a083f703e4055801d009631b45e88c55073e0f1c0fd8c5f06a20f94433881704c2324415f82158f6a32620fdcc6d132e1d9c0c983b9259e1ebc64d929f0cca241a0fcc1e31aa103e605582cd042a00740fc83bd11921b1c02592ef0b3630cc3c782ad06e21d3415a81fb0026004402380ff011b03e40464215803a07e41de804b0b3615fc232416b82d608541a441f98542012c3b3801d03264b3c16680ab25de166c61992f70f1e) (ReplayFast.packedGroup 6 0x4dc2f785f10e921a3c032808b03de0b340c882ed02fe44920f7c7490be217bc07581770082079409b868f00ca022c17582cd032307943a485f10bde04dc075817700821a3c032808b0ede07e2045d1d524e249fc18d82cb059a483c1448255061220bc412819102fe453a032c68f084207bc8ef929506360b2c166921905120aac12a91130116019441192b3041a0c740bc919883df134c3b782cd043607b63718c8c83cb01040bb80eb026e17bc2f585f10baa1d343a486170e52079492991d324f60bac93682cb059a0a2412a81ed1046209c95981af06120d943f7831717d907960bb80eb026e17ac2f8874d0e921ca4210925b23b64a4417583050f5e220c626404182ee1ca43a4874d0baa18cc2f885eb0bde04dc07581ef10ae209402083e306ce48dc8d8876f05d60792020d2350842496c8ed8041252107be09b85ef0bd621dc0bb80eb026e17bc2f585f10c6617543a687490e520f8c1b391b1246e1dbc17581e5044a209a0f2d1b103de07b485a825503c90d9e21091b324821dbc182420f98b61e9463141f98436220c62b41e5892e4a7c9df8c568083010487b417781d604dc2f785eb0be217543a687490e5205dc0f281f9041e108483c87d10fd20c1602084d305d6193c87b420f8e921d342ea85f10bde04dc07585eb02ee1ca40f281f920ae40c483682eb208e083c41381af044b231c112851306ce0c143d2870918b21094651430598a6109464a420f909a07b20fcc42d086e4734938924d0e5200cc17581f11046209c95988c70d8216d4347926f245e0b2c14482a72412017c10741e583ca10b421b926c83cb417c843903920d2134c1758041044a4c340f841778e5205dc0f286ab20d1079621b883323a649ec3d7803310521a020bbc6550f5a1ebc633829d18d903ae09b85ef0bd617c43a6874901d605dc0f28795086e1db436141e582ee03ac2f785eb0be21d343a486170f2e1ebc0f281f923a61b1c1a0807325fe4634388870b1bca13f493641f98ede1a3c8ea923724fe089c18d920e83cb03ac0bb81370be21d2421081e50ede1a3c8ef9241252a089c18d921883cb04dc21085eb0e924a4409b842101d61ebc0bb85ef0bd617c4319874d0e92134c8ed822705d648f490a91ab059a011473284ef1a9905de3a4874d0bd617bc07581371066108492d80fb8ede4972075c1370bde17c43a685170f1a145c0f2830503f204dc2f785eb0be2170c2e0874d0e921bcc57682cb059a021c2088de90b5203ac3888de30a26376c2ce8d550fa20bac39540eb84922bb40438d8d06a6355418883b30b3a0a743e880fb050a376c6e8822701d60fdc0bb903e8de7145c18281f9026e17bc57680870962419434fc42120e1145e0fc8305075e04dc2f787490dc6220c6ed8d5506a6363438885131bc5104628e85171bb6378c2ce87111aaa0d4c6c643af875e374409b85ef0e9210443718dda8823147414e8de8875f04dc2f785f10e9a1d2440786e31106376c6aa87f907ee0bbc0bf914483cb04dc2f7874d07c60c140fc81370bde17ac2f8874d0e920ebc0f28cc7082235541a98d8d0e22378c2898ddb0dc640b4175905283cb17c42f7813703f20c141d781e5110635540f1884e83cb17bc2f88749205a216c0f243af846610dc8d8430583f204dc2f7874d0d3e0c141d783e306ae32e438587a519cd0ebe18281370bde1d341d783e3a43e108491043af8bd60c143a485f10e9a10440fc83e2860b07e409b85ef0bd61d343a482cd060a0ebc3dc86f30fc612c42538b1f0c822c1a3f1d24f086e416a379c35d06ae1f8c379880d0f4a21ec38587090a2636ba406cd6f109236a23f1cd7b109236d21d7c30503f204dc2f785f10e9a1d241d7817f1cb613bc6b7835d09de2c44258800324c60bbc8a343af8e9a17ac2f7813703f20b3418287b910d6190444181cb02fe1f8c1d78d69160e2ebc2588129228d0ebe25383ae8fc707e43a683e386ba0d5c6a387a50e1621ea182c7490e9a17c42f585ef026e07e416687e3060a0b2c0fc85f10e9a1d243d287b910d60f8c97788831b02072440683c71879220e2f8874d0e923a1a406c39f03960f944068bc687c70d741ab887b0e163a1c6a34305894a1e943c6835d06ae0f8c43d870b1a8e0c445e683b3277e04841428b87015e159c0d18add1022021c182487fa5de0b2a43dc35d06ae36044248db88fc71d342f885eb0bde04dc0fc887b0f1a0d74165887f010e1f4411387e3054e220c21090690d1e41aa441d0750d1e41da43fcacb0b3a2c423c6c78d0fd121ee3a485ef03f20b2c37187a525de390a435c00b163d07ce02081f28d3f04dc2f785f104aa1a7c43582cd03cb04dc2f785eb0c6617543a687490e52079443bd235084248f20f2c1e503c6196412b887b279208cc8239053080221dc112487b90f6487c85a8227008646ac8f8487b8842100443a88c7044a4902435c2cd109f46c421091b28d3f09542f785f10e921a7c42782cd2361213e269884d23791a7e3a4874d0bde213c11985f10d3e0c44426817f10b7411c2699052909f212c426c2550599212e91584d3243d1a7e3a4874d0be217bc42681f9026e1e946c087090a2635da162c7a51b0107e609b85ef0bd617c43a68749253e1094077821b100e1de42b981f9058a1a7c3dc884b109b0d74426484b9aca0fdc32c82cd2469)) (q (ReplayFast.packedGroup 6 0x125e02c86050aa615340a685070e7a1da41c6876707260d0c393861b092e08bc7d786811ee5125e7a884d30f89083620c820d02f21226781822f1e15083602c820d02fa3c0c03681831da21344432420d82fa3c3a0a4c419060a0164106814909a63f3c787817d092d052620c820d0a9a154c282873d0a8a13a402e8149091213ec292448982fa3c8a0a4c54d0aa6141439e854509d21d5c0a48e33045e13ec7b5420d8a9a154c282873d0c0a1514274805d00b213f40978881110e08342698524841b3f3c7a886a3064a083220cc73d0c0a154c2a284e900ba016420c8489025e220444386bf09a6135c7e78ee50d46083418b832117da3e6c2dd81368d7f13f42a685530a0a14963a88e32891315342a9854509d21064282873d00ba12240be8f2309f61d443b28e471c661af426984d71aea0c0477244898aa61514274841900ba1d5c2928488829315342a985051f6a05247cd448989123e5a292c05d0eae15342a985050e7a151427485db06361afc34690171f8e052627d81488833181402c861f068214940978f070636216478d84191d6514962a9854d0682141c39e80590ece220498086f90df61bcc26985248de71bcc7e146fb8e7a181434687c509a63f1c18d8f768df30d0437c8f070d1a0c6c78d452589fa38dc3d185248df33c1c2ed8f188ddb32843cb8c9e8c534d1c3144335a26e1dac3b489870ba6187c8f58f5080cb3efc77690ad10de44dc032861f23d63d72032c7690ece1c8439184f5066a01947ae46a198fa31d435e8c4e8c5331cc636879918e114a61a2822d18b9125e7a88f9b00da1cda153c76b0ece0a9c61f42b98c523a0209bc05122c903ee7d582391d01017609b85f1057203ec02e85b50913154c2a284e90a9a1bb42828f770a523e4a0a4c4d31c6501762a685530dda14142f8876b0ed215140ec86310ba6017401380190d5205247bb84fb14ae13542698edd0c9a3e4a07dc2b9026e12242f880590ed61da42a281d9092e18c42e9805d004e006435481491eee0b7c394807d1f2e1d243a680fb06823e4c74f86a081f73e4c78385e509a603ea24bc5f105724f447cb42b98be2176c15c86370c2e16d424b86bf8aa61514274854d0a0a401c7e1852900cd125e2f884890bb6465c31b86170d1e125a33cd0e90cd116d63b487650c9a18ac372449780b23f1c8019017006a178495f887d25c24dec0c790130c9a3bd215cc0730bb604dc2f8876b0ed215140ec86310ba6017401380190d52052415c87650ece294453b8a5d0caa3f0c26a84d31de2193480342b98eca12ec3cb87a314d104de2448059092e0ae42ed81370ece1d942da8e170f5e371a2dac68f0f0a019a15cc5f1114201641cb838d0eca1d9c31e91e905721afc2da807d0ece19e474f8f4906da500a35fcc7f0cf2311a24bc5f111423e3c2f888a10912018402c80730c7a04dc25f8729202e168419c4489892e1224314c5db1cd516d669087971a3d122624b84891d01125e2f885570a9a111c45082e5094512262f8854d0a8a154c73985e109123a2424b86370c2e13a42828e8d0a53134c39684fb1c65125e7448e730be21dac3b485450eca154c0ec84971d1a185c2e984e91d46134c52c44979d1239cc02c86a3092e39748ad8e82892f1ca474490ad09b221d44638ea30d7d122673985f100b21da43b2864d1cba18ac37287290e923a3427d841681171dac3b2866a80e7155c2a285db0116123a02cc059083e01cc8b485b48613155c2a2848b01361222039c30900e601440a186a8861301cc20f863d00b20a2407485b4851315142a984f680e701cc02c8e7d085a3f5a039c059087e10ac73b4059808e01cc35480e900b2125c7eb4213891a475a039c72b00de1534010876b0aae1da40ec805900e63f5c2f8876d0ba501ce39580711e2201cc7aa806f1d860b7c2a6838d07260c2410981c5069e08bc18e834315362f24071862910a9016621580588427107c2a28553092e14a48b487c928210166395807100e6016439a86f91eba3c5416582890df6184c18e821310620c540bf93811dd91be6395806f083e155c2a685f10df11cd6395806f0a9a155c39a8f870edb185425147358e5600843b5876903b20d9c2e985f108423efa395c04721511bee0c28fa6891b155c2a281d5017a1232379c5db1eed1b8e18f8c608ca713ec20a43f98ca60fe20d0c73d1f95057640a81a080bf017c0ae8eec8d8f1ea46e246c3809a09b499a46c19f8e1a342ed8fc28d57176c34b8faa8d031a342ed8faa8cdb1a347d7464f88d645422edc76b0eca09bc33645b58b6a39cc2168fb88b6b108421b8e768a5310ac7cf45178e6a1d1c7da4497885610d47dc441182f23c521f1cf9f00da3d321d7cf5900da3f4a1b3c76b0ed207641f785fd0ba50c2630286071ea90c162ed85d91f950bde8b484bd06610bae03982f684c717e43134225911a205433d420d89f6183c37d41f98e924ce200ec3c7073e0b441f2801d10cd07be3b38262826f18f409b81ed8c2e18e20f2c3b70ae64a720c8c45925a903ee3e284fd0b6a14a43629327112d03ae4c0898306a225fa05ec26d0179022e1368a5480cb184c988404180ca079402081370bde17ac3a68749059a086c04580fb084220ca045c06502ee03ac09b85ef0e920ebc3d28ca30e12325428981ec80cb0794020817701d6) (ReplayFast.packedGroup 6 0x26c74d802f020e003490841078c2a1a547c740918d36041c7c5809b1d35022e117833a80e704dc42e406f800a17f402a85450aa6504a032c13709d9003603e839707320e341718da6801312941df4005800a0024006869b1fb5003600484a506120172004c005001202440068fd70be239dc22388a100ca3f7a006c0910012003400280590ed61da42a287650aa607647dc8fd707ce17842f8807322b601bc77484f11fc242b426c886f025e022c2e9412f8bfe185430b86191fbe3f947aa86430d46074c9584073800a0e341c98f9f025e01cc30b86190c623f947aa83450e7208b43714073800a04bc7cf85f1001a1dac3b4876503b2174c039899d0caa12dc4c5407383b21da43b585f10ba600147dc822d1ef63d5403988bf08ae3b0c750846b0202243a097c05909c602c67cf838d0726185c30c8fe50a523d52048c697001901be3b48765082d019602386770aae153474a84a2801b00147ed85db1ef500267e98005800a0c240068009025e3e02004c005001a01bc7f48fed00121a347f74009801a00140378fe90012155c2a680651eb208c41178e79030a3e8a037c005077e0034002806e81171dbc52c406f8ed618542ab854d0ece1a2c24d82ab1f01003600283090ed6155c2a68767031200342f8861501161a2c24d82ab0d363e2a006c18901220014184806f1f0e01747fa85e100b20a9c7ae81830d860034752406f831201bc15380050612017400485570a9a1a647b082311d0202c424d406f800a0c2402e8189012201640c1809300de459c437913723d61a647b0406f81263a6c7a4804d00120014118806f1cd50036132800c81230014184876b0eca05247df85f1012205247df80051f761dac2ab854d0ece1a447e38f770c2a1a2c155849a831300141df41838aae148a0a4c0051f760c247bb812f0d323f0a097c76b0eca17dc13786728163011c037c06f081102463358fc280cb024c24d405d8ed61d945df403ba60a0efa004c0050011003601d864e801315342a287650ece16b4314400580b200240328605001a193415c872900ba43ec00288af226e04bc76880911dfa0d048f58ed681231814329405d801a17ec3b487650c9a18ac375830300ca181400480590ed615342a981d91dca3e6c02e85071e1e01ac27e812f1d72264c4408f510ba60c5430f93e906423f3a02ec00d0bf619340ec805900ba00247728179089a39cc03093910fa644dc19a92bf1f9d003603286050012017402c87690a8a1d943b3855303b213a4182800d03423f2c31788af116644dc0d7812f1e1e02c426b8ee502ea113473986a1257e024416f83011f9e13d47cd833506ca16ec98d40b19f96154c2a284e900b20e141c98c75089a05d4772817d02923e6a006c5530a8a13a403286050012017402c8189001a02c463a844d0306063c451873d115e001489b812f02fa3b420c7c6050b4a3be2058c4d309aa3a240c18ef8801b019400481890c0a016400684d309aa3ec47448ef90e8e05d487d8f1f016222ba006c065060a154c2a284e90c0a002402e8059070a1d941c98c75131a32342268047001a05d4187820118a217dc0c78fb121de3be20c7c60507d2228c39e86b3116222bc00292b125c20fe4778400d8c0a15342a98507190e13f47858747001a1eea032c00900ba01642a685450aa63efc03284e91ff6134c63a844d031e0c6c0ba85071e2a13f4643431b9f4e3fec1c283931dda052618782ed18a1019602e8fbf0012016432682b90c563bb426a8c7508221132004c05d00b21da43b2800902923efc73e806100ca0c6c2fd864d0c563bb437584d50606061c37b8fa71ffe08b41a08f5c863701740a48fbf0012113402c85450eca154c2748ffb09a6380c7c385db0ede3fd2032c05d02923efc004844d00b215143b285530e520ae42748ffb27261cfc269872d1ab63e9c7ff830100c90ae62fd85b4829300240a48e7304623d447bb82a70d8105260a4805d00121da43b282b90636105e2fd864d060618ac375431b80ba002422680590a8a154c274831b0bb61d943b38f9309a6380c3cb8e04863718140048697200e19e474042b99b4e39bc2ed823101f63d3434682a71f5d0526302805d0012113402c85570a8a0d3c11c822f0e8e369c7398e670572176c0a485fb0c9a115c3158e5d091e395c26a846b1be50526739834f089a15142a984e91d12134c3e28e011cc20d043ab400980ba01640a485fb0c9a16d43e48411082e0024770822f1dae3b742ed831b1de21a3477a441780b201740a4864d0bf616d43e484111f361bcc1178f511eee0c6c3468fc68013016402e8047029219342fd85b51e6e0b7c208886510de44dc43a92eb1e7200249de44118e523efc77684d502f23c5427e87c50b5e105a106c4fb1d9600e20a4c05d00b215142a984e902923efc7fd818f08223e9c39f85e509fa105c0bf8eec831f134c2f280590a9a1d942a981831dda063c43a92eb260205f42838f1509fa4e5c79d86b71c69052602c8605060a05247e58419025e3c7c0be81490419106602c887d25c2063c77c8183041b3ec41178f671f26176c18d90070d1a404a0a4c6050aa6151427480590a9a1cf420c8149041a053427e812f0a0e2204980849709a21d943b38f7709a638dc97d8e3489a30164302812f11024c0427e85db03061a5c7e193971de1))) (q (q (ReplayFast.packedGroup 6 0xcaa16bc01905ad0ae600c8e3a854f006448340f3803203ca0f7c01903dd0a3e00c8a62851300641c041b7803206da132c0190fcd097600c93d2847300648954231803211d2115c0190ffd085600c85d28057006401542138b2e1c243c54085810a0a3a106c0490819068630391e282ef01842168338820f18f430b81770c7102460f1825c804f05f43ac4019820e024400c80268293164c3c5412f8b6604bc1138b6c825f47bc1159224811b078c852407b875a023202ccd950379009e3dc87b314410066097807b00321ee4506401980b2083409781490f72250401381a10aee25944e7819d13ce00642bf412f825e1ee451341498f720522106c7b9142508061dd92e4834306540d041d587c20afa0e2c81704c106a61e881a8835f205c26141a18ece0bea0c7c3bd036506262be857683070b441aa86f1047904de37486348033006409b8a1a8293006450d812f144e0fc40c983f3004e1d942ad81378b360242097c7ad020f0064005891a81171b74415405f87b616c2013c0191436009c5138579141a147c288808b1441009e00c87ad143500862b9889a8033164401083f1004e006425d849b00be4bbc0e480fe80bf006425d85910b5a15cc02f87970f5e28b202fc05f14ed01962b9938680bf1e5c3d28a26807312ec22440198032280c00c80650b56017c01c819512d2242c07189bf25de041a02fc01900ca04bc0c98137121500e602f80390eca28ec3cd8a36826f25141d184a5097228bc6668210825f017c3b287af146d01961f885910936019400c8021004e072407f8689020f1e9451d406f8b1e141a00cc06f083e008400c809881f7163c2d6406f883e17242e083ef00de18e405e40918f72024205ec42d087e10dc93540b1884210ac833407b8daa01ea037c5c9083e01bc210843520e6170431c407b87de0fcc03d40918f4628b2045ca130f460164516406f883e17042e483ef20c610ac31c906680b3166c02c406d886a41ca02fc3f107e6017a032c5911309017e2d585a90ab50176218869e80b30fcc9fe403b816e1f3a01cc7670b264b12017c4470c7900362dd85c50cdd002627591a109d900160028009001a00e4267802e80730034004803b1f4600141b3805900ba3fa430b861900710176006800900763e8c002836700b201747f7861d0c3600e67e983af00723fc202ec009001a3e04004800d000a07543468fec80770024006800501d217f42a28553060604dc276802f866212347c0400d800a03a42fe87690eca0034326830300761ca4372805d005e01ba02ec005001a00ec0748303088201ba01dc06500be017401d800501d2003432683670bfa015402c806d053d01ce386850480db0b7c3b28767099e1b740368c9919421e6464f406d847208bc72e8e771cce083430f8e8c80cb017c02e800501d20034181805500b215341c685450726154c22182e505d602648b4842f00e231ec86c8343091207147038d9902aa4ea202fc03b000a03a402c85450eca1d9c2a9805f088645a4217806c80bf0014074800d06060d9c02c805f1cee3f5c22080b080bf017400280e9001a0c0c326836700b21da41c28765072601948b482150882017c3f28f5c80bf017c73e406580ba0014074800d0c9a0d9c16f8059099e1b7403284411dda39f41068fff0c3e3d7402fc22d00bd019601d80590eca1d9c036405d800a03a4006830306ce01640328e6f00ba3e9c30b8619088202c47da83e322d2133c37b4065800a03a4006830306ce17fc02a8059088602648b48f9f00e2133c3e28f0a80bb003400280e906061aac7b9403b800a03a400683030c9a0d9c02c82f7099e1b7425c91d70886110402e807300763eac7d38e6f1f3e018437b80651f6900ee26785a105be022c01d8e5d1cee3a041068e8d0c361a34742403b8eca1d9c01d408b9dda39f47eb803100c200e42968fff113a187c3ee85df1eb901ce00280e9001a0c0c25c91d700ba11041b387451f563e9c032851680df1d143a08fa680db383470a87991c250036002800d0bfa04dc2a2855309da015414f400d800a003402a85fd053d019630d866c807708e4376400d800a03a41c283930c19002600283670012129430d83be8013003401d806f0c460014074854d0aa622a403280090a2e1414649400980120034037869b000a0d9c02c861d00da0754039406d9ec208bc7d540658d36001404581d500d9003601d800d000a17f42a285530f920192036cfdb09f6019a01dc4a5000a17f41f7876b0ed200ec036408b9ef613ec7cb406d894a0efc00285fd06ce186c2528331091a01bc02c806d01163b7409b807280db001400683670c361294198848d00de03a416f805900da1f24039408b800a17f400684a50662123403786230ed21d9426b8f930f92204a039cf7b1ee63d240458f9680db3e4c2ec873d1ef63d247cb806d0d464e8499486c480df003434d800500de11147fa81d51f0d01be252800501d245a4109806f02860e141c9830f0dba18f47c3406f800a45a48eb800d0bfa154c3e48072805f0a2431e400d800a003434d8fdb03aa3dea006c69b094a00141b3800d042602f40ea8e811d5200bc7d5806f2006500407d822d1fea18647b0406f8c2a113a017c005094a12340378330801b12943b5800507de1da42fe803b1cd6024434d800506ce17fc07480591f16) (ReplayFast.packedGroup 6 0x1314957874b0a110cd614f80cf069e00b44ef81cb03920e7c4a98977078e0e541f2429f805a288c067834f139a072c0c2836d127a278c168835f141215bc14f40cf805a033c49087af1205033e0148017019e072c0a5856f0392048419a802d092e123c01680cf0242072c0e48029002e052c2b787af092f288c49e896119b620443f88591053a16b450284a5016e042c3cb80e314524bbc4dd40cf866a00b40678a231242072c0e4848f92a625dc1e38395073e0f941a889f90612100e3d28a72872b21a43f98ec9053a2922190c1c911e5033e19a802d0f5e240c0e5893d0642173c2e18017004a118432a80b7019e19ac864909905da02ca19ac02d13be1ebc4e64321853a2812016c1cb00590c0e49780b9128d0bc625e85ac829f03bc36a847f09dd00b627185cb0b8607240168343029e24a44b088f307520bc41b6818112b6257c1e183e510d21fcc1948ec912de25ac23480ef08060cd419042f18392053c49488f3068600b42b985cf0b96170c2e8829d072625ac4b38303016e123c86183f712dd053e2b981c9005a138c2e785cb0b86005c01485d105e2053c477829d072624341818909091e052c488812907ee45121a1c017004a03344768394829f138c2b981c9005a0bc40a783c7073e0a741c98343091e346c1cf87f71479123e2e785c308d203bc1dd866e8687172c2e18017003e026431c84f085e3053c1e385730b96170c00b802506da0a741c980cf0c720d0c247892d05e20b2c9778496891f172c2e1863906da0614247898113d227ac043862d016e407a247c57303ba07642479203077609f435886d50e960b2c24491e70a19123e2e785c30cde0b34077877905e21ac4244898e868723bc480890d06860de490188f886871ac436a848912210c8631c82f183b6076415a414f8ae6053c0c2829f9306240c49e85cb0b86005c012829d0726033c50289ff016e021c31c862d203d053e481893d0ae6173c2e585c3002e1744012829d0726033c50289ff060602dc86184212189027e04f90e4805b138c016896106ba256a016c4e3005a0c2423c80ea805b0d3c01684e30ae61d9400b802903b2009414f814f240623b41dd86d5019e4b94967814b0ca2016c4c183510a520bc419080b7092d0c860ed81df13d629341a1814d1cfd0bc674882e91d25053e14f81db03ba0bc4247858d07aa140449e89a513c60ea405a84ed1016205c4738e7f0f6e053c19080d9116a26ea280c3510a2d13b61a780170a46067c09084ec891f28a41a889fa88f30d4c1ae89e285e3005c14f834f03b6077c1a1817302f213b400b8025019a0d3c0ed81d9059a11e427882f1091e263c094909688f315cc2e585c3072618e214fc34f03b6005c0ef8903124a0d441e3858d12020d0c0a68173037613b4294402d89c600a400b837d08d2052c2b9889b06fa11a42e88029005a13342b992e50ca20e2c1a78765002e007c25285a90ab6114c23c84bb0a520a7c408888b0a9a05c4280454d86120f5c2a68a0f120639644dd454d892e14342b387a5124a293405b8472853f0a7c291830907ae125c1948a5b1222053c4e0452990321fcc14f85230612143419484968a1b1e9452d402d8ae60df49728469069e076c2c785ad0a1a148c40588170059148e14f835112720ca44f7429f927a0ca4504402d83b60d3c28683c10b86005c016851706a224f45148a090b1a04a40dd831d053a12ec14f9135140a0fdc4ff451793c61e944fd450d82de4eda016c34f0e120ebc3ac84bb0059138e2b9852913aa145c2c785ad094a072c49a81c9139a23fc28688110fe20a744e880b70f4a042c4f093ad09c5145e4ec81c90396145c1a7895d0a46202c40b826113960c244f083d50f6e15341eb84e311fd148e49a852913aa2734286c8ff0a1a3b24291454d8b16076c0ef826103763ab44e545298a2e0d3c0ed801703be11a49e284ed06fa0e741dd8935024226840e4817312ba23fc38a8343016a27644e58167033d149636a92ae8a2f145c0e4895c8a2f072c4e6893511fe0f1c1d18517134223b468d89d08a47268447689d089db15cc07786d509de1d6c27680890a91145e0e4895d078e0de414e89d089e3076c0ec8237125913a60c98765077a4b3a20ec2e9083a43fa271c95d01c626e2268c7a70f36299a24bc7a512ad123e4bd80b51259123638c83ae89130d444224475873e0d741f2445b817202dc5ab405d817a017422bc0b120c510be03a8b1c883304bc4bd44178036004406744118116475c2ce44038ade100c3a1855109d5102688d84fd227506ce128845a8267160409981b287f305340dc43f38bda4ba21f8c7190e2608521f7c58709850f8e05a8ee327990efe38486c906e20ebe2cb878a873315cc1c9c4bb11350e3625d8064870b0edc3be43818b2615cc3c7822b25ed0dc6341867d04290d9e1b387970f4a31c21b3cca30f5e31ca1b2c321063a47fa18fd17d063e45b219fc00b122d0cee3be853f0a8e1e3c96781b6866b09cc166432ba67a4d3218dc8c90f721eb46384315877627cc10d92e50cbe0852115c61b25ca191c11543098e161562084c10925460692182c58f11a5055e39281570e41006600c86028607006419f430180320dc2055c019015503e600c80f882cb00640b2411f8032047a17dc01910110bde00c889e83ff00640ff42e38032)) (q (ReplayFast.packedGroup 6 0x1d3c24b449b8222172c2e1873b15fe076412b81db234601a488591bf0c221a8c40243db83b2095c8d7831f0e8a0c448de82ed07b50cd619a831f08f30764188847905de1cec1edc3db005a277218fc25703b6125c3a48349063e278c4fc805f0f6227d224bc5cb0b8618da23cc3d904ae076c8fe822724550cd61ec82570b96170c0ed81d9030a11e4519833488f3172c2e182ef0c6e11e41b7805f07b511e61b789cc87b7125c4e643d987b2016c47b41ab87b606aa1ecc3d9130508161db86e880bf145c02f40cf840a145c06741ab8e1606aa07ec39f01f908161028479142d123e1ae837888f31e945354429817637f433d4419934a24f405d8a0484af21fc12b433f867e1eb43dc8a2284af095c067440389a2288c3d48a1c87b3266c3d8805f13290f3e3d6800a80bf072c02f43978976127a076c05b01d9095e12b8517072d095e1e787652812095c16583dd259d0f3e1dd82cc872f016c48e87b51205095e02d8917039a13a412b82ca872b076c0ec832086d713141a3c59500e50b6e38282db068d0d16020822286870ef41e743238bda17ac3bc429f86d60a7a058c42d0161046e002811a81f715bc07d43038ade0e4a17dc5790a490b1e2b788d683e717a40f941f98bda07e20eec38903b90a6e2f8829a856f001479542ad83a63b62153c3cb06450a863b28d24853f0f5c17d429185f20ab2144c36d0ddd02861dd80a084fb0f6c15341dd872e0a220d9c5970f2606cc1f841c38b2e0fc43c741c1898a12620d5c1df03b60d120c7c765058d033e14f80ce81fb0f1c4b8826081db1ee43da89170a2e2472075c35106f1033605b850080b7063c06683bb00b6123c07683df067e12cc07e80af0f7203aa07ec0cd077603b41ef81dd03b203de165827c81db03341dd848f00b613a40e640eb937614044b040cd81d603b402d800b002e009415080cc81db005c01280eb019a13a407683df031d03b600b802501d6034402d85cf0b96170c0ed81d901da2e6c07e859b0d1603dc15a8639096e127207bc0f7132903f65cd8017004a034422c80cd253e120c24d40f78f72260a076c017004a03ac0688459019a13a40c981ad03561d942e785cb091e070c0e0868b0ab603b4241877e81d703ac02d841881d703dc15b805b01d60a4450b89a5127a4f3440887f10606081408780fd00fa0b241ca8982856f016c2598a168523016c50b80eb01460812075c05b039a0d9409d813d02e606040bf83bd09d203dc2be85c30ba21df4374800b056e03ac3dc89e307b60812075c1db03b20c5c18f8749040a01dc1ef878901d62e6c148897c856f016c00582a189d20b2412bc3df0409063e0c782058f721e8c51440f7859a03da0c7c05b067d04de2c384f882530ea4108410388f227341ab89ca81ef040c0bf8185025204dc0a5836501ed052e0ed81d9214a42c411390b2826f07644bd898912fe02e4852909705d242ca094c1df03b22002081c05b002e00a40ec81030b0215e407b81cd072a25ec4c78137076e1ddc0a5812904ad040e02d81db03ba0764081818f01ee073484b90a5072a26544c1897b131224b4256839b01b204dc1be83b7056e25fc4be82e909d904de24782048207016c0818136840b26544c187a7133d04de0ed818102e604dc4c0897b131202e415041378b86076c00b81d9072a04bc07b813b027a104c09b80b9140a27442718204826f076c4d989a5135e26844d184e30a3e212c18f87491369040e02d81db03be040c0e681810851040e02d81db09d20f5c1ec8b9b020604ec0c0813d02e612941a4813706861d2431a434383b6076403b8403132a256c4be89890172140209bc5c30ba204da148c29121f9016e0e5805a850b42e434d90bc80b7143449e83030a2e28741a1805b05090c0e05a80b7134a23b450242858b861ccc39d8741218242fc75a90ba80b7143428b8a1d068615cc3b285cf03ba077c0ec82cb13060b341dd88ed050a1df4328805b11be1e741ef8a2881ef03dc181450d8a2e143497781c90a2e172c2e181db03b2148c47682c90c6e0ad43da89988a47145c29187b5138e25d4522855381c615362578529999a3b22291c7b5129d0ad615a812e8a2f0794016450d8f4a1ed4538450187de13c60718d9489c70d74075434586da0d1224bc4e313b5017e268805f005a0a7c12dc36f03be076438482bf06fa322c28540f7816a02dc4d5405f8f5e017c016849680bf297c14f825b03b613c41d9848f12ee0f1c2c5829d0a02202c40b8261037627e40a6805f01ed1406524856b0746173c2e181dd03b20694057866b050913c614f89b714be096c268830913f20a74524867b1016205c13081c912ed096e3d7895281ef076c0ef81d906d203dc1be830b0286096a247c195091d13b61e2837889c71ec44ef44d18f5e125e3da8a6e891f1d9c1f092ce88331ee40054257a242425c12b913e86cb16040c74325819e13443d78a72863f1064192831f22e50c96192836523dd1066916836522f9100e0ed81d908310e560ed81d906bf42c480c822921490cd68de91fd0452414a190d1af208a08a48f7412992fe04a4496429f8f5e100a067ca230f2e28a2016c02d019e0d3c14f88ff12420c840e5817b06da0604477890312020b441af8911066a219c40b82611226163c1ca4335878e11d447b429f853e1ebc19a43958ade) (q (ReplayFast.packedGroup 6 0xab224fc0190f95126e00c85b8892f00643e3447980321efa236c019119510be1e383c517c9106605b83ea88072f9403d8bdc860f159435e830687fb15c425e938687e34a9420343ed9b2a1eda1f5c0e302161fac3f688171112234426143e78f463792053c0a7162e1ed457340a787d6029a0a7c3bb03b1029e57383e707da029c3d78b190ae60c7a053caa915020f9c1f6830915ae2b9c1e1859307e22b141a880a7156a1ebc1ef93a30cfe2c643c7805f100e0de458040a795ce0f9c1f6830915ae0d4416883a303160f0c11f837907ca2c044338869014e1fcc3ae85330652175c58c8b0b0242053c03243f195ce0f9c0f287af16310fb658d87a515cd0fae0e583e787ce2c521f4c21b01db166c07643e78f722b9a1edc21b01db1e3c38080ec872b0dbc736431f8722077a180c5ef045508960ff8504802f165c26285790eca1de497286df06fa0e0c00b864b25ed07ee2fc840a80330064180831e81a315e40148778803300641ed831f0f4628aa00cc3db063e03443d68019057e084c3848a25070e0f7c4de83910156281c03d89a70436077c01dc1db03f608aa00cc3db063e1eb400c80d1033600ec0e6401981a20c7c2b083e707d628941f483950af203bc00c80a10ca2281c4d3822508d90fa618f84ab0156281a1edc7b9063d0f663868754877f1c343818024864b13245d941c38c924b92025c2d106aa012a078c6650f01034601d80d101e1045e27f927281a303443dc893e81a31e8c06887b9145503463d683bf01a20c92061c16d0186031e0b983648187030c063801e81a30c04011c59b0b021d940c980ab0c6a4a7c1c881df0d921b4c0e181db0ab613340118015022e03441b243bf8f5a0c049e28324872b28442888a0a827b04f41b2433d87c23f42192c7b914490c7e01d80f086031ee43d98a1e81e3002c48c403b80760c0419e8a1101e2144c500430180760c0401d83250076282c2b7831f14560cf450880f11402241428d8a1f06124e1c4f284a504c22064444829d140e0f9c1f580b70ad611ba19ec03b053a281c19e831f14560f9c1f58905060207242b580b712c611bc44687f525de26f40718404867b00ec2c784a5067a230c503433d807603c450084a912090c7e01d829d140e1d7c01d80f114020c040e4890512c612a42c6856b07ce0fb41f5818b016e0c7a01dc1c903960a7419e803b12d90e0620582f90bf21de219ec1cb067a118401d433d83920cf40e5892a867b072419e88f480771ebc3d287b50076292c4a48a4f148e15cc0f2830913a627b41a882d101fa290415f837d08d21df40958a3e80771e94078838112b228e4253803b124d0e063da80f1072a0e0451a84a70076248a1c0c7b50ae60e0401d891f25de0e4447e81df00f623ea1cac3c712aa25442b981e5061224dc49d839f06a223c4977839107ca24cc0ef8869126220ec05c865925690e06252889a86e30e2c1c181d8866b0f7c0ec40f1866a03c41cc81c912f10cfe2b985ac867b12bc01d43358f5e03c4192c1c912c500ee1f383eb1d9215ac01d40f1873203c218fc86108dd06e62c6878681e306e43d780f086171c249a640f18616072c1808905063e03c451542f18ae20bc2078c905036a0fa425d8393053a4bbc86e8a0701e202dc25790d0863f15943ae818d07da0fac2c6885f1016032c14e8a0686170c0c50541b98396248c4aa8a2507460f1c1858a750b220e4c14e92ef0a82292c4e4821101c6202c40b8e59037229840a68506861706341f683eb0ebe1634185853d102a3b2414e8a4a862b1c74285430b8aba0e4a180c1cb127d0bde2cc90d885c70edc36b833c85af1eac21742c180ea2ba215cc075163d0a8e05b84f109850a8625c92a6853f1ea45ca427d972a1e5c5cb42658ae60974972877906fa0edc2fc9331055d097623f82f884b713fc27d91808493092416042578b2212e41fe4239a30213ec8c240838c8e020a118c617122a010401741f185de27140f841c38be619240124017802e070a0d9c017036508ae00b8370842b005c1f841ff802e08aa0efc0170629076e00b83be83b3005c1c04019802e00620dbc017060106ae00b82a28157005c05540f9802e03e20b2c01702c9047e00b811e82fb005c14f414b802e0bda097c01703fd040e00b82e281e7005c16b40ed802e0ae206ac01704f9033e00b80f280ef005c150405f802e06da02dc01704c900b600b825c8057005c11c4029802e08c2012c0170429007e0158017803e03b400b401f802e016c48140178806033c2018017067e096c01640178806005c1b7802d067d005e014801f00ee03540b8802507b2095c0ed81df03b204bc18f814b072a040c09d830d07660cfc02f829d002d052e0bf802481ab100c0d580ce80ef072419f402587b2095c0ed801f0052076419a83db004a0c940d580d506fa0afc0b88439029605f43a6807682970f6412b81db03b204bc3a48311020646bc23c913881ab06ac12b83d901aa040c0bd8179072903560ef81d906de0c2a012c3db005a0dbc1ed802d07b2095c0ed81df03b204bc185831106fa1d2415780ce802f0f6412b8017004a035420c814a87b70cd41ec82570b96170c0ed81d902f618dc097433587b207640ed8257056a0f6412b81db03b20cd489091330452089c812818522710cd612b81d9066a45741ed849b237a) (ReplayFast.packedGroup 6 0x14632a8ce6809b080c028804d06c913462ca84d120190ed61da81a48a1f05cc0e044138092104a27cc76b1755033689780cc89d71c3431040cd8b2a127486e933d019912ae2558636843b05ec28540018002087432891e089a31d942bc88d88957185c285448d889e112c2f79196808b012402284ea88a701c486c42758d6a0a0a129c53709a61354129864d1096414c11691fc84a7409489c822d2265052e3ad84490296113a112c22509a613540bf9156844b49dc0bf84d7229506f638680410c7105b60bc84988297012428c412d8c7217b43aa40f78b764462079c5bf0b8e18e2067c44f0896010420940cda7aa1a2a01dd1050259009e013803b01931ee43d98aea8077009c01487b90f462bbc15f838704261c2401d40298f721eb45764027805223b401380c78f72052a039c7b908a5009e01488ed0f72114c3b393ad057e0e2c07b80c9004d00a603984c50f72031c1d7814b0b2e0eec2bc80170efa197c01482250919031e3dc8073098a07a4185845281830eec2bc80170efa197c01480778d061232039c7b900ee01cc1d7814b25de20dc0b680f3018d01ce03b87b90b2a2394060807308a5030603b88e5057e084c1c3822b06de3a5a03bc7b9019e03041d792ef029601dc063c7b31b9e34445c980cd181101de1cb87670b2a064c1dc85810c6a156c9e78077018e143a0a5c7b30f5a37b2060c0cf0f720304013845304361e8c2c284b30b2a374c5cb84d1181a0a8c4058d15102e1dc4086814b1b1e0f340de81bb01b2053427c40278e120afc10983870076084c33e82bf0e12165412981d70ee210bc013827481831ee4060845303ef12ac0fb44538f461eb46f842538f5a14746ed40cf8f72114c1d78169019e094a229c7b90f4607543d68df102d2100c0ef854109310ebe3d187b31bdd03ce0798635253e123432f802c80e715dc286854100e500ee10d803b063d07de063850a82db3b0421c8713045503de2ca88e50e120ebc3c78389070e0ecc1c8822b08a607dc07b816d2555143627184248a0f01043ad44f98482141a148c40b0bf20a420dbc57d036d070e09781b280ef070c03b44f18ac2157c5c644d19bba355c1948b96899b36f45c483291a910e5e1dd854109921df41cb92e4874b373c05b8b92804f009c285434380924d22180c3a507462a1a067c49909921544760833d07c22244067809703fd09d63a88275089903c61dd86d301e10866227844b0bde104a0ffcd3508960c0422740c18e121bfc1dc8eaf0a160c2c0608541043105b63b3938d07be0b2a063c16d02c6030406340f38b020ee407986830686138c0ff83248997344428f8d0a8957160438681de88e7150479a44538cce198401240f7871207dc07b40cf819e132c24c442f8c6218cc01244038e1a142a159c4c90a1103160b682b28183030406243978cca1ba2159c163003d04562c0811481d703ac14e82b283d30eec23440eb872e03ac97781e905660e5c07581cb0f4a029c257849b25de15cc1c98bbb016e3b2440887f109a2043a153c65908e103ae1cb80eb085e0e5c07581e901d6126c15980a7072e348c20181c9183607946b18ba9074615cc184831f1b3e0b2406984ab19a63a64153440381d60e5c24d8403085f1ed47104403804607a63d28e2481d70e5c22980eb0f4a029c1cb81e90f6a2edc6978553185907a61cb849b056615cc3da8bb71c9234bc03d80a119bd03ae1cb87a5014e0e5c22984f101d62eec6998553186103ae1cb842f09360acc0f280a708a615cc184831f0592034c2558e99080607a45af8cef195203ac67f41e983d2038c2a68b6f169e0a9c5c0440388062cca229c1cb0565008e1de846900450e5e27c850d1b96029c24d82b309f213c46028397198202e425781e525de353c6f283ed01b2114c5c780ad03c631aa229c5910c6a4a7c36980830cdd0e5e1dd83351bca372c25784cd07760cd46f285910ae607940ef846925ca353c3438dd50ca2158c0e58b8f016e04a41f6881101b2222c238847307ee114c1cb8dbe8a1b4bbc2668de489f3029c6e584af09360acc2b98d0d09e230140e58b8f0ad601ec20c8cc10ca20802278c1c9056513363ce8de0892f086c02f42b3814e0acc00543ab90760e7c1e2823f0dce0eaa062c0c5003d0ace15983e683d30e8c1cf8b6e83cf079c0f484968567126c05382b325de1ee45c78d0d0f6637842668cc100f613e2266c3d309990f6e1f080ec87a70f842cf83da85671ee427841158a2e0f7c1de81930eca0b542868635253e1b24369800d025e0a3c159811505ba0f4c1b2450d877a18d4403811f0d92143228bc21b03be27cc286c12f0e0e1802278c49b038e16040538c050f66378418f8cc109e204dc27cc0ab1b9513c69778d0c89db1c0409744e98f663782271c6650cbe00921f3c7b907cd13366868b8f180a03344768dca89530d1402f449b8936378c26692ef0951133624d8d31014e13346f181c9185e038c0e58bb90a9a0a7471140cd895a0332266c49b1c8a1ee46f1449b89364bbc3d784cc89a3382c0438c96899b1e5c6f2449b8f5e126c5c78d0d099a029c268856d0caa12bc20c81c91809134614e8dca8937072c26642a7847e038c1e28351054e1ab224bc497093513361e780a6895712ac05c80b7169d12ae66980b5175112a63d28e4a803300643e042ad8032))))) (q (q (q (ReplayFast.packedGroup 6 0x12a43aa4113831a05aa050c5a1018e032408980a301c2158405080eb07e60cf406c87b909661ecc4678cc481434bbc27a80c90b42031c08980a301c23b0433b87b90f6634441218579014233141cd80dd01b2218c6c54113a5de168406388b90c6a4a7c2f9858103260a3406482df022603ac1f987b30f723444662813703ba145a089c8b9051a03242d080c709ea044c4768517095a1ecc3dc8d110a0202bc09e8242822713d42d080c7117218d42c08193051a03243b387b30f7212cc6888cc50a0204dc057851702660d942cd8459079e06449d240e18f72143206ec3cb05a20ea40c593cd016a08fc4058811116e210c41f853b0ec21d8c99f829504b2036406e80e103a6082c0d881e7029a044a074c3a905be078407487db048d02c605882dc89d3168422d44d1873e398a05dc3a901761964048448f8cc6197410a44338f7213a2161c48f03c60ddc26842478586175a045c3df011616743de84330bfa091a29fc5110a3914ce299875486b70d4c1ad45338d9a08aa28fc7b90afd13c63dc84f089e71ee42da435b87a20d6a278c7ad1b1913a63d68d5485231044148413586d204d2268c3ad0b8d0a8e25782a28943158c2794497843633c2101c2df040507c601e81f085bb15b45be428f85ba0a3a15ec18106c9084e03c8212842f195c71841dd88b213420b5c2d1115a09820b0c2bd042e077200fc36d02d60f5c0b0801e890b121466b445f997a19546634457872e2c22203d17909fa48e21aad19f09fa4a2209cc0bb05a20d5409c43d9801a4d5a1a5c2d503990c366f181551b1901460288cd8800b0c34002813485e70d2c1798bd8826b0b4c0528135049f0664127412f8d9a04ba05ec5591ba502c605b85b880db115c05e80b100d904be36d812f1d810f3e3b3859b09410d8e3dc85b086771ecc662428d8f721ecc60442038436080c14642e38426239419d42038f72080c1f385af05aa06245c785bf00f60c7c660420391ca0f3c1b7820300e60b8c109420386de1e8c3dc86d707b20d8c31a8cc9040601ec5cb43cf91ca101c109833b86de0b8e22f8362851b086c0af828d0f7213a2146c5a1018e1ee43d98c09004e2bac66280e309660e6c2808b93015e1f5a10dc21b0f7233aa10dc7ad09e20a34299836f04361ee41e7421b8dae15dc19d8425043614fc1c3865f092e017c3a986150f150a36278815f0aae147c29987b9076e1b5c3be857d06de329c5ad8d090f4619ec68a880b05c60d8c40b828c8aaf13c416a85338f72344a28fc7b917c113c63dc855682bf057c3dc8ceb079e155c3d68d13076e11a40ea8d0b0a2203aa1e9c7ad1a250f3e3d18d1482bf057c3dc8abd09e2057c3dc85370f7216841d583cf07a63552278c15f0f722af40af87b9038e14dc2d08cad16ce0eac19583cf0cb235540558d4a875f02dc05a8cae87571ecc6a9415f8f720ebc0af886d0b420eac063415f82be0eac12142f781d614440b4c7ad1bb5057e0b482f7004e07542d081c7067a0364278850d0b32031c28f807b0a66057c571451f8a3e32fa2cccaeb07363312299c4b3119d14363d98b9288bf1b6c115419189c206421cdc4b30735101e039857d080d0ebe3dc83af0f72117c3d18aef00e621b42128ddd0ca20cac664851107e5117e0e38522880f15dc039415f876e057a195c23f06550eae21c83e106de0dce07686db0a0d0b661e3813e82c3058416c435b85a2081c1308155167902460488db1034905c600a801102e10c9e83e842b20e10c96029840e83870eb420341b78b0203520cfc7f30b46067c29983aa836706cc32e8663038608543688324836715f422f835b036e1b8434281b285eb4c3c99f40d58efa4b942f980d4847b0dcc11e404d877a1604966804c85db35e43d08d7c827f0e8c2e44139875204e435c82f4826b04d409f801e855b13142cc4247825e4e7a091c3b10eba0b4409186b305da1aec3e18327048e0ab222dc2cf018d0fa60bd875487b3239436b836f07b2143218fc21b07760e441f4831f070e125c439845b0ef5125e2a0865f09c61dcc24b86ae83eb07d400f41d9876e07622e5c3c507cb0d5c1f245c986520d749b645c78176393c33d4457817a115a20cc56b0831170e29780588b831ee43d68dd08b7f1ee46e541f18bce07c22dccad3016a32d22dac7ad172916ce9778d048b631eb460545af8f5a378a0aec15d11250c3e3f988dd061d15fe3d68cc686770ecc3b386d7084a086c32f833a849f093c2bf45a587920f1c61045178f72145a2cfd2ef1c5d107620e81d5018d16662bc93dd002d161e1b581648b0b1e8c3dc8cc88aff0f5c983456d94f602e45a4402d8b024a7c006802c8acb1ee43d18c0c8ac71ee41d745598ab22e5a0d3c1a707ea1f6a24fc49f10f1101e33d80bb1dc50c3e1d88625080e0484057830f15460a0a1a5c0b90695116e3648024872f116c54480bb156106f6262839682c706f431e40c382c6030a232c5eb0c7d08d63a38234818f031c232441d80e6238a1f9c02701d50f8e3a483f281af165406b401d86a20072099c3bd026508d611a841c86570eb41f14085886e0212066c49d019a186c195455f878a0f1c5f3402d876e00b43be45598cf633220edc6d303b5155e3d98d108a7b02ec55245378f46355a292c7a31b1d148e3d18b968a3b1e8c6ee45178f66373a101c7a31ba5) (ReplayFast.packedGroup 6 0x211c03f820718ce0a8c59d407fa3ea1a5414b407981d218cc01a80e1061233e401a830907fa18cc1ed83930a820c2c5f98b791b0a126c2c582a2806b0c241fe86330f5e04bc01a80791b4a03a45c3854d01c60f6c5fe407981d200d409787af07fa18cc03c8b431906153407183db17a501e601a812f0c66038416583090c62087c1fe820718222fe40a482af06fa0e2403c88a706de09d203cc67123f21a6c25d91f4806b009c097863301c20b2c1848631043e0ff420f872903ca047c032807903fa111c2208133006a03941038c1100fe47cc5fc833923fd00d60698035010a2ce405c8b3e810b02d405b8c40806b42c480c90b7216a4294104803508c617a484e808502e6425a099c0d3016242c485b835f26b504be3d7863301c20c241fe8631025e31146828cfd03ca047c03c8ce9194a0b0c5ac412f81d204ba03cc593023e18d403c87490f1504be31980e10f5e0ff41cc83c318962d9469483570fc103a62ba839281c30384074411f8ae6077a074c3df055d038627693a28193009c5748ad906a22b1a057c6d50d9e03ba005c027039602bc00540c3830a1d6a057c0af00ea03ac06483bd0186100c08f40d589f2161a005c00b01a902be01380af03960382057c02703960324074800b15d2009c0e58075015e03aa005c0270396002a057c213015d045624085b68207009c07040e9804e072c03a80eb019203a40fb88e281d3009c06481cb00460386005802701ab2ba43d78b1e8193072c05040c78e7a1cfc9124075839601d2052c0a50f5e1e5c6f740a59ca61e946f6408b8f3a1ed46f8407581161ebc03a87a5011501d601380a100ea3b4c0138075022a002c59040a1804e002c0138ae90123009c07040758396009c04880c700ea024405080c7014a009c3d78ae8814b0b5401382b88143009c04880a1092e01d455b40a1838e024405080d5014a048c3cf40a5804e0bb2050c0910192028401380e9004e035405281030247009c03a4103963e21b458640a5804e35e45638d4517de0d64378823d0149028601380a1012203a607482d7004e0b02074c0270561028604880d50142009c03a80e18f6a2c72050c0271af60ef405040d5804e2ba403a8d5081930244064802700ea145458e40c9804e14546bc40c7804e002c56340a1836e116a048c1c70121023e20f808e812302443d780a0815f1e9459040a5878a252c72c40a18142072c013886a8143072c04887a5004e0244050800b1525028601380a3014203f456c40a18142028e013800a8143009c1de858101aa2c82048c1cb0117009c0058ae880e70a2c545404d87660da4127813505a6457c05281f4805b2b2c6b48ec916e900a61e58122804f1ee4014804d00e614dc436851d004e15940af851102d500a63dc8027009a00a4016808b01460b545f4402d804e168406380a3051900a6977802d005201340af8132805b00b40148027009a10cc2d8851f032a057c21c8ec1025e07bc1b78506805b009c026802d01422caa016c08b005202bc2128651005a01341958090815f009c02680a117d1022e013804d014216c2016c027009a02845454029804e0134050828c804f1ee402680270a6e1684250807305aa2312013c027096600a2013c7b9005a009c0da85a1069600a401680270bba02bc9d6808b05ed02be026821b040614440b48147015e1402016c04d0866009c0da81328053009c026802925de1ee4074821a804f032425987b901c21684063804d020621b42ee802d0676009c121402d8b42031c02681030c6a1b4494f81930a2e0edc0648255026e00b403c800d0436094446681570c0103863dc85a1018e013408183b70efe1944476886d01920cec0d980e102760d9405785010362086a0d9c32b099606c60d9824282071ee41d540a19d821a240af4091a5de086a026c0a100e61ee40268585004e0f9c2d084a103d214fa026c7a30f72028463980a1009a15940e381e301421ee43d18aef096601342b283a70b42128403985230ac202d44678091020603643288d1501de0f7429f8fd101d5013616f8255014201cc2ee804d253e18d43dc87a315de12cc2d084a1059a31cc0f1800303620db415e874f09063afc15a800d25fd06c605087b90f460b7c12a80730bba31cc0f182cd0b4212841de84690a3a18d4358938b06a61494086851107cd064630c8348831b0a4c65e416b9d5603aa09ec35109a1040e2b08313279503761b6805b0eb1028697787b901ba0284081813307c212cc18f80ed05921b4c21c83e101da01040ea80eb1d8204f40df8495080d04f60d8817b0eb504ce2d080230399040e06e80a1156603a601180ab063e29f4571807b1549037697780dd020610e41f080a115ea071c27985611d82009c2d08ee70f721eb46c682d1090e1c1c33e80ed02ca01041a2834f06360b2c07482b482074bbc1b180dd004e00a43dc84b30f5a0f4c28080af11720ee4243857b04d50376050813301ba071c3d680290f72168420e8ec10a3e13cc1cd80d90206121a06ec7b9014204cc57a87ad1b1a00a428f8ec10cee0372081c1b102f6040a06ec3d301ba071c27941338a3e0e9c05084e909e20b44977836309e20f34014851f09661ee40c682c907a6166c1f78137047e04cc40f85c106f619dc3498f7f0f163e1425b804103d904ce1f780e307a20bd2081c67f0206)) (q (ReplayFast.packedGroup 6 0x5a401981091a92075c0ec4109804600646e380ab02ae012c28a81370a6236fa010c023053a065200cc0230f2e37140848023032a0084078829d003100860118195004207245ff40bb804607240ca40218212008c09d8dbf0156055c6de8567032a1e5c6e281e500423524266880b102e39fc0a684b9080636ec08f8cbb0176319209dc4f50f3a00cc0118195053a00643cb8dc482131e7401940b5875a02d49e592b50a5e06bc41c40df8f5200ca055c02303960652011c0230f4a051a011c0ab0f6a00cc01180df031202aa011c02302d1037e06f80ab03961ebc3da8d1f02d200ca06fd2ef01be1e94084819f15f9042605584b90f4a02ac3d780211c2d037e3d292ef0156072460b40ad86f20ddc0e1403b8eaa00ec3ac4033815a037c60980331b85037e14e813a815b072409d403383262be200cc1cb0f4a07245ff81570ae607945708d491b7636fc094856b0032202c0ce8817026e39fc0a68c6501ba02ec65d401982ae0ea40af818b0ae6162c0a3875f021203bc92580af0ca213040ee81b5094a1e944fe8dbb19762b842b591a9017619ec467815308aa202c06f80ad0066205c00c81511cfd051e0a381c91b8e051c60b8afd053a067e0cf8dfa810b36ec0428bfe83bb15042a441d594f200745b541cd875e09da0dac2b11699067e1e387af0016055c764854d0fe6038c0cf87a510d2028c0da85730aee057c6b0847518fd06d668f92ef1c2d067e3da8193836a064c0cf8156836b06d49778e14836b1e0c103419f839604ea0c9c19b0f6a34740718292831307240e5829d02ae1ebc57d8c150aa637e20b4c15f02ad059e9778d0682bf079418481370392057c9778ced17c6341c09e80fd10d203ac3f980170652345a0afc1c90b26057c0eb8bff15c24bdc0a782bf0cee32ec10180ea82bf07240f2806502be2afc5f580e30a9a12e46ac415f83920c2409b835109a221a43f9832902be2a3457980fd01e203aa0afc309026e0d4426888690fe60ca44338817079607240cf815f01fa038c0c980ea82bf303c9258bd682af05a40ab8ba302be2e840f28b6902ce2cb45c48a7f078e06245d28309026e4bbc1a884d101fa2d744338b9d01c6205c0c9c3f904f506263d28b8882cf07240b4415f8f6a2e220abc7af171104de6c181b502ae2fd409b883c82af07240da4137836a072c23087a51b3a2b440ea80e325de33ea064c40f04c61032055c0a3026d02460f0809101560784064815682070dbc0fb40c9863e040a055c1cd01562bd414540ab8312079c0c9816703c203241e187af02be0a2c1bc80ab03b906260b38193051607843d7815f0312077403d92ef03c5095619488c1060d067e0c5839f016a067a0fec25503fa115a158c255056a2a9c05a8b98849f1d94127429785621ebc3d28b26852b0a5414b8aea831b00740c680b517150ad600e8aa685632bb43cb8aee855b15bc46c42978f4a2c9214ac7b50f3a2bba149caf91bee2e842a68dc281730ee4173401d816e02e400e40a1839202820eacd9116f6153456840a1814207540e480a2851b01249cd41d583920754145c15703c109d63ce8c0c84d71ebc59b425b8f4a328212cc7a5187909463d78e2c848f091c21e843b084e41ca127c7670115091e193843f085a4a0a121c7a5178908f63d28bc6843f096c92f421b86fa3b7a10bc755020e1d6a10ac7b50f5e30e2109c7a91b9d082e3d48c0883bf373c3ce8dd283230f0c1f240f18e2a05cc17d40dd86da077c07885c50e1e064406e407780ee138a104c5730709081e3da87a51c2905ae3d287b51a79007600e8b29039205aa002c2d3000a499a00ecb4b003a1ed45a9401d840e2d545a5816b03ca2d1c3d28b5706122d241a880fd169e4eb413d8b45059205340bd8f710039081e3d78b4a82a712bc0a9420387a2038c17a8e5883fb0e5c05a8bb080a3014432c821682af028c3d2815683ef1b6c283875483eb03dc9b241ef888a01249b341778e8e07ba00bc4c50ae61d942c78371002e0ab42ad8649042a234a013c02702ed07be01387cc83cf009c56c41e3804e2ada0f0c02715d107760138b02838f009c29341bf804e14aa0dbc0270a5906d60138d968367009c61241b1804e375a0cac0271b81064e0138aaa82d7009c5a84169804e2e7a0b3c0271505057e0138b1e82af009c5904147804e384209dc0271c1904de0138af6826b03549574133972a02dc6e8412f9aa61ebc6bf41098f4a36f2052c7af0f6a2f0a045c0a50f52022a074c4171be903962b580b7021101fe2f588a680f31e5c60540258ed21dac01240358c660ff418480e1006a12ec1c980ed00ca15042ae8575070e0df41c483c107c20c2c03f807901ca03a45768a8b09360b2c53e8ae3159e01cc1ad858b00f6055440c8abd061e2a92074c0e500f218cc1c9854100fe12ec0328035061218c4070821f059630443d78adc81cb12ec032803515421ebc54e40798c6612ec032803501c201e203fc0ed070e2fe43a781490d5e08aa03ccabb0f5e2aca01ac3990c660f6c01a863301c201fc5f0807f00f200d431980e107fa0e4c2a0857506162d6c6868d091a2602160b380ca80ff01e403f8035061218c431980e1043e0ff425d82cb1796300410384af23e901fe0748079006a0c24318863301c2087c1fe80e309760e4c2a0830b0596126c2c585a7103a) (q (ReplayFast.packedGroup 6 0x1d6c9578189058d071e00c81af219d06fe0eb90cc834f406c0da901c82b3056488381e7221905660da81d5221105160a290d3036a433a0a2c1d503ce4332082c07501d502a602784812659024e2c8867501524a1a047c1a708e10226099879706fd01ae0da906e80c30cb40514031853a028a013c027006201840eb81b5208e46d480c808f04ba022423f806b07b211940a2905509f612fc1828e21176e02dc053406b83ae06d4823803108fe01ac12e408f80c2075c0da90470bde009c00381d1209e178c31e874d0e9e415482984fb0c1e1a8c45090510c861e1423640618062412400c922f00c211fc12e863d00d74d940fa81e90019018600c922f0bde48f4450868f247d00c6018904b03ae48e2018c1cd03c24122013c185004e4d6430b803103ae1ccc9214031804e4d6430b873320a9009e01385ef0c7600c40eb90530e5a4152018d2410e5a490a013c02700321cec91b40278e76414a003c003205a009c8d940038006001c8d98445236e18140308031235e1d1c0494031855e000c00391b3088a01840358158800f001c8d980310c1e184c8df91a3106a4712018d1b3011e220498091b100c2000c01884d5038d001e03080032366001c049c08f020a2202047c06103e2000a003c08f236605e40498a43000d041698081be81cf06dc96b81fc811f000c2238443236e46cc8d88185235e05dc890808f0006111c8db8185235e1d1c22191b1236618140bb912102ea45740df806b03ed023e27e817522b9000e05191b303aa46dc0da91b10c1206ac0e6800308ee0adc794808f00c203aa047c58f04f10186102821e806305fc890402783ae009c018806109fa039c8ae406180c2023c0ac40e78682468c11682bc811f009c04793612379023e030808f235e1cfc13d408f80c20ab2018c08f006206048d7403181ce46f4047803122ba13f439f81bf112a44dc15840e7847246c4047803122ba028c013807d056e3ca42fc86a501ce139427384410c2e1d248d783e30dd2072400186fd057201941db91a327f62144138810521cd023e0f78031856a05cc03091210062023c3ec930103de0afc8de84d7036e1cfc15e41ef80c24484018808f0fa644dc0f742bf804e01f411c91b1012217bc05182b9057b05ec8d742b98fb24c043a286a50e9206fc0db84f5099e226403286e4856b12ec05142b180c205cc0f7d15d09fa07ba037c1dd00dd0abe0bd915c82b346dc0ac8605037e07de9a981f684f709ec0df42ad855a135c0c09120855b071c13dc895226e07ba11cc239004f009c8df423980fa0fd422682390e521d248de84d30cd24b5c0db423980fa0fd4226861726c218dc8de84d30cd221d498081b7038e1cfc27a84fd235e26a419b915c804f1ccc013421f82f24572049c60b0c2646ec04991a283671e743da8dd282d3373c0ce8d4a829308e427e821e815b02b40e581b2815b300c0568bdb16620e8c548814902a63064476816882932f3c60187a518562a44043827b071a06ca056ca91179e300c0d981cb16621e946158149055a021c1fe8c190cb202b2156cc0307422a440d981cb1662054c14e8c1882d309ec601414983660d5c1b08bf70612309a026c3d7009904e609c851501d504e60108139039629f209cc021053a008415685730b262b8c09c8149055e0df497285f30a0a1a9c1154139804214c456782ad0ae6133c39486a5056205a497286e107762af409c8aa485631a9438c80210eea138c19a8aa500f62aca156c0210ae6164c3bc80330c6a1df455e8a7d06fa0eec3c78aa50a2a03ac298848f159e04e45714293a5de2d8a145c57301150a0e1d1815284f71ebc6144277965602dc60040c980920322131c4ff213d0026024840d0ade0022123d1d9036a4742121c3b30505084684e84fd216d082691981b52475081e0ea922e840b13f48d941c7883e071a0dfc41f037d080e20f83fe83fb107c1fd41b7883e06da0fbc41f083507c620f841483df107c9b94019886e00620f3c4350031021e043801883cb148400c41e3896200620f0c43d0031076e28d801883b3144c00c41d7885a00620eac42b0031073621380188387108c00c41b5884200620d7c43f003106b621d801882270f340894147872e051a09bc13700fd04ce0998aec800b0da400241ab8bde07ba019c2090065067e0ec8032833b07940194197804a06aa04ac095089506262f783248077028c15f838b05c6165c384876704f64c7c0c482ad03b600ec2a0934c832b2af43d78aca807705ec01d4193886200620c4c27b0e120fa20b4d2e5040a1de20b3c4fd09f645f20afc4bb21ba0e4a0abd17709fe490a073c44d012212f40734151835a034a0a3c1fd19b104ee0e681d4826f185423d83bb09c61a9c3be4123817e07ea02ec05d08a20062084cc090f4a30ea06fc4a7003102ee3da824281571e9472040a381460082048c44f048e0062042c6a303e101b603680188067048c010402387ee0062010c00b0121006601181091b8a00646e380211b7e075c15f80de8043008c00c8dc7032a0084184803302121b1a010c137004211840558157004604246e280bb010a2b82010c023004236ea026c1970099042605581570046065400c8dc7021221b46a483a9004236ec57081c9002e08445ff8dbf1016162c40b84c302cd04260118dbd0046065400c8dc70156) (ReplayFast.packedGroup 6 0x4cc304873121161a3c033812501ee07a431e41338c2a095a080c0e90c2a185c00c81d7252e49cc09981d70c2e03a400c92730c2a4a5c398810305be0b8c30b8615128646d486a8fe31fca1714092827301ee07a43be8295017e04042489114826711fc081c68f00cd03a630a80e904ae0a72074c6172512075c0da908124f206ac322830501d601c40f740c9819206d492840c9838607f2037c06f24b1031617380c50a060664143406f83ce493201bc037009205fc064817900de00da064c0c91d2a0a82037c44300dd036e31e80a3808218e201bc037007205e401b84990a820b9c22382d4806f05e42858163006d01a603481ad020501a603481cd032649aa034c13324e900de0bf81ff02f204b406d831b030a002c27a80a308c203a40de81a103aa433c9059251231600dc0e9806902221fec18e822702b6474440182e508f202740ac41bd836a13540f3919324b2434c909831d15aa02dc5bf40a382f212642a082e705aa142c0de803b0e1a0b5c0f882cd0146050e0a182b0837b05e424c854105ce0b540bf831b05ae0abc0de87a503e221fc71741a1a4d649348c39209045e068200dc013003602620ffc1ff036a079c8a941ffa29a07548a441fd83aa49320f1c7451da906f60bf831b03ca1ed46e4415d8f4a38ba0a1c7af0f2e374a099c1b52505040e0ea81e724d103ee07d8103065a396a081c1fd02660d340814133a7a2142c0bc863d05ce1414264931f03fd040e17381dd0a0903ee0b9806e81bf159c0ae84da81030b9c18d82c702e6050c0fc937080bb0b9c19a80df02060cb4040813301f60be431e829d00ba49841128dd881bf040c196808101f606f4010813305f2037c31e926100ba0894587413385ce04cc1878330837b0b9c187808101f6040c196800b066204cc17c81e324c2094402e807d24c206f476480b704d106f63d78bc2826704cc0de43318bd601fc33586491a690c1e3d782708417082c60541bd893205e404841338aa2020407d81031a6a12340bc81bd066200e207dc50f060d020608182e7006203ec187808082070724173830f007601e4005803b05ce0c3c0818133178e37c419b8339006238c219cc2e70a9a036486e82d48267040c19b82e7061e0cb400582d50a860af43d28dd1026612bc1f680d90faa01fc93e41038f2e1ebc173830f05aa0af42a180fb066e00ec328800b172e37741bf8dd304aa12bc6ab83f10206036445387d4866f00ec173830f052d0c6e262831a866b0af416a43318bd612aa196c17b00dd0cae94681d721090c9e0e68193245d01062f680410ea90ace63481d918d5028e15980a286434b9c05140c98192028a037c06f0145002600480a283a30744051431ba2d6028a049c09301450c561cc80a285e30bc4051415f82be028a0eec1dd01450c4e9b780a281e303c40514017802e028a01ac03501450c3e19f80a281c30384051411f823e028a0a7c14f01450c2e19a80a284cb0994051425784ae028a150c2a101450c269ae80a281f703ec05143038606028a182c30501450b1e16380a280cb019405143078c4e028a17dc64101450bde90180a2805700ac05142f5a65e028a176c79101450b9e2c780a285c7164405142df8ade028a16ec593014507260e480a285af12e405142d58b5a028a169c5ab01450b0e2d480a2858315d405142bf8ae6028a15ec57101450abe6e781e51b9100e601c80a280f308e403c429d83c6037c010406d889a01b2144c393014507de14481f7245d093e003824f06410a260fb80192091093e1138233207508d60d7923a811f15ac3f98889011d072e8bc869d22f506f62fa841283630cc414085f5114d05f60de81b1039602b40d88ae5077615cc5c6817d1bba23b419a8dc925ca342c2578651083105f605681b115ca072c5c6858d11da37241518d0b046a202c094817d1a9908d60d883bb066a377440b81b11cfe05342b9879d1bb2047c06e84031b0e05546ea417d833a1e746ec404d8362072c5c6879d0f2e37646ed819d1a9a0a746e4833318d100161d9804d000a1dac0be824e837b07240d8416f8f2e376a096c16f01460abc11a81fd062a04b431e81bd011616ac25c859507020a24159c3bb23da4b9427186a505650a2616481f0837b06f416681fd014612e42d582af05120e04096863d03e106f614480a303fa04b412785ab02de08d42ca804d077606f497285090e2e138a144c16f025a0c54045412d82de08d41b68711025a0a2215bc7a51a7d0ac66e887a51c6108d638f850a8007000c9249143046a48aa0fec0a30b2a07f42d642af82de0702156c1e1039a064c831402195c60ab40108ac1033a0ac2010c0210f6a2b8a010cae3160a0abc5478021056e2c24184803b15a60ae607e80a6856f1e9457142b18f5e2c1a157c1c900410ab63da8b0485172a943da8aac84f71ebc6dc416789c24b420abc16702ad014e23b805309be0e3a13ccdd90f5e38fa13ac27520ca075c934427184e22c8a13ac019036a41c2138c7b515d909660da929684731ebc12c407980f23032116d2ef1a21042608487b504e9087e93781d720d5082610481d5035e41d2104d08303ae4a2a103c20720ea06d483442078032075c93642058f6a09420fec53103fa0a2c05141fd8e2205bc23941f783ae06d482341f18412079c10341ef86aa13fc27d919083a3)))) (q (q (ReplayFast.packedGroup 6 0x3463ce8dce816b19445c58d09197a008411f818d075a097c42092a9016a03420bac07b25de342a0b7c5b31b71054617182b505120c3c0a8867121ad056e97782c90016034c0039019056a05160eb90b6826b12945c28d0317f6106456d40e580324062054c0150eb5009e00a873103f61d6a00ac027002a01260c28090802b06140a282d7004e01b400a815904120dbc00592ef0d1e1a5c092832b059a1a1c08f8367052e021408880870caa054c14183a91aa90056013812505ae12540728027054a13ac166811f05524bbc03691d701b200fc1b6836f0016005405487fd073a0122072c2d7092a4bbc013806d23ae036401f836d06de0414054812505520b3400a87fd073a0eec024c13506ce0444042808701c900562fa825d2692012413980150b9a1dac2e2828e82b30b8c04185f5009209720a2c02702630b2c0924111822209f208dc1a10f4a05ba013c74d043a1d3c018800d06121d340c28027052e0d9c043836d01d6046c2f7840f064a18e40e4817102ea00bc27d815a82371d3c018800d06121d340c28027052e0d9c043808500a603dc011811b030213ba013c2e301e61e2c8f3822b059617c4013411b834219543d28dda82231ebc11e4047808e06f204ec61901b5026615f810280e3038c116406f814a2e4a02ac72902ed011e3da879d18e500fe02381d5007d011e73d81d71fa900fe0d78e74807b01b40c2806f02fe00f40ff81f101d6076401f81b509fa462c0bc806c807f01b4935803f048e0ba4023882725d63cec0db404785d221340f9403fa4d600fc03682eb039e011c909928b059a0b9404c81d30bc209b40ac8071028a027408d846b00a900f603681f103fe079c0ea803d239a073c34b926c807b075407581d900da43fc174803d104e4bac0988111036f05e408d4199842a082a0bbc7a904e1058615d83d702c1050e1658006826b0244161939f052d04be16f813481d30b8c18940e79aaa0b3c162409b889603a2042c09b028601d416e803b062603ac04281d9018f00d497782cb000e113a04dc00b00ea050c04d87af018e03460e48c00818f0ad4010800b00ea050c04d87af007603ac2c584a525de34240d4808718cd026e01d80eb059e37445d78da50746072460f8261102e219c0c88c82810b37243d78e1c80eb08141098dd0809319ac0f4866e80130ad40484007806e03ac0bc800700ea12940e5869d09fa48ea003c18500ea05fc0048177056a001a004c007088605e401b840701d5001e00482d700ea001a004c1850005001e92281d52471000e04d808502fe0124004840d098e137420791d7068600dc0bc817f062216f42dd800701d601d4204834501a21c9418b8003018e0bbc097409b806e07f2042c1f100eb07bc03a809b010a0c9a04dc17902ae08c42034075888e01d40bc840680eb11140bc8207088a078426a803f088e025c03a8185013617541018875260206dc3a2873b0331026e103803f09aa101c0ab86170c6e1ca404d80e70126119c108409b89aa118415e82fb05e2152c245809b000e00f40734207a45e13f48ba4085888a021431e41fd81d605e40ab41ef806e03aa0f0c17f006e03ac0bc840882ef48c4922922302ee44f20e6cacf02aa2a2a0e1c2bf070106f612d8c6e835b0b3400e82108357424c0ea90908343390c3d78ddc833317b42f5869b24c9058e171855a8187185414081630536030c34541938a7a29f20c7c18f09f6098a0c7d0a109fa43520bac1870e9a055a0b1c2811e621aa20adc4ff2051046e8c981e7230d030e126824281274cb404940bf863607040ba806c810b00c4024820d1462103c36c80c2801b17ac0fa863905ee0032033c067035e00647de40679cf6079c7384045898a0b7c173804508a60262031c2cd04920b2a02ac0630222127c200405380a6075c02a405380aa014c0f0928480ab014c83a81cd20fd014e1048207001f18f40838085001e46e48ad8754801f014c0eb808500aa019c0ad830501d613fc8ca800f023648548eb847702f645547ed800f24b61cbc05f9290810b014c0eb806702b60b7c18280eb09fe46542f791db11424a3c4a1816322aa063c042855108fa13dc3a7925b05d21e1462c418f845208cc90a87df24b5058e0eb8fdb001e058a042c4cf0e5245540c780852521063e7ed800f017f0b0c05f415b8bde0b5c205405385ae014c104820720ea1cc40ad874d0c79056e033830509f603aa029c209040e46d48108e81001e417c0c782d30586014c3a2902700160b5c8eb87312072133c17481990436160c0c98da102b62b220ccc485082204ea0c9c21b0b0636840c980b7028603bc6b3419396ee1e945b3418f8412208410341638586014e029818882b7056c077829682b72b943d287af16262c4417692e48267185423d807f023e18f424a815e824b04940eb8234824b41240ea904c822f19546e9406b80d606d410f410385c60b52064c66f0cd6099c0c7406f819201ba080c10109f613f48c74101822e461a07bd06309f641ba074c2ad04e9027e1ae83571a8501ae10f801920ed00be07b802f0202186430a8617024a01ac0c2803702f203ac0a480e9044e027c0e7810281d345c427e921a805f040407486150c2e03dc035802f128600dc166836701d607a40ec817d0f4a323a035c06b20f5049612c928081ef040430a86170b8a) (ReplayFast.packedGroup 6 0x7a400f802f01d609840bb805700c605fc04e84ef11320d22031c303002a07a40178057008200c40c38141042e03ac00a82df1132036c1a4861902ca00940c7845d2656058a02bc303007900be1818015006200dc0a7808100ce035200fc14d02e620b418d80ea800b00c405a8027000a033404c82f7023e049c08e80c901d6018c30b813301ae02b41e3809f029a05e40b9882d00d607dc40b82cb114a09bc017886701ea015c3c2801f1ae204f46d5409f823e185c00a80dd0292055c04f802f191e1bd410740d7819a047c05a8031004e001417b8127023a03240ec80ea80c70054031875881931714018810d006e100c3868119068e01b42aa813701ae07dc16582a90191033605a8031010a044408d80e107461fcc43481d901d6043406f4005853a00540ce8239010a044408d83c70ad6023c0708023101620443f988170fe2222c434847108de14d429c80e3037605341d180cd000a037e0bb819106cd033603d807d030e048406f876f056d02d601882b5013208e4042811101c2202c40b80b501ce03341e3888501b2057a068c367059608840a180d081cf0a242a38545056a077404c887100ba05dc13080ea816b00c415a8099010a038440588170472046c0ee80b500ba03ac130817706ce0b643d780e680bb0ad401b805d269a002418c8633077d02d601882b5013208e405a80cd81d600dc06682fd043102d615a809900620214070880b102e0f1c08d80a7016a04fc1b341778f4a09ea091c2bf00ca0a240bb404982060af40748049051a14643ad407185c6048a006c071001905a60d6800c82cf0a0c006416184ee00320a9c5290019021e043800c803b0074006413982a60032094cb61001902c6058800c824b0bcc0064117874a0032000c0010019016602c800c822706a4006410f87da0032085c2a30019020e1718082820b04a400640e389860032070cec90019032e17181968183101400640b781960032053ce590019024e071800c811f02dc006408d895e003203dc10f001901ce085800c80bf0b8c25140558cb2117a021c1171be100a60068d110052038c1e885c2805300341f58d10804308ec0064007800e049200bc04301250036046800d03922a2a006c00b011a00343c18295052e067455e8031004229f400b80a700520154552833315390156046800d0f060a5414b81e903b22b92014c00d0f060c5414b4017811a29f40068783052a0a5c0ce8abd057e03c457283291016204440b888b1cfe053414482e3011a00343c18295052e03c4572830f094a00c401080230806047c5528077054d0036006808d15de02345758031004200a409c92ef15ca2acc4368abd0016072400b8a7d1516029c03d8183154a00ac5674029811a0154575400d811a2bbc01d8029020a0032014c31f011d00360468a7d00620084576865500522b940068255157900360468a7d15da0ec404781c915160dbc03983871d2e00342998942801b0dbc0478073070e3a5c01d80a7011a0b3c56780310042017c43981c511b615a4358875b006a0032039c37321d900a604692ef15662bb453e803b014e0b3c0148abd00620c0c2084029811a2b3c1e583b10eba00c401081c915160734039858b0226189440c881b048a237442980290ad1023e0468aa5011e29f40468031004201ec9778ab2811f00ec082408d818203840ce8161039202340568ac30f4a2c4c167803b05722b52046c7a501c2030436a846901de002c0188303011a02bc0548a89026e0bb2046c2e301c20304077803103d203c40538469073a0df432886d50016072418784a500420c0c00a80af0152010409b80ed011a051c54c808f1032124c12040c1852a002c3da81c9152a03840b08b0f10da2b240188021150a03e49778651157210a414580c10056029c07e8ada82c3038415f82890f6a058407087a5164a01940bb816682c3038415f828902c2059e0ec80a682c30b8c070800b03920afc144819d061e1e94018802102ee04340468acd15122b7c24483510d620de417b8ab081c30724005816101c21ebc54b40e1806200842b583010f5e0a5c18382cf00762b7405382611032205c3f98867034619ec0908aaf01fa06541ca80e11542172c55d41618f5e2a1a05fc0bf007900a60c58028829f0b7c0e840cd856a033206ec2bf01b904de2a0813681ab0b7c06a4095856a0252034c44900d104ae1ea81b8824f0afc4f9411d857e080206dc6a702cd02e616080b8819317cc0644029824e00a2068c253049d02be15f80ae816b33dc3cd8cf4811b02341ea83c715dd023654583c9153101de0c681930041018e386803c80971e943da859e8067021404c80771b0a00cc07581c91802012c6e983d50b16008463384a5010a0afc15a8087035212d468480d907ae023400a80b5064603cc06d861502c2186403140b5802a00f41708026811b012c0ef40778096374c01980eb0392300463380850dea04740d98168809700cc07581c91802162c63384a50042012c1ef8d09056a021c0d4404b810a008463382bf0016053c0cf8cbd01a6063416681eb011a352a019c00b010a2e2c0688dd3002e00ec2988dc91b9e36140258d4b076e00cc19086d1061601dc05a40d1856a319c0058085171604b46c280d1033a03c400a8d4b006e372410b82d106a604aa0bbc017007618f401b826500d9)) (q (ReplayFast.packedGroup 6 0x22a006c315000e00cc0478009800600043b281db03ca03ac0be863d002a07040bd81e2800f1ed40014005800200dc07d80088007000c0758005056a0004008808718de00340028007056a07240ec80ac801b001416b8007056a000400681d91c3500360098005056a03844058817014e07640038001001a4bbc6964013800a002c00382b5000207645da4011801600040e4801300222cd42c580168027001c00282b50002004a008c00503920ad400c858b00224bbc0ec800c8033001416b800102ce307200bc005001612940008b930176044c149401383b23762008c00505ae129400081131a22059c693400581320012006c007000202aa002c0030002126c005806f011600c4977808503920664006880b102e029c002400d811e001c0008279049602dc6f640038006000415a828904fe00dc2464003800218f401880070006024410680688007002c0508031053a001c000803700da070c08a840d011602140cc806f00260044977808f01fe06ac001800c800f001c01883030002131431e8305093202fc0228131068205ec8eb92ef046e011a00ac4c505be0c1424c80bf009e0312003c031000d003e1d68138800f000400392ef011621b41818015001e002c05d400f8002001c18192ef011621b400a804b053a003c04780e1254601ea00acd531b9e002c5c983a90272003e0438046800f03ac181829d0002002c0e4800700ea01bc0cc808f000637b432a80288007054c0498002800f0004181829d0392001c00582df020621b407c8651001e00545f38c1d17e22cd421480e117be1fcc0158869027a04d200ac001001e157c003800b0b1600546938d67012603f402c8da30056121200ac001001e001c0058015090a023c0158b7301fa2e1200ac58b0002003c2af80070016056c02c802b012604d407e8cf2801f002c6048033022e00a2003c00b0212162c0038b931a22042c0194007817605ac049815302b9001668880038f5e34ea000c0050036000c18180150062005c078814f06d60004338816506320b22001c003006203a4005807702b603ac0e48303001e0b34003400f853a002c019801d01b201dc069800f00f61fb43f980bd065e0f54011400f80fa00640ac80ef00aa003a011c00b0066034c3f58817105a05340b4401d80ee01cc3f687f3065e043c05e400381d60724005803106060a7400a82df00060214170846911aa02bc07787a50082185c1be83830aa2032c07681470b4a30842c5808301b20162001c0310016034c1818015003a0b3400181452031006e00280310016006c15a8099010a0b3400e80990ce2034c142401b800a00c4005801b003a009c06980150046001416640238006039485a401fa5de056c16490b8803700c4005801b010a07240ce80990f4a007c01d82cf02b603ac058812501fa04ea00fc00b1842387c6b58bb105b2321200dc031003e0a241608077056a026404286710aba006c07581c90046044403c83b51016205c47380a7004a0c640168e7f0f6e053401c80d906da0f5c24e82db0cee10bc71c812a805b00c414482c100ee0ad404c8051011a0542012c0251a29008e02b801f803603ac018800b0066076465f8b8d02ea007a00dc0a1003600c4013800b01a601dc01b802c803f32fc0268ddc803700c415a815f03ba05b49a680cf00ba0bf200bc015006203540a7400583920014018801b056a0c0c04c81dd010a007c04a8023006a18c403c811b005e4d3400b8099030205ec1b6874f007202348c4911d09b2467201cc0eb02aa0c343cb8d8e805f0ad404c8303006a046c31880950e9a005e068809b05120b0415a8031012e057c00b827f055601fc06140238072007e15a83030062007c024817b0295007e15a8099051218cc17a815f0026004402780ff06060a2415a803102be09fc15581b0803700140188015003e1d643aa80410d62006c01382ff031228c40f486dd017202140178079022202240c38023029a39fc40c87f3020a02dc6aa401b800a006a012c7971a25008e6f880430165006e00d8015003e1d6402080310c721854035802303ea1a3c0294023806200cc00a8759008218e40798755033a07a408e817d0192008c07580f7010e0aca00dc01f0062006c0f4817d006605e401b8023020203aa00dc01f004a00c4005801b0112153c0bc8037031e03aa012c0150eb201044508942803f007c018803f006e00940f6803c807f00c40128015008200dc01e4025802a009c1a282fe803f0054018805f004e07a41a28325003e0a440c38025029e04bc0fc803e804b00c400a8027068a103c0b8870f00b6009422e8063113200fc0384063802a085a02fc10700d900b60d38019803206fa002c1c90016001402b8005063e00b41c8803b0062005401380a30079015e15a80c6805b00ec0188303003e00f40188303003e104414e8015010a0104076802f0eaa1c6c3c4802d00c6036402f402d860600c42088085007603ac167878300ae20643f980e10f5e00b407e8b8680c7054c1354057814e09843d7816e805f1b2c0fc822b1285007e00a82cf0076007c0c486090b1228c200fc015059e00ec3ac80a9068a139c17f8589081d0016018800503d20c0c11c80850222005414e83c70ad6023c070880b1022205c445801f07ea11bc29a81bb029a0a342078a310445007e1e38303002a) (q (ReplayFast.packedGroup 3 0xc0058005001a0afc14487b50f3a2e5c09181db01d500360018001014a0a7a002c005001a00c40078007053a066c0698077003d003e00380030f3a00040cd8077053a034c6e98cc9017a1964007881100fa222c029847107b20fd40e3400d800a0c540cd800d0062034a006c2b5002201840428003011e004c00687b5198d00460188670801b023432d4005802a00c400680070022021415a80131a26024c085858b0252126c0028d54802300c40068010802b000c018800d000e076c24d812d002200cc047856b0026363468983cd0126008406087eb0fda1a3c42187f305320dd40d240138f52000a008c00125de) (ReplayFast.packedGroup 1 0x72400080030332000c003800b0062058400282bf00ca0a24004815a800b000c00081088007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33707 : (runProg 6 (evenMask 217) (s33707,get4 s33707 0) p33707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h72 h76 h80 h84 h96 h99 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,Z6674,(R u1 Z3 1)⟩,⟨(R Z933 u84 84),(R Z4515 u96 96),Z7578,(R Z933 u84 84)⟩,⟨Z1737,(R Z5259 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z5771,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z148,Z3647,Z6861,Z148⟩,⟨Z1144,(R Z4762 u72 72),Z7764,Z1144⟩,⟨Z1963,(R Z5385 u84 84),Z1963,Z1963⟩,⟨(R u103 Z2829 103),Z6012,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z354,(R Z4002 u72 72),(R Z7110 u24 24),Z354⟩,⟨Z1347,(R Z4870 u72 72),Z1347,Z1347⟩,⟨Z2209,Z5527,Z2209,Z2209⟩,⟨Z3026,Z6242,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4266 u84 84),(R Z7344 u99 99),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1486 93),Z5132,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z5652,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3209,(R Z6464 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3467,Z6726,(R u65 Z27 65)⟩,⟨(R Z985 u84 84),(R Z4544 u96 96),(R (R Z7634 u24 24) u99 99),(R Z985 u84 84)⟩,⟨(R u44 Z1820 44),Z5284,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2626 u99 99),Z5804,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u1 Z207 1),Z3738,Z6930,(R u1 Z207 1)⟩,⟨Z1178,(R (R Z4797 u72 72) u84 84),Z7846,Z1178⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z5416 u84 84),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2893,(R Z6068 u99 99),Z2893,Z2893⟩⟩,⟨⟨Z459,(R Z4042 u72 72),(R Z7203 u24 24),Z459⟩,⟨Z1370,(R Z4897 u72 72),Z1370,Z1370⟩,⟨(R u44 Z2256 44),Z5550,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3046,Z6286,Z3046,Z3046⟩⟩,⟨⟨(R Z693 u16 16),Z4318,Z7390,(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),Z5154,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z5675,Z2435,Z2435⟩,⟨(R u64 Z3271 64),Z6502,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,(R Z6809 u99 99),(R u1 Z45 1)⟩,⟨(R u29 Z1050 29),Z4599,(R (R Z7657 u24 24) u99 99),(R u29 Z1050 29)⟩,⟨Z1856,(R Z5318 u84 84),Z1856,Z1856⟩,⟨Z2681,Z5851,Z2681,Z2681⟩⟩,⟨⟨Z281,Z3829,(R Z6980 u24 24),Z281⟩,⟨Z1200,(R Z4829 u72 72),Z1200,Z1200⟩,⟨Z2083,(R Z5458 u96 96),Z2083,Z2083⟩,⟨Z2968,(R Z6134 u99 99),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z500 76),(R Z4148 u96 96),(R Z7234 u24 24),(R u76 Z500 76)⟩,⟨Z1406,(R Z5083 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z5588,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6386,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4394,Z7512,(R u80 Z758 80)⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R Z5712 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,Z6550,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,Z6836,(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),Z4687,Z7706,(R Z1121 u24 24)⟩,⟨Z1924,(R Z5360 u84 84),Z1924,Z1924⟩,⟨Z2770,Z5968,Z2770,Z2770⟩⟩,⟨⟨Z306,Z3877,(R Z7059 u99 99),Z306⟩,⟨Z1309,(R (R Z4849 u72 72) u96 96),Z1309,Z1309⟩,⟨Z2172,Z5500,Z2172,Z2172⟩,⟨Z2990,Z6192,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z541 76),(R Z4210 u96 96),(R Z7311 u99 99),(R u76 Z541 76)⟩,⟨Z1431,Z5110,Z1431,Z1431⟩,⟨(R u45 Z2333 45),Z5616,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6432,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z883,Z4466,(R Z7537 u99 99),Z883⟩,⟨(R u93 Z1595 93),(R Z5224 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),(R Z5740 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3373,(R Z6592 u99 99),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3430,Z6681,(R u1 Z9 1)⟩,⟨Z953,(R Z4526 u96 96),(R Z7588 u99 99),Z953⟩,⟨Z1756,(R Z5265 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2586 49),Z5777,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3672,Z6876,(R Z162 u12 12)⟩,⟨Z1148,(R Z4767 u72 72),(R Z7774 u99 99),Z1148⟩,⟨Z1971,(R Z5398 u84 84),Z1971,Z1971⟩,⟨(R u103 Z2833 103),Z6020,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4010 u72 72),Z7131,(R (R Z374 u16 16) u24 24)⟩,⟨Z1353,(R Z4875 u72 72),Z1353,Z1353⟩,⟨(R Z2238 u108 108),(R Z5533 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3031,Z6250,Z3031,Z3031⟩⟩,⟨⟨Z618,(R Z4278 u84 84),Z7354,Z618⟩,⟨(R u93 Z1490 93),(R Z5138 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),(R Z5658 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3255,(R Z6474 u24 24),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z6770 u99 99),(R u65 Z31 65)⟩,⟨Z992,(R Z4550 u96 96),(R Z7639 u24 24),Z992⟩,⟨Z1825,Z5296,Z1825,Z1825⟩,⟨(R u56 Z2645 56),Z5809,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R Z6950 u99 99),(R u65 Z227 65)⟩,⟨Z1182,(R Z4807 u72 72),Z1182,Z1182⟩,⟨Z2043,Z5425,Z2043,Z2043⟩,⟨(R u113 Z2928 113),Z6084,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z4122,Z7207,Z478⟩,⟨Z1382,Z5058,Z1382,Z1382⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5557,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3052,(R Z6354 u24 24),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z708 80),Z4330,(R Z7492 u99 99),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),Z5159,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2470 80),Z5691,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R u56 Z3275 56) 64),Z6514,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,(R (R Z6820 u24 24) u99 99),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4614,(R Z7675 u24 24),(R u93 Z1070 93)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5335 u84 84),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u113 Z2713 113),Z5861,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3848,Z6987,Z292⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z4835 u72 72),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u109 Z2121 109),(R Z5463 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2973,Z6154,Z2973,Z2973⟩⟩,⟨⟨Z505,Z4155,(R Z7248 u99 99),Z505⟩,⟨Z1410,Z5090,Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R Z5598 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3080,(R Z6404 u24 24),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4415,Z7517,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5196 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R Z5718 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,Z6558,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z6843,(R u1 Z102 1)⟩,⟨Z1131,Z4704,(R Z7733 u99 99),Z1131⟩,⟨Z1940,(R (R Z5366 u84 84) u96 96),Z1940,Z1940⟩,⟨Z2780,(R Z5982 u24 24),Z2780,Z2780⟩⟩,⟨⟨(R Z323 u39 39),Z3881,Z7084,(R Z323 u39 39)⟩,⟨Z1321,(R (R Z4854 u72 72) u96 96),Z1321,Z1321⟩,⟨(R Z2183 u108 108),Z5509,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2996,(R Z6200 u99 99),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z545 76),Z4216,Z7317,(R u76 Z545 76)⟩,⟨(R u76 Z1442 76),Z5117,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2337 45),Z5623,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6442,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z901,Z4474,Z7543,Z901⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5236 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5745 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3385,Z6608,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3455,Z6690,(R u65 Z19 65)⟩,⟨Z960,(R Z4531 u96 96),(R Z7597 u99 99),Z960⟩,⟨Z1762,Z5271,Z1762,Z1762⟩,⟨(R u49 Z2590 49),Z5782,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3691,(R Z6892 u99 99),(R Z166 u12 12)⟩,⟨Z1167,(R Z4777 u72 72),(R Z7788 u99 99),Z1167⟩,⟨(R u103 Z2007 103),(R Z5403 u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u56 Z2843 56),Z6034,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4022 u72 72),(R Z7141 u99 99),(R u1 Z408 1)⟩,⟨Z1357,(R Z4887 u72 72),Z1357,Z1357⟩,⟨(R u44 Z2243 44),(R Z5539 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3035,(R Z6260 u99 99),Z3035,Z3035⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4288 u84 84),(R Z7362 u99 99),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1494 93),(R Z5143 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5663,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3261 u128 128),(R Z6482 u24 24),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z6796,(R u1 Z37 1)⟩,⟨Z999,Z4565,(R Z7644 u24 24),Z999⟩,⟨(R u44 Z1829 44),Z5302,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2662,Z5816,Z2662,Z2662⟩⟩,⟨⟨Z249,Z3794,(R Z6959 u24 24),Z249⟩,⟨Z1190,(R Z4812 u72 72),Z1190,Z1190⟩,⟨(R u56 Z2049 56),Z5437,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2946,Z6102,Z2946,Z2946⟩⟩,⟨⟨(R Z483 u12 12),Z4131,Z7213,(R Z483 u12 12)⟩,⟨Z1391,Z5066,Z1391,Z1391⟩,⟨(R u45 Z2299 45),Z5575,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3057 64),(R Z6365 u99 99),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z714,Z4345,(R Z7502 u24 24),Z714⟩,⟨(R u29 Z1510 29),Z5164,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2492 49),Z5697,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 Z3280 64),Z6524,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R Z6825 u24 24),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z4620,Z7691,(R u93 Z1083 93)⟩,⟨(R Z1870 u108 108),(R Z5345 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,Z5868,Z2734,Z2734⟩⟩,⟨⟨(R Z296 u72 72),Z3856,(R Z7001 u99 99),(R Z296 u72 72)⟩,⟨(R u29 Z1255 29),(R Z4839 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2140 44),Z5474,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2979,Z6172,Z2979,Z2979⟩⟩,⟨⟨Z525,Z4179,(R Z7257 u99 99),Z525⟩,⟨Z1414,Z5097,Z1414,Z1414⟩,⟨(R u109 Z2322 109),(R Z5603 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6412,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4434,Z7525,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5203 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),(R Z5723 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,(R Z6570 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R Z6848 u99 99),(R u65 Z116 65)⟩,⟨Z1135,Z4726,(R Z7738 u99 99),Z1135⟩,⟨Z1947,(R (R Z5371 u84 84) u96 96),Z1947,Z1947⟩,⟨(R Z2784 u120 120),Z5990,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z340,(R Z3979 u72 72),Z7089,Z340⟩,⟨Z1328,(R Z4859 u72 72),Z1328,Z1328⟩,⟨Z2187,Z5516,Z2187,Z2187⟩,⟨Z3009,Z6216,Z3009,Z3009⟩⟩,⟨⟨Z564,Z4229,Z7330,Z564⟩,⟨(R (R Z1461 u84 84) u96 96),Z5122,(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 Z2357 109),Z5637,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3183,(R Z6451 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z907,Z4490,(R Z7568 u24 24),Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5244,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),(R Z5752 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3395,Z6624,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z6719 u24 24),(R u65 Z23 65)⟩,⟨Z981,(R Z4535 u96 96),(R Z7602 u99 99),Z981⟩,⟨(R Z1788 u39 39),Z5278,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),Z5797,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3729,Z6912,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1172 u24 24),(R Z4783 u72 72),Z7805,(R Z1172 u24 24)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z5409 u84 84),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u56 Z2852 56),(R Z6055 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4031 u72 72),Z7174,(R u65 Z446 65)⟩,⟨Z1362,(R Z4892 u72 72),Z1362,Z1362⟩,⟨(R u44 Z2248 44),Z5545,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3042,Z6276,Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4302 u84 84),(R Z7367 u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5148,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),Z5669,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3267 64),Z6494,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,Z6801,(R u1 Z41 1)⟩,⟨Z1009,Z4587,(R (R Z7652 u24 24) u99 99),Z1009⟩,⟨Z1834,Z5310,Z1834,Z1834⟩,⟨(R (R Z2677 u84 84) u120 120),Z5844,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z263,Z3818,(R Z6974 u24 24),Z263⟩,⟨Z1196,(R Z4823 u72 72),Z1196,Z1196⟩,⟨(R u103 Z2058 103),Z5452,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2962,Z6115,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z496 76),Z4142,(R Z7227 u24 24),(R u76 Z496 76)⟩,⟨Z1400,(R Z5073 u84 84),Z1400,Z1400⟩,⟨(R u45 Z2306 45),Z5580,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u44 Z3062 44),Z6370,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R Z745 u16 16),Z4370,(R Z7507 u24 24),(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),Z5181,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),Z5707,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R Z6536 u99 99),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R Z6830 u99 99),Z88⟩,⟨(R Z1116 u24 24),Z4668,(R Z7699 u99 99),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5351 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2750 56),Z5958,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z300,Z3868,Z7029,Z300⟩,⟨(R u93 Z1292 93),(R Z4844 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z5480,Z2156,Z2156⟩,⟨Z2986,(R Z6186 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R Z534 u12 12),Z4187,Z7285,(R Z534 u12 12)⟩,⟨Z1420,Z5103,Z1420,Z1420⟩,⟨(R u109 Z2326 109),Z5608,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6420,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4446,(R Z7533 u99 99),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5213,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z5735 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3355,(R Z6582 u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z6853 u99 99),(R u65 Z128 65)⟩,⟨Z1140,(R Z4755 u72 72),Z7746,Z1140⟩,⟨Z1953,(R Z5377 u84 84),Z1953,Z1953⟩,⟨(R u56 Z2796 56),Z6000,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u103 Z344 103),(R Z3990 u72 72),(R Z7095 u24 24),(R u103 Z344 103)⟩,⟨Z1337,(R Z4865 u72 72),Z1337,Z1337⟩,⟨(R u44 Z2196 44),(R Z5521 u96 96),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3022,Z6224,Z3022,Z3022⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4247,(R Z7335 u24 24),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1477 29),(R Z5127 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z5644,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3205 u128 128),(R (R Z6458 u24 24) u99 99),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z928,Z4506,(R Z7573 u24 24),Z928⟩,⟨Z1733,Z5252,Z1733,Z1733⟩,⟨(R u113 Z2556 113),Z5759,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,Z6662,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,Z6676,(R u1 Z4 1)⟩,⟨Z934,(R Z4516 u96 96),(R Z7579 u99 99),Z934⟩,⟨Z1749,(R Z5261 u96 96),Z1749,Z1749⟩,⟨(R u49 Z2577 49),Z5772,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z153,Z3649,Z6869,Z153⟩,⟨Z1145,(R Z4763 u72 72),(R Z7770 u99 99),Z1145⟩,⟨Z1966,(R Z5388 u84 84),Z1966,Z1966⟩,⟨(R u103 Z2830 103),Z6014,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z357,(R (R Z4006 u72 72) u96 96),(R Z7112 u24 24),Z357⟩,⟨Z1348,(R Z4871 u72 72),Z1348,Z1348⟩,⟨Z2231,Z5529,Z2231,Z2231⟩,⟨Z3028,Z6244,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4270 u84 84) u96 96),Z7350,(R u76 Z605 76)⟩,⟨(R u93 Z1487 93),Z5133,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R Z5653 u96 96),Z2382,Z2382⟩,⟨Z3211,(R Z6470 u24 24),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R Z6736 u24 24),(R u65 Z28 65)⟩,⟨(R Z986 u84 84),(R Z4546 u96 96),(R Z7635 u24 24),(R Z986 u84 84)⟩,⟨Z1821,Z5292,Z1821,Z1821⟩,⟨Z2628,Z5805,Z2628,Z2628⟩⟩,⟨⟨Z218,Z3741,Z6946,Z218⟩,⟨Z1179,(R Z4800 u72 72),Z1179,Z1179⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5417 u84 84),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u49 Z2895 49),Z6078,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z465,(R Z4043 u72 72),Z7204,Z465⟩,⟨Z1374,(R Z4901 u72 72),Z1374,Z1374⟩,⟨(R u44 Z2259 44),Z5553,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3047,Z6288,Z3047,Z3047⟩⟩,⟨⟨(R Z694 u16 16),Z4322,(R Z7489 u24 24),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),Z5155,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u44 Z2440 44),Z5677,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6504,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,Z6812,(R u65 Z62 65)⟩,⟨(R u29 Z1051 29),Z4604,(R (R Z7658 u24 24) u99 99),(R u29 Z1051 29)⟩,⟨Z1857,(R Z5322 u84 84),Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z5852,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z282,Z3830,Z6982,Z282⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z4831 u72 72),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u45 Z2084 45),(R Z5459 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2969,(R Z6136 u99 99),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z501 76),Z4150,(R Z7235 u24 24),(R u76 Z501 76)⟩,⟨Z1407,(R Z5086 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z5591,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3070 64),Z6390,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u80 Z760 80),Z4402,(R Z7513 u99 99),(R u80 Z760 80)⟩,⟨(R u29 Z1554 29),Z5190,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R Z5714 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3323,Z6552,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3595,(R Z6839 u99 99),(R u1 Z99 1)⟩,⟨Z1122,Z4689,Z7709,Z1122⟩,⟨Z1925,(R Z5362 u84 84),Z1925,Z1925⟩,⟨Z2777,Z5974,Z2777,Z2777⟩⟩,⟨⟨Z308,Z3878,Z7066,Z308⟩,⟨Z1310,(R (R Z4850 u72 72) u96 96),Z1310,Z1310⟩,⟨Z2179,Z5501,Z2179,Z2179⟩,⟨Z2991,Z6194,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z542 76),(R Z4211 u96 96),Z7312,(R u76 Z542 76)⟩,⟨(R Z1436 u12 12),Z5112,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2334 45),Z5619,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6434,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z894,(R Z4470 u96 96),Z7540,Z894⟩,⟨(R u64 Z1619 64),Z5225,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u49 Z2529 49),(R Z5741 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3375,(R Z6594 u99 99),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3451,Z6682,(R u1 Z10 1)⟩,⟨Z954,(R Z4527 u96 96),Z7591,Z954⟩,⟨Z1759,(R Z5266 u96 96),Z1759,Z1759⟩,⟨(R u49 Z2587 49),Z5778,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3675,Z6879,(R Z163 u12 12)⟩,⟨Z1160,(R (R Z4773 u72 72) u96 96),(R Z7782 u99 99),Z1160⟩,⟨Z1972,(R Z5400 u84 84),Z1972,Z1972⟩,⟨(R Z2835 u120 120),Z6022,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4012 u72 72),(R Z7137 u99 99),(R (R Z377 u16 16) u24 24)⟩,⟨Z1354,(R Z4883 u72 72),Z1354,Z1354⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5535 u96 96),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3032,Z6252,Z3032,Z3032⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4280 u84 84),Z7356,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5139 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R Z5660 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3258 u128 128),(R Z6476 u24 24),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z6793,(R u65 Z34 65)⟩,⟨Z993,(R Z4551 u96 96),(R Z7640 u24 24),Z993⟩,⟨(R u44 Z1826 44),Z5297,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2646 56),Z5810,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,Z6951,(R u65 Z232 65)⟩,⟨Z1184,(R Z4808 u72 72),Z1184,Z1184⟩,⟨(R u56 Z2044 56),Z5426,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2933 113),Z6086,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z479,Z4123,Z7209,Z479⟩,⟨Z1383,(R Z5062 u96 96),Z1383,Z1383⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5567,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u64 Z3053 64),(R Z6356 u24 24),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4334,Z7493,(R u80 Z711 80)⟩,⟨(R u29 Z1507 29),Z5160,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2476 80),Z5692,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3277 64),Z6516,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R Z6821 u24 24),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4615,(R Z7680 u24 24),(R u93 Z1076 93)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5338 u84 84),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u113 Z2719 113),Z5862,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z293,Z3852,Z6989,Z293⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R Z4836 u72 72),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u109 Z2122 109),Z5464,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2975,Z6156,Z2975,Z2975⟩⟩,⟨⟨Z510,Z4165,Z7249,Z510⟩,⟨Z1411,(R Z5091 u96 96),Z1411,Z1411⟩,⟨(R u109 Z2319 109),(R Z5599 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3082,Z6406,Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4422,Z7519,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z5197 u84 84) u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R Z5719 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3327,Z6560,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,Z6844,(R u1 Z103 1)⟩,⟨Z1132,Z4706,(R Z7735 u99 99),Z1132⟩,⟨Z1943,(R (R Z5367 u84 84) u96 96),Z1943,Z1943⟩,⟨(R Z2781 u120 120),(R Z5984 u24 24),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z324 u39 39),Z3882,Z7085,(R Z324 u39 39)⟩,⟨Z1322,(R (R Z4856 u72 72) u96 96),Z1322,Z1322⟩,⟨(R Z2184 u108 108),(R Z5510 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2997,Z6210,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z546 76),Z4218,Z7318,(R u76 Z546 76)⟩,⟨Z1443,Z5118,Z1443,Z1443⟩,⟨(R u45 Z2338 45),Z5624,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6444,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z904,Z4478,Z7544,Z904⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5237,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z5746 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3392,Z6610,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3456,Z6692,(R u65 Z20 65)⟩,⟨Z962,(R Z4532 u96 96),(R Z7599 u99 99),Z962⟩,⟨Z1763,Z5274,Z1763,Z1763⟩,⟨(R u49 Z2591 49),Z5786,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3715,Z6895,(R Z167 u12 12)⟩,⟨(R Z1169 u24 24),(R Z4779 u72 72),(R Z7789 u99 99),(R Z1169 u24 24)⟩,⟨(R u103 Z2012 103),(R Z5405 u84 84),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6046,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z429,(R Z4026 u72 72),(R Z7142 u99 99),Z429⟩,⟨Z1358,(R Z4888 u72 72),Z1358,Z1358⟩,⟨(R u44 Z2244 44),(R Z5540 u96 96),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3037,Z6270,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4292 u84 84),(R Z7364 u99 99),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5145 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),Z5665,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3263,(R Z6484 u24 24),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z6797 u99 99),(R u1 Z38 1)⟩,⟨Z1003,Z4568,(R Z7646 u24 24),Z1003⟩,⟨Z1830,Z5304,Z1830,Z1830⟩,⟨Z2668,Z5840,Z2668,Z2668⟩⟩,⟨⟨Z255,Z3797,(R Z6971 u24 24),Z255⟩,⟨Z1191,(R (R Z4815 u72 72) u96 96),Z1191,Z1191⟩,⟨(R u56 Z2050 56),Z5438,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2953,Z6108,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z486 76),Z4135,(R Z7215 u24 24),(R u76 Z486 76)⟩,⟨Z1394,Z5067,Z1394,Z1394⟩,⟨(R u45 Z2300 45),Z5576,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),(R Z6366 u99 99),(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨Z722,Z4350,(R (R Z7503 u24 24) u99 99),Z722⟩,⟨(R u93 Z1531 93),Z5173,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),Z5699,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6526,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R Z6826 u24 24),(R u65 Z70 65)⟩,⟨Z1091,Z4649,Z7692,Z1091⟩,⟨Z1871,(R Z5346 u84 84),Z1871,Z1871⟩,⟨Z2742,Z5872,Z2742,Z2742⟩⟩,⟨⟨(R Z297 u72 72),Z3857,(R Z7003 u99 99),(R Z297 u72 72)⟩,⟨(R u93 Z1281 93),(R Z4840 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2150 44),Z5475,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2983,Z6178,Z2983,Z2983⟩⟩,⟨⟨Z529,Z4182,(R Z7259 u99 99),Z529⟩,⟨Z1415,Z5099,Z1415,Z1415⟩,⟨(R u109 Z2323 109),(R Z5605 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3100 u128 128),(R Z6414 u99 99),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4435,Z7526,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5206 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),(R Z5724 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,(R Z6572 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R Z6850 u99 99),(R u65 Z117 65)⟩,⟨Z1136,Z4730,(R Z7739 u99 99),Z1136⟩,⟨Z1948,(R (R Z5372 u84 84) u96 96),Z1948,Z1948⟩,⟨Z2785,Z5992,Z2785,Z2785⟩⟩,⟨⟨(R u103 Z341 103),(R Z3982 u72 72),Z7091,(R u103 Z341 103)⟩,⟨Z1329,(R Z4861 u72 72),Z1329,Z1329⟩,⟨(R Z2188 u108 108),Z5518,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3012,Z6218,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4234,(R Z7332 u24 24),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1469 29),Z5124,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z5638,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3201,(R Z6452 u24 24),Z3201,Z3201⟩⟩,⟨⟨Z908,Z4492,(R (R Z7569 u24 24) u99 99),Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5247 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z5754,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3397,Z6654,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z6721,(R u65 Z24 65)⟩,⟨Z982,(R Z4536 u96 96),(R Z7603 u99 99),Z982⟩,⟨Z1789,Z5279,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z5799,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z3730,Z6918,Z194⟩,⟨(R Z1173 u24 24),(R (R Z4787 u72 72) u84 84),Z7810,(R Z1173 u24 24)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z5410 u84 84),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6056 u24 24),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4032 u72 72),(R Z7176 u24 24),(R u65 Z447 65)⟩,⟨Z1366,(R Z4893 u72 72),Z1366,Z1366⟩,⟨(R u44 Z2250 44),Z5546,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3043,Z6280,Z3043,Z3043⟩⟩,⟨⟨Z671,(R Z4306 u84 84),(R Z7368 u99 99),Z671⟩,⟨(R u93 Z1499 93),Z5150,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5670,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u64 Z3268 64),Z6496,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,(R Z6806 u24 24),(R u1 Z42 1)⟩,⟨(R Z1012 u24 24),Z4588,(R (R Z7654 u24 24) u99 99),(R Z1012 u24 24)⟩,⟨(R u44 Z1835 44),Z5311,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2678 u84 84),Z5845,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z267,Z3821,(R Z6976 u24 24),Z267⟩,⟨Z1197,(R Z4824 u72 72),Z1197,Z1197⟩,⟨(R u103 Z2061 103),(R Z5454 u96 96),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2964,(R Z6122 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u76 Z497 76),Z4143,(R (R Z7229 u24 24) u99 99),(R u76 Z497 76)⟩,⟨Z1401,(R (R Z5077 u84 84) u96 96),Z1401,Z1401⟩,⟨(R u45 Z2307 45),Z5584,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6372,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4378 u96 96),(R Z7508 u24 24),(R Z747 u16 16)⟩,⟨(R u93 Z1535 93),Z5182,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R Z5708 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,Z6540,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3586,Z6831,(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),Z4670,(R Z7700 u99 99),(R Z1117 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z5352 u84 84) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z5962,Z2754,Z2754⟩⟩,⟨⟨Z302,Z3873,Z7039,Z302⟩,⟨(R u93 Z1293 93),(R Z4846 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,Z5488,Z2161,Z2161⟩,⟨Z2987,(R Z6187 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R Z536 u12 12),(R Z4190 u84 84),Z7307,(R Z536 u12 12)⟩,⟨Z1422,(R Z5104 u96 96),Z1422,Z1422⟩,⟨(R u109 Z2328 109),Z5610,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6426,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4450,(R Z7534 u99 99),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5215,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z5736 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R Z6584 u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3642,(R Z6854 u99 99),(R Z139 u99 99)⟩,⟨Z1141,(R Z4756 u72 72),Z7760,Z1141⟩,⟨Z1957,(R Z5379 u84 84),Z1957,Z1957⟩,⟨(R Z2813 u39 39),Z6006,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u103 Z345 103),(R Z3991 u72 72),(R Z7098 u99 99),(R u103 Z345 103)⟩,⟨Z1342,(R Z4866 u72 72),Z1342,Z1342⟩,⟨(R u44 Z2197 44),Z5522,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3023,Z6226,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4254 u84 84),(R Z7337 u24 24),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1483 29),Z5128,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),Z5645,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3206 u128 128),(R (R Z6460 u24 24) u99 99),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4510,(R Z7574 u24 24),(R Z930 u84 84)⟩,⟨Z1734,Z5255,Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z5760,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3413,Z6664,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,Z6678,(R u1 Z5 1)⟩,⟨Z936,(R Z4518 u96 96),Z7582,Z936⟩,⟨Z1751,(R Z5262 u96 96),Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z5773,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z154,Z3651,Z6870,Z154⟩,⟨Z1146,(R Z4765 u72 72),(R Z7771 u99 99),Z1146⟩,⟨Z1967,(R Z5389 u84 84),Z1967,Z1967⟩,⟨Z2831,Z6016,Z2831,Z2831⟩⟩,⟨⟨Z360,(R (R Z4007 u72 72) u96 96),(R Z7119 u99 99),Z360⟩,⟨Z1349,(R Z4873 u72 72),Z1349,Z1349⟩,⟨(R (R Z2236 u99 99) u108 108),Z5530,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3029,(R Z6246 u24 24),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4274 u84 84),Z7351,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1488 93),Z5135,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R Z5654 u96 96),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3216 64),(R Z6471 u24 24),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R Z6752 u24 24),(R u65 Z29 65)⟩,⟨Z988,(R Z4547 u96 96),(R Z7637 u24 24),Z988⟩,⟨Z1822,Z5293,Z1822,Z1822⟩,⟨(R u56 Z2635 56),Z5806,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R Z6947 u24 24),(R u65 Z221 65)⟩,⟨Z1180,(R (R Z4802 u72 72) u96 96),Z1180,Z1180⟩,⟨Z2030,Z5419,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z6080,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z466,(R Z4046 u72 72),Z7205,Z466⟩,⟨Z1380,(R Z4902 u72 72),Z1380,Z1380⟩,⟨(R u44 Z2263 44),Z5554,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3049,Z6350,Z3049,Z3049⟩⟩,⟨⟨(R Z695 u16 16),(R Z4326 u96 96),Z7490,(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),Z5156,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u44 Z2446 44),Z5678,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6510,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3538,(R Z6818 u24 24),(R u65 Z63 65)⟩,⟨(R u29 Z1056 29),Z4610,(R Z7661 u24 24),(R u29 Z1056 29)⟩,⟨Z1860,(R Z5328 u84 84),Z1860,Z1860⟩,⟨(R u49 Z2693 49),Z5855,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z290,Z3843,(R Z6983 u99 99),Z290⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R Z4832 u72 72),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R u109 Z2110 109),(R Z5461 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2970,Z6146,Z2970,Z2970⟩⟩,⟨⟨Z503,Z4152,Z7238,Z503⟩,⟨Z1408,Z5088,Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z5593,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6394,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨Z776,Z4404,Z7514,Z776⟩,⟨(R u29 Z1555 29),Z5191,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z5715 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3324,Z6554,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z6840,(R u1 Z100 1)⟩,⟨Z1124,Z4692,Z7724,Z1124⟩,⟨Z1936,(R (R Z5363 u84 84) u96 96),Z1936,Z1936⟩,⟨Z2778,Z5978,Z2778,Z2778⟩⟩,⟨⟨Z314,Z3879,Z7082,Z314⟩,⟨Z1315,(R (R Z4852 u72 72) u96 96),Z1315,Z1315⟩,⟨Z2180,Z5502,Z2180,Z2180⟩,⟨Z2993,Z6196,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z543 76),(R Z4212 u96 96),Z7314,(R u76 Z543 76)⟩,⟨(R Z1437 u12 12),Z5113,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2335 45),Z5620,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6438,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z895,(R Z4471 u96 96),Z7541,Z895⟩,⟨(R (R Z1627 u16 16) u24 24),Z5229,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2530 49),(R Z5742 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3382,(R Z6596 u99 99),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3452,Z6683,(R u1 Z11 1)⟩,⟨Z957,(R Z4528 u96 96),Z7592,Z957⟩,⟨Z1760,(R Z5267 u96 96),Z1760,Z1760⟩,⟨(R u49 Z2588 49),Z5780,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z164,Z3679,Z6887,Z164⟩,⟨Z1164,(R Z4774 u72 72),(R Z7783 u99 99),Z1164⟩,⟨Z1974,(R Z5401 u84 84),Z1974,Z1974⟩,⟨(R u56 Z2841 56),Z6024,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4014 u72 72),(R Z7139 u99 99),(R (R Z378 u16 16) u24 24)⟩,⟨Z1355,(R Z4884 u72 72),Z1355,Z1355⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5536 u96 96),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3033,Z6254,Z3033,Z3033⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4285 u84 84),Z7357,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5141 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),(R Z5661 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3259 u128 128),(R Z6478 u24 24),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R Z6794 u24 24),Z35⟩,⟨Z997,(R Z4552 u96 96),(R Z7641 u24 24),Z997⟩,⟨(R u44 Z1827 44),Z5300,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2647 56),Z5814,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z244,Z3773,Z6953,Z244⟩,⟨Z1186,(R Z4810 u72 72),Z1186,Z1186⟩,⟨Z2045,(R Z5432 u96 96),Z2045,Z2045⟩,⟨(R u113 Z2934 113),Z6090,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4126 u84 84),Z7210,(R Z480 u12 12)⟩,⟨Z1388,Z5063,Z1388,Z1388⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5569,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u44 Z3055 44),Z6358,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 Z712 80),Z4336,Z7495,(R u80 Z712 80)⟩,⟨(R u29 Z1508 29),Z5162,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5695,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6518,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R Z6823 u24 24),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4618,(R Z7688 u99 99),(R u93 Z1077 93)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5341 u84 84) u96 96),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2720 113),Z5866,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3854,(R Z6992 u99 99),(R Z294 u72 72)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R Z4837 u72 72),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2133,Z5466,Z2133,Z2133⟩,⟨Z2976,Z6158,Z2976,Z2976⟩⟩,⟨⟨Z512,Z4172,Z7251,Z512⟩,⟨Z1412,Z5092,Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R Z5601 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3087,Z6408,Z3087,Z3087⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4426 u96 96),(R Z7522 u99 99),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1565 29),(R Z5198 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R Z5720 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3328,Z6562,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z6845,(R u1 Z104 1)⟩,⟨Z1133,Z4708,(R Z7736 u99 99),Z1133⟩,⟨Z1945,(R (R Z5368 u84 84) u96 96),Z1945,Z1945⟩,⟨(R Z2782 u120 120),Z5986,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z325 u39 39),(R Z3911 u84 84),(R Z7086 u99 99),(R Z325 u39 39)⟩,⟨Z1323,(R (R Z4857 u72 72) u96 96),Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z5511,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,Z6212,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z547 76),Z4219,(R Z7320 u24 24),(R u76 Z547 76)⟩,⟨(R u76 Z1449 76),Z5120,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2339 45),Z5633,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,(R Z6449 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z905,Z4479,Z7559,Z905⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5240,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z5750 u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3393,Z6612,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,Z6694,(R u65 Z21 65)⟩,⟨Z979,(R Z4533 u96 96),(R Z7600 u99 99),Z979⟩,⟨(R Z1786 u39 39),Z5275,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2602 113),Z5787,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3725,Z6903,(R u76 Z176 76)⟩,⟨(R Z1170 u24 24),(R Z4781 u72 72),(R Z7791 u99 99),(R Z1170 u24 24)⟩,⟨(R u103 Z2013 103),(R Z5406 u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6050,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4028 u72 72),(R Z7143 u99 99),(R u65 Z440 65)⟩,⟨Z1359,(R Z4889 u72 72),Z1359,Z1359⟩,⟨(R u44 Z2245 44),(R Z5541 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3038,Z6272,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4294 u84 84),(R Z7365 u99 99),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5146 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5666,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 Z3265 64),(R Z6486 u24 24),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z6798,(R u1 Z39 1)⟩,⟨Z1004,Z4583,(R Z7647 u24 24),Z1004⟩,⟨(R u44 Z1832 44),Z5305,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2675 u120 120),Z5841,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z261,Z3799,(R Z6972 u24 24),Z261⟩,⟨Z1193,(R Z4820 u72 72),Z1193,Z1193⟩,⟨(R Z2052 u39 39),Z5445,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2958,Z6113,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z488 76),Z4138,Z7217,(R u76 Z488 76)⟩,⟨Z1395,Z5070,Z1395,Z1395⟩,⟨(R u45 Z2303 45),Z5578,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u44 Z3060 44),(R Z6367 u99 99),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z724,Z4358,(R Z7504 u24 24),Z724⟩,⟨(R u93 Z1532 93),Z5175,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),Z5700,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z6528,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,(R Z6827 u24 24),(R u65 Z71 65)⟩,⟨Z1095,Z4650,Z7694,Z1095⟩,⟨(R u45 Z1880 45),(R Z5347 u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2748 56),Z5954,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z298,Z3861,(R Z7007 u99 99),Z298⟩,⟨(R u93 Z1286 93),(R Z4842 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2151 44),Z5476,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2984,Z6182,Z2984,Z2984⟩⟩,⟨⟨Z531,Z4183,(R Z7260 u99 99),Z531⟩,⟨Z1417,Z5100,Z1417,Z1417⟩,⟨(R u109 Z2324 109),(R Z5606 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6416 u99 99),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4442,Z7528,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5211 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,(R Z5732 u96 96),Z2522,Z2522⟩,⟨Z3352,(R Z6578 u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R Z6851 u99 99),(R u65 Z125 65)⟩,⟨Z1137,Z4731,Z7742,Z1137⟩,⟨Z1950,(R Z5375 u84 84),Z1950,Z1950⟩,⟨(R Z2786 u120 120),(R Z5994 u99 99),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),(R Z3983 u72 72),Z7092,(R u103 Z342 103)⟩,⟨Z1330,(R Z4862 u72 72),Z1330,Z1330⟩,⟨Z2189,Z5519,Z2189,Z2189⟩,⟨Z3018,Z6220,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z593 76),Z4242,(R Z7333 u24 24),(R u76 Z593 76)⟩,⟨(R u29 Z1470 29),Z5125,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),Z5640,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3202,(R Z6454 u24 24),Z3202,Z3202⟩⟩,⟨⟨Z926,Z4494,(R Z7570 u24 24),Z926⟩,⟨Z1712,Z5248,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z5755,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3399,Z6656,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3464,(R Z6722 u99 99),(R u65 Z25 65)⟩,⟨(R Z983 u84 84),(R Z4542 u96 96),Z7625,(R Z983 u84 84)⟩,⟨(R Z1791 u39 39),Z5282,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),Z5800,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3732,(R Z6920 u24 24),(R u1 Z195 1)⟩,⟨Z1175,(R (R (R Z4788 u72 72) u84 84) u96 96),Z7835,Z1175⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z5411 u84 84),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6058,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4038 u72 72),Z7180,(R u65 Z452 65)⟩,⟨Z1368,(R Z4895 u72 72),Z1368,Z1368⟩,⟨(R u44 Z2253 44),Z5548,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3044,Z6282,Z3044,Z3044⟩⟩,⟨⟨Z688,(R Z4308 u84 84),Z7374,Z688⟩,⟨Z1500,Z5151,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5671,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z6498 u99 99),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3530,Z6807,(R u1 Z43 1)⟩,⟨Z1042,Z4594,(R (R Z7655 u24 24) u99 99),Z1042⟩,⟨(R u44 Z1836 44),Z5312,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2679 u84 84) u120 120),Z5846,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z268,Z3823,(R Z6977 u24 24),Z268⟩,⟨Z1198,(R (R Z4827 u72 72) u96 96),Z1198,Z1198⟩,⟨Z2067,(R Z5455 u96 96),Z2067,Z2067⟩,⟨Z2965,Z6126,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z498 76),(R Z4146 u96 96),(R Z7230 u24 24),(R u76 Z498 76)⟩,⟨Z1403,(R Z5078 u84 84),Z1403,Z1403⟩,⟨(R u45 Z2312 45),Z5585,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3066 44),Z6378,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4379 u96 96),(R Z7509 u24 24),(R Z748 u16 16)⟩,⟨(R u93 Z1536 93),Z5184,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),(R Z5710 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,Z6546,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,Z6833,(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),Z4672,(R Z7702 u99 99),(R Z1118 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5353 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,Z5964,Z2768,Z2768⟩⟩,⟨⟨Z303,Z3874,(R Z7044 u99 99),Z303⟩,⟨Z1304,(R Z4847 u72 72),Z1304,Z1304⟩,⟨Z2170,Z5489,Z2170,Z2170⟩,⟨Z2988,(R Z6188 u24 24),Z2988,Z2988⟩⟩,⟨⟨(R Z537 u12 12),Z4202,(R Z7308 u24 24),(R Z537 u12 12)⟩,⟨Z1424,Z5105,Z1424,Z1424⟩,⟨Z2329,Z5612,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6428,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4458,(R Z7535 u99 99),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5216,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R Z5737 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,(R Z6586 u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z6857,Z141⟩,⟨Z1142,(R (R Z4757 u72 72) u96 96),Z7761,Z1142⟩,⟨Z1961,(R Z5380 u84 84),Z1961,Z1961⟩,⟨(R u103 Z2827 103),Z6008,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z346 103),(R Z3995 u72 72),(R Z7107 u24 24),(R u103 Z346 103)⟩,⟨Z1343,(R Z4867 u72 72),Z1343,Z1343⟩,⟨(R u44 Z2198 44),Z5523,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3024,Z6228,Z3024,Z3024⟩⟩,⟨⟨(R u76 Z599 76),(R Z4258 u84 84),(R Z7341 u24 24),(R u76 Z599 76)⟩,⟨(R u93 Z1484 93),Z5129,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z5646,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3207 u128 128),(R Z6462 u24 24),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4513 u96 96),(R Z7575 u24 24),(R Z931 u84 84)⟩,⟨Z1735,Z5256,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z5768,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,Z6666,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3428,Z6680,(R u1 Z8 1)⟩,⟨Z941,(R Z4519 u96 96),Z7585,Z941⟩,⟨Z1753,(R Z5263 u96 96),Z1753,Z1753⟩,⟨(R u49 Z2579 49),Z5776,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z160,Z3661,Z6875,Z160⟩,⟨Z1147,(R Z4766 u72 72),(R Z7772 u99 99),Z1147⟩,⟨Z1969,(R Z5397 u84 84),Z1969,Z1969⟩,⟨(R u103 Z2832 103),Z6018,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z366,(R Z4009 u72 72),(R Z7128 u99 99),Z366⟩,⟨Z1351,(R Z4874 u72 72),Z1351,Z1351⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5532 u96 96),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3030,(R Z6248 u24 24),Z3030,Z3030⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4276 u84 84),(R Z7353 u99 99),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1489 93),Z5136,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R Z5656 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3237,(R Z6472 u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z6759,(R u65 Z30 65)⟩,⟨Z991,(R Z4548 u96 96),(R Z7638 u24 24),Z991⟩,⟨(R u44 Z1823 44),Z5295,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2641 56),Z5808,(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z6948,(R u65 Z226 65)⟩,⟨Z1181,(R Z4803 u72 72),Z1181,Z1181⟩,⟨(R u56 Z2042 56),(R Z5420 u96 96),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2927 113),Z6082,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z476,(R Z4047 u72 72),(R Z7206 u99 99),Z476⟩,⟨Z1381,(R Z4903 u72 72),Z1381,Z1381⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5556,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3051,(R Z6353 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z696,(R Z4327 u96 96),Z7491,Z696⟩,⟨(R u29 Z1505 29),Z5158,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5688,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 Z3274 64),Z6512,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R Z6819 u24 24),(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),Z4611,(R Z7674 u24 24),(R u29 Z1057 29)⟩,⟨Z1863,(R Z5330 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z5860,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z3847,Z6986,Z291⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4833 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2115 109),(R Z5462 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2972,Z6150,Z2972,Z2972⟩⟩,⟨⟨Z504,Z4154,Z7240,Z504⟩,⟨Z1409,Z5089,Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z5596,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3072 44),(R Z6402 u24 24),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4410,Z7516,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1556 29),Z5192,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z5716 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z6556,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z6842,(R u1 Z101 1)⟩,⟨Z1125,Z4702,Z7725,Z1125⟩,⟨Z1937,(R (R Z5364 u84 84) u96 96),Z1937,Z1937⟩,⟨Z2779,Z5980,Z2779,Z2779⟩⟩,⟨⟨(R Z322 u39 39),Z3880,(R Z7083 u24 24),(R Z322 u39 39)⟩,⟨Z1316,(R (R Z4853 u72 72) u96 96),Z1316,Z1316⟩,⟨Z2182,Z5508,Z2182,Z2182⟩,⟨Z2994,(R Z6198 u99 99),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z544 76),Z4214,Z7315,(R u76 Z544 76)⟩,⟨(R Z1439 u12 12),(R Z5116 u96 96),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2336 45),Z5622,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6440,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z900,(R Z4472 u96 96),Z7542,Z900⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5232,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R Z5744 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3384,Z6606,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z6684,(R u1 Z18 1)⟩,⟨Z959,(R Z4530 u96 96),Z7594,Z959⟩,⟨Z1761,Z5270,Z1761,Z1761⟩,⟨(R u49 Z2589 49),Z5781,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3689,(R Z6889 u24 24),(R Z165 u12 12)⟩,⟨Z1165,(R Z4775 u72 72),(R Z7787 u99 99),Z1165⟩,⟨Z1975,(R Z5402 u84 84),Z1975,Z1975⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6030,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4016 u72 72),(R Z7140 u99 99),(R (R Z379 u16 16) u24 24)⟩,⟨Z1356,(R Z4886 u72 72),Z1356,Z1356⟩,⟨(R Z2241 u99 99),(R Z5537 u96 96),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3034,Z6256,Z3034,Z3034⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4286 u84 84),Z7360,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5142 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z5662 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3260 u128 128),(R Z6480 u24 24),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,Z6795,(R u1 Z36 1)⟩,⟨Z998,Z4556,(R (R Z7643 u24 24) u99 99),Z998⟩,⟨Z1828,Z5301,Z1828,Z1828⟩,⟨Z2652,Z5815,Z2652,Z2652⟩⟩,⟨⟨Z247,Z3793,Z6954,Z247⟩,⟨Z1187,(R Z4811 u72 72),Z1187,Z1187⟩,⟨(R u56 Z2046 56),Z5434,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2942,Z6094,Z2942,Z2942⟩⟩,⟨⟨(R Z481 u12 12),Z4130,Z7212,(R Z481 u12 12)⟩,⟨Z1390,Z5064,Z1390,Z1390⟩,⟨(R u45 Z2297 45),Z5574,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3056,Z6362,Z3056,Z3056⟩⟩,⟨⟨(R u80 Z713 80),Z4342,(R Z7501 u24 24),(R u80 Z713 80)⟩,⟨(R u29 Z1509 29),Z5163,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z5696,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6520,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R Z6824 u24 24),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z4619,Z7689,(R u93 Z1082 93)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5342 u84 84),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2731,Z5867,Z2731,Z2731⟩⟩,⟨⟨(R Z295 u72 72),Z3855,Z6995,(R Z295 u72 72)⟩,⟨Z1254,(R (R Z4838 u72 72) u96 96),Z1254,Z1254⟩,⟨Z2136,Z5468,Z2136,Z2136⟩,⟨Z2978,Z6170,Z2978,Z2978⟩⟩,⟨⟨Z524,Z4178,Z7254,Z524⟩,⟨Z1413,Z5096,Z1413,Z1413⟩,⟨(R u109 Z2321 109),(R Z5602 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,Z6410,Z3093,Z3093⟩⟩,⟨⟨Z830,(R Z4428 u96 96),Z7523,Z830⟩,⟨(R u29 Z1566 29),(R Z5201 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R Z5722 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,Z6564,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z6846,(R u65 Z115 65)⟩,⟨Z1134,Z4722,(R Z7737 u99 99),Z1134⟩,⟨Z1946,(R (R Z5370 u84 84) u96 96),Z1946,Z1946⟩,⟨(R Z2783 u120 120),Z5988,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z326 u39 39),(R Z3978 u72 72),Z7087,(R Z326 u39 39)⟩,⟨Z1327,(R (R Z4858 u72 72) u96 96),Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z5515,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3006,Z6214,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z548 76),Z4226,(R Z7323 u99 99),(R u76 Z548 76)⟩,⟨(R u76 Z1455 76),Z5121,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2356 109),Z5636,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3169 64),(R Z6450 u24 24),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z906,Z4486,(R Z7567 u24 24),Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5242,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R Z5751 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3394,Z6616,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,Z6696,(R u65 Z22 65)⟩,⟨Z980,(R Z4534 u96 96),(R Z7601 u99 99),Z980⟩,⟨(R Z1787 u39 39),Z5276,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),Z5788,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3726,(R Z6905 u24 24),(R u76 Z182 76)⟩,⟨(R Z1171 u24 24),(R Z4782 u72 72),(R Z7792 u99 99),(R Z1171 u24 24)⟩,⟨(R u103 Z2019 103),(R Z5407 u84 84),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z6054 u24 24),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4030 u72 72),Z7165,(R u65 Z441 65)⟩,⟨Z1360,(R Z4891 u72 72),Z1360,Z1360⟩,⟨(R u44 Z2247 44),Z5544,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3041,Z6274,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4296 u84 84),(R Z7366 u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5147 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),Z5667,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z6488 u24 24),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3510,Z6800,(R u1 Z40 1)⟩,⟨Z1005,Z4584,(R Z7649 u24 24),Z1005⟩,⟨(R u44 Z1833 44),Z5306,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2676 u84 84) u120 120),Z5842,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z262,Z3800,(R (R Z6973 u24 24) u99 99),Z262⟩,⟨Z1195,(R Z4821 u72 72),Z1195,Z1195⟩,⟨(R u103 Z2057 103),Z5449,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2959,Z6114,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z489 76),Z4139,(R Z7218 u99 99),(R u76 Z489 76)⟩,⟨Z1396,Z5071,Z1396,Z1396⟩,⟨(R u45 Z2304 45),Z5579,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3061,(R Z6368 u99 99),Z3061,Z3061⟩⟩,⟨⟨Z741,Z4362,(R Z7506 u24 24),Z741⟩,⟨(R u93 Z1533 93),Z5180,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2498 49),Z5701,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 Z3283 64),(R Z6534 u99 99),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z87,Z3582,Z6829,Z87⟩,⟨Z1114,Z4652,(R Z7697 u99 99),Z1114⟩,⟨(R Z1894 u39 39),(R Z5350 u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u56 Z2749 56),Z5956,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z299 u72 72),Z3866,Z7011,(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),(R Z4843 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2152 44),Z5478,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2985,Z6184,Z2985,Z2985⟩⟩,⟨⟨(R Z533 u12 12),Z4186,Z7269,(R Z533 u12 12)⟩,⟨Z1418,Z5101,Z1418,Z1418⟩,⟨(R u109 Z2325 109),(R Z5607 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3102 u108 108),Z6418,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4444,(R Z7531 u99 99),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5212,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z5733 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3353,(R Z6580 u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R Z6852 u99 99),(R u65 Z126 65)⟩,⟨Z1138,Z4732,Z7745,Z1138⟩,⟨Z1951,(R Z5376 u84 84),Z1951,Z1951⟩,⟨Z2787,(R Z5996 u99 99),Z2787,Z2787⟩⟩,⟨⟨Z343,(R (R Z3986 u72 72) u84 84),Z7093,Z343⟩,⟨Z1335,(R Z4863 u72 72),Z1335,Z1335⟩,⟨(R u44 Z2193 44),Z5520,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3020,Z6222,Z3020,Z3020⟩⟩,⟨⟨(R u76 Z594 76),Z4246,(R (R Z7334 u24 24) u99 99),(R u76 Z594 76)⟩,⟨(R u29 Z1474 29),Z5126,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),Z5641,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3204,(R Z6456 u24 24),Z3204,Z3204⟩⟩,⟨⟨Z927,Z4496,(R Z7572 u24 24),Z927⟩,⟨Z1723,Z5251,Z1723,Z1723⟩,⟨(R u113 Z2555 113),Z5758,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3401,Z6658,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,Z6725,(R u65 Z26 65)⟩,⟨(R Z984 u84 84),(R Z4543 u96 96),(R Z7633 u24 24),(R Z984 u84 84)⟩,⟨Z1818,Z5283,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z5801,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3733,(R Z6923 u99 99),(R u1 Z201 1)⟩,⟨Z1177,(R (R Z4789 u72 72) u84 84),Z7844,Z1177⟩,⟨(R u103 Z2027 103),(R Z5415 u84 84),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6062,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z455,(R Z4039 u72 72),Z7202,Z455⟩,⟨Z1369,(R Z4896 u72 72),Z1369,Z1369⟩,⟨(R u44 Z2254 44),Z5549,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3045,Z6284,Z3045,Z3045⟩⟩,⟨⟨(R Z692 u16 16),(R Z4310 u84 84),Z7375,(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),Z5152,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z5674,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3270 64),(R Z6500 u99 99),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z6808,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z4595,(R (R Z7656 u24 24) u99 99),(R u29 Z1044 29)⟩,⟨(R u44 Z1838 44),(R Z5317 u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2680 u84 84) u120 120),Z5850,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z272,Z3824,(R Z6979 u24 24),Z272⟩,⟨Z1199,(R Z4828 u72 72),Z1199,Z1199⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5457 u96 96),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2967,Z6130,Z2967,Z2967⟩⟩,⟨⟨(R u76 Z499 76),(R Z4147 u96 96),(R Z7233 u24 24),(R u76 Z499 76)⟩,⟨Z1404,(R Z5079 u84 84),Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z5586,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u44 Z3068 44),Z6382,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 Z755 80),Z4384,(R Z7510 u24 24),(R u80 Z755 80)⟩,⟨(R Z1552 u96 96),Z5185,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2508 113),(R Z5711 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,Z6548,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,Z6834,(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),Z4686,(R Z7703 u99 99),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5358 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,Z5966,Z2769,Z2769⟩⟩,⟨⟨Z305,Z3875,Z7054,Z305⟩,⟨Z1307,(R Z4848 u72 72),Z1307,Z1307⟩,⟨Z2171,Z5496,Z2171,Z2171⟩,⟨Z2989,Z6190,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z539 76),Z4206,Z7310,(R u76 Z539 76)⟩,⟨Z1426,Z5109,Z1426,Z1426⟩,⟨(R u45 Z2330 45),Z5615,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6430,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4462,(R Z7536 u99 99),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),Z5219,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),(R Z5738 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3363,(R Z6588 u99 99),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z147,Z3645,Z6858,Z147⟩,⟨Z1143,(R Z4758 u72 72),Z7763,Z1143⟩,⟨Z1962,(R Z5381 u84 84),Z1962,Z1962⟩,⟨Z2828,Z6010,Z2828,Z2828⟩⟩,⟨⟨(R Z347 u72 72),(R Z3998 u72 72),(R (R Z7109 u24 24) u99 99),(R Z347 u72 72)⟩,⟨Z1344,(R Z4869 u72 72),Z1344,Z1344⟩,⟨(R u44 Z2199 44),Z5526,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3025,Z6238,Z3025,Z3025⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4262 u84 84),Z7343,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1485 93),Z5131,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z5650,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3208 u128 128),(R Z6463 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4514 u96 96),(R Z7576 u24 24),(R Z932 u84 84)⟩,⟨Z1736,(R Z5258 u96 96),Z1736,Z1736⟩,⟨Z2575,Z5769,Z2575,Z2575⟩,⟨Z3418,Z6668,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33707 ok33707)
