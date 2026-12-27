import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s27541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 112162400469046) (lf 101716168319113) (lf 101716168319113)) (node (lf 7969930299079227113608) (lf 16510050422) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136905372803273)) (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593222676) (lf 7379481342685233922078) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610181) (lf 101166076067876) (lf 64327403610181) (lf 64327403610181)) (lf 16577896691)) (node (node (lf 1543675923) (lf 900815593925050414) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 747672313188892680) (lf 516123) (lf 516123)) (lf 1827027) (lf 1121531563521933528)) (node (node (lf 86441664369572064459407374) (lf 136349911810076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 1098968479434702884) (lf 1728707) (lf 1728707)) (lf 1876131) (lf 3211559))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 13422477384) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 107761266884616) (lf 14027432139) (lf 14027432139)) (lf 16175161549)) (node (node (lf 5033271307) (lf 17046683715) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 1008901985317683246) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 114361557975096) (lf 119311307415701) (lf 119311307415701)) (lf 16712114357)) (node (node (lf 117110136283283) (lf 98961818411060) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575925) (lf 891797947766325260) (lf 4362575925) (lf 4362575925)) (lf 1843421) (lf 140204243271902)) (node (node (lf 303139) (lf 11544100908) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1071957876786708536) (lf 1630279) (lf 1630279)) (lf 7852564517) (lf 3391803))) (node (node (node (lf 10000343173) (lf 10469531676) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 15033172054) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322848423588385046542) (lf 114358605185036) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1957999)) (node (node (lf 13758472325) (lf 878307491057238046) (lf 13758472325) (lf 13758472325)) (node (lf 135801968418983) (lf 6641611587432091074604) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 130855037943876) (lf 65426780905495) (lf 65426780905495)) (lf 140204444672243)) (node (node (lf 47832447049751) (lf 954873085252239432) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 972862741193359374) (lf 4362592311) (lf 4362592311)) (lf 1040479) (lf 3547567)) (node (node (lf 99517145063557) (lf 105564659515436) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453641) (lf 936857582399258694) (lf 44535120453641) (lf 44535120453641)) (lf 7047274535) (lf 3260743))) (node (node (node (lf 2617368583) (lf 12080144436) (lf 2617368583) (lf 2617368583)) (node (lf 3557187603) (lf 7379481341585722294300) (lf 3557187603) (lf 3557187603)) (node (lf 16174948557) (lf 107761669537806) (lf 16174948557) (lf 16174948557)) (lf 9372026984762366017710)) (node (node (lf 11745222795) (lf 864785697394393132) (lf 11745222795) (lf 11745222795)) (node (lf 101717107974313) (lf 7822284277342989189172) (lf 101717107974313) (lf 101717107974313)) (node (lf 136904298930389) (lf 135254426697816) (lf 136904298930389) (lf 136904298930389)) (lf 66528306077785)) (node (node (lf 1269899) (lf 136352529055830) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 738675561106538518) (lf 17114325175) (lf 17114325175)) (lf 15101305049) (lf 3440925)) (node (node (lf 127005875314855) (lf 123156980039726) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502125765) (lf 1044953871208480856) (lf 119310502125765) (lf 119310502125765)) (lf 15503777959) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044928033423917192) (lf 131953610063926) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443753096) (lf 7674512142180183867400) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9150666052579048063176)) (node (node (lf 1188989884648439812) (lf 1597526) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103916265447589) (lf 783720904437121068) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632900) (lf 118758262374436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880243)) (node (node (lf 12013723795) (lf 918829992434565166) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 972862740790706184) (lf 1564861) (lf 1564861)) (lf 1728667) (lf 1121530463204868280)) (node (node (lf 14966841503) (lf 95668115193886) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128261) (lf 882796796832153638) (lf 46734412128261) (lf 46734412128261)) (lf 1892515) (lf 3211569))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 11611234469) (lf 139651399532616) (lf 11611234469) (lf 11611234469)) (node (lf 14027432077) (lf 108860778528776) (lf 14027432077) (lf 14027432077)) (lf 15772262573)) (node (node (lf 1155085) (lf 878296495806578716) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 918833291304992820) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 135252279214136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443547829)) (node (node (lf 117110136283269) (lf 107214598225974) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074909) (lf 1071941932861472780) (lf 4094074909) (lf 4094074909)) (lf 14832803997) (lf 1148553160883421374)) (node (node (lf 1351843) (lf 12886278208) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 891820488761327684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638241477) (lf 3375425))) (node (node (node (lf 11074117765) (lf 10603749406) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 131956428636256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448841) (lf 6789077437138304417806) (lf 5436448841) (lf 5436448841)) (lf 7584210991)) (node (node (lf 95118293049477) (lf 94569275613228) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925158) (lf 7527172396562072010796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 114362497499206) (lf 1777753) (lf 1777753)) (lf 136905775440055)) (node (node (lf 100615985488007) (lf 112155958018115) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309039) (lf 1107970730014720014) (lf 4228309039) (lf 4228309039)) (lf 15101321375) (lf 3260681)) (node (node (lf 8412526040113757855906) (lf 11543429164) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852101) (lf 1098987171132375110) (lf 48933703852101) (lf 48933703852101)) (lf 7986798663) (lf 3391821))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 7822338307344378200092) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 118756785979406) (lf 16175079633) (lf 16175079633)) (lf 1144045712696983726)) (node (node (lf 96217938911371) (lf 918828892922937388) (lf 96217938911371) (lf 96217938911371)) (node (lf 136901614297257) (lf 9372026958916594040896) (lf 136901614297257) (lf 136901614297257)) (lf 136354476007636) (lf 13872496543862660726840)) (node (node (lf 10478164998020038606868) (lf 11275567132) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 936833944711200790) (lf 1581121) (lf 1581121)) (lf 843877) (lf 3359007)) (node (node (lf 127005338427527) (lf 100067638165556) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035271) (lf 14496235547) (lf 128107132035271) (lf 128107132035271)) (lf 13282196226605860044900) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 112163071557696) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 7305658325498614562824) (lf 13758980235) (lf 13758980235)) (lf 9150666052579047833768)) (node (node (lf 13490004103) (lf 16107462768) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025301) (lf 1144008874627416108) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 8560181054193896308774) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 13724918087124272316468)) (node (node (lf 29139004465171) (lf 1008913530592428078) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564851) (lf 10402988040) (lf 1564851) (lf 1564851)) (lf 6510321749) (lf 2007229)) (node (node (lf 15100797085) (lf 109961766567966) (lf 15100797085) (lf 15100797085)) (node (lf 117111747322053) (lf 1044926383417786406) (lf 117111747322053) (lf 117111747322053)) (lf 1990851) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 131955086458956) (lf 1433647) (lf 1433647)) (node (lf 7449747527) (lf 114358336749576) (lf 7449747527) (lf 7449747527)) (lf 1974477)) (node (node (lf 42334217805837) (lf 900827138327379996) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 918844286421270600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 108864805060676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69827109511283)) (node (node (lf 954862087049461892) (lf 918841539252813888) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581245) (lf 698139315632504846) (lf 1581245) (lf 1581245)) (lf 1826911) (lf 3219847)) (node (node (lf 1351717) (lf 1376342) (lf 1351717) (lf 1351717)) (node (lf 126457193447558) (lf 1071964473856475204) (lf 126457193447558) (lf 126457193447558)) (lf 1876133) (lf 3522881))) (node (node (node (lf 13221798021) (lf 11543085091) (lf 13221798021) (lf 13221798021)) (node (lf 7583834159) (lf 139654083887216) (lf 7583834159) (lf 7583834159)) (node (lf 7583965257) (lf 6789149494732342476814) (lf 7583965257) (lf 7583965257)) (lf 140203907735787)) (node (node (lf 25840603750411) (lf 100066832859171) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653868811560468630) (lf 7527082325669036064814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 135253218738246) (lf 53332287348809) (lf 53332287348809)) (lf 1144050661371822262)) (node (node (lf 100065692762246) (lf 1144026468625399884) (lf 100065692762246) (lf 100065692762246)) (node (lf 8523341871) (lf 828747553519894548) (lf 8523341871) (lf 8523341871)) (lf 12986944728738600517712) (lf 3244301)) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 13288562758) (lf 48933166948361) (lf 48933166948361)) (lf 16577798375) (lf 3408207))) (node (node (node (lf 13355786375) (lf 13087801408) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 1116978477548617756) (lf 1482805) (lf 1482805)) (node (lf 7718215763) (lf 7674728321559367811092) (lf 7718215763) (lf 7718215763)) (lf 7584211025)) (node (node (lf 1171597) (lf 954870334929666092) (lf 1171597) (lf 1171597)) (node (lf 136902151184553) (lf 90170356359204) (lf 136902151184553) (lf 136902151184553)) (lf 761939) (lf 136905775554745)) (node (node (lf 12684861589) (lf 100066027552796) (lf 12684861589) (lf 12684861589)) (node (lf 1597507) (lf 10403102742) (lf 1597507) (lf 1597507)) (lf 843843) (lf 3490079)) (node (node (lf 8486322021408760414342) (lf 116560312827956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 1099005862830047336) (lf 128107132035269) (lf 128107132035269)) (lf 13282196226605860028488) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 131954281152576) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 7305793433487435923464) (lf 44535388872717) (lf 44535388872717)) (lf 1925323)) (node (node (lf 13490266249) (lf 16643981379) (lf 13490266249) (lf 13490266249)) (node (lf 9002857885867424759956) (lf 900815594260594734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319253) (lf 107764488110136) (lf 134704470319253) (lf 134704470319253)) (lf 16443662549)) (node (node (lf 46732801187861) (lf 1144021519413788718) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466523) (lf 738675560435449868) (lf 1466523) (lf 1466523)) (lf 6241820701) (lf 14093884496544902398014)) (node (node (lf 1843357) (lf 123155906297886) (lf 1843357) (lf 1843357)) (node (lf 8412670172896167502018) (lf 11141341222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852597349) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 7449468943) (lf 123159530176596) (lf 7449468943) (lf 7449468943)) (node (lf 7449698319) (lf 130851011411976) (lf 7449698319) (lf 7449698319)) (lf 1876141)) (node (node (lf 9887797121271134789636) (lf 1144021518205829148) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 101717107859607) (lf 136350717116502) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 114362363281476) (lf 48934106488855) (lf 48934106488855)) (lf 69827109511223)) (node (node (lf 30238650327059) (lf 1080969474624847936) (lf 30238650327059) (lf 30238650327059)) (node (lf 12684992669) (lf 828747553117241358) (lf 12684992669) (lf 12684992669)) (lf 6510338079) (lf 3350935)) (node (node (lf 10773348923200854310916) (lf 17047027838) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 13154607172) (lf 57729259987013) (lf 57729259987013)) (lf 1892455) (lf 3293509))) (node (node (node (lf 1543577607) (lf 11678277678) (lf 1543577607) (lf 1543577607)) (node (lf 1369155863667130412) (lf 918826693429919772) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 62128917192777) (lf 91268994875406) (lf 62128917192777) (lf 62128917192777)) (lf 140203907735727)) (node (node (lf 3154239495) (lf 783720896249823267) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023607) (lf 8855337970971087274030) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 130855843250256) (lf 66526963769429) (lf 66526963769429)) (lf 2039929)) (node (node (lf 253979) (lf 1080980471888609364) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 1044920335634071572) (lf 12953575583) (lf 12953575583)) (lf 1585320401457315920) (lf 3162391)) (node (node (lf 100617059377319) (lf 109962840309806) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874249) (lf 1098992668690514000) (lf 57729796874249) (lf 57729796874249)) (lf 16040911047) (lf 3424597))) (node (node (node (lf 11208417415) (lf 13691543628) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 864783498035593246) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 8781587009179482718228) (lf 16309182611) (lf 16309182611)) (lf 16175194321)) (node (node (lf 1155209) (lf 1144021519279570988) (lf 1155209) (lf 1155209)) (node (lf 1116998273120780456) (lf 698134917183275016) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1827037) (lf 136905641238745)) (node (node (lf 10551816850382935736334) (lf 116558702215196) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 680003) (lf 891802896575283236) (lf 680003) (lf 680003)) (lf 1892581) (lf 3227941)) (node (node (lf 128104447402149) (lf 136351522422836) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 1108016360619688046) (lf 128106595131529) (lf 128106595131529)) (lf 136904835915945) (lf 3408225))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 548869) (lf 548869)) (node (lf 128105521160357) (lf 116560447045686) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560226109437932765320) (lf 7674485120582419595272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136905372803241)) (node (node (lf 145136138895364) (lf 14228676692) (lf 145136138895364) (lf 145136138895364)) (node (lf 101716973740197) (lf 9371765731446508404766) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 107763145932836) (lf 48933972254741) (lf 48933972254741)) (lf 16443662547)) (node (node (lf 10134659219) (lf 900815587818102830) (lf 10134659219) (lf 10134659219)) (node (lf 1007679) (lf 882790748243132424) (lf 1007679) (lf 1007679)) (lf 1827019) (lf 1121531563521933496)) (node (node (lf 10671546511) (lf 139648446742556) (lf 10671546511) (lf 10671546511)) (node (lf 1613893) (lf 1107975678689460260) (lf 1613893) (lf 1613893)) (lf 1925351) (lf 3227943))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 123158724870216) (lf 3020251173) (lf 3020251173)) (node (lf 13758980293) (lf 7674737322161552801800) (lf 13758980293) (lf 13758980293)) (lf 16175161517)) (node (node (lf 11476770955) (lf 17047249022) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 1080959579355742254) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 118759604551736) (lf 134704738771093) (lf 134704738771093)) (lf 136905641205941)) (node (node (lf 99516339626117) (lf 918834384642531382) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575917) (lf 936833944040112140) (lf 4362575917) (lf 4362575917)) (lf 15101304989) (lf 140204243271870)) (node (node (lf 319523) (lf 11678318638) (lf 319523) (lf 319523)) (node (lf 5839069255) (lf 1098979474550980664) (lf 5839069255) (lf 5839069255)) (lf 6778560549) (lf 3506491))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 16107044950) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879407054862) (lf 118756651761676) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 62129856929839)) (node (node (lf 11611119757) (lf 918823944785068062) (lf 11611119757) (lf 11611119757)) (node (lf 135802505322663) (lf 7379481350381815316524) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 7969930297422576746566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905775538359)) (node (node (lf 10256632915856606773254) (lf 109964249710664) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592303) (lf 1044920335231418382) (lf 4362592303) (lf 4362592303)) (lf 778271) (lf 3178761)) (node (node (lf 125906229469349) (lf 109962706092076) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745223) (lf 972886381565771846) (lf 57730333745223) (lf 57730333745223)) (lf 7986864231) (lf 3293511))) (node (node (node (lf 4764852231) (lf 13087703092) (lf 4764852231) (lf 4764852231)) (node (lf 92487031301390908245950482) (lf 9371765730346996776988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132506252353737) (lf 7674737325460087685134) (lf 132506252353737) (lf 132506252353737)) (lf 1080995317913796782)) (node (node (lf 10671480967) (lf 878307491996762156) (lf 10671480967) (lf 10671480967)) (node (lf 136901614297269) (lf 7527172400960118521908) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 135255500439656) (lf 136903762026697) (lf 136903762026697)) (lf 66528306077753)) (node (node (lf 1286173) (lf 139651063988310) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 747682760361295894) (lf 12819226783) (lf 12819226783)) (lf 15101305041) (lf 3473693)) (node (node (lf 127004935774343) (lf 131953073193006) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595147973) (lf 1071975468972752984) (lf 128106595147973) (lf 128106595147973)) (lf 1908841) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468488) (lf 136351656640566) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 630859) (lf 6124994647185017716744) (lf 630859) (lf 630859)) (lf 9150666052579048063144)) (node (node (lf 145140366778374) (lf 15033720928) (lf 145140366778374) (lf 145140366778374)) (node (lf 103916265447573) (lf 900814494748966956) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762089264516544363790356) (lf 130852890460196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1108019665060905138)) (node (node (lf 14161207443) (lf 918829986596020270) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 1044920334828765192) (lf 1548467) (lf 1548467)) (lf 1663131) (lf 1040507)) (node (node (lf 8191210140077751713934) (lf 98966650126366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 891803996086911014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1990891) (lf 3244337))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 12684992677) (lf 116561923440716) (lf 12684992677) (lf 12684992677)) (node (lf 14832738501) (lf 7969930263337716285448) (lf 14832738501) (lf 14832738501)) (lf 1974501)) (node (node (lf 24740957888523) (lf 783715955829489692) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424633159703) (lf 100066833121334) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 7674737355146901635140) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443416757)) (node (node (lf 810733704834072708) (lf 1116999922186387510) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094009373) (lf 1098963530625744908) (lf 4094009373) (lf 4094009373)) (lf 1810637) (lf 3162371)) (node (node (lf 1368227) (lf 13423149128) (lf 1368227) (lf 1368227)) (node (lf 126457260597442) (lf 936856485035114564) (lf 126457260597442) (lf 126457260597442)) (lf 15638241445) (lf 3408193))) (node (node (node (lf 13221601413) (lf 13087522846) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 136354475212896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223437) (lf 7305586271203111387150) (lf 6510223437) (lf 6510223437)) (lf 8523735147)) (node (node (lf 112710479093893) (lf 107213927809068) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 7822320301741961707564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 8560262136579375169606) (lf 53332287348821) (lf 53332287348821)) (lf 140204310421687)) (node (node (lf 819742003734659206) (lf 1080976073842098252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309023) (lf 10403037198) (lf 4228309023) (lf 4228309023)) (lf 17114587295) (lf 3293449)) (node (node (lf 8412490009117514285188) (lf 123156845821996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 1107994370387132486) (lf 57729796874309) (lf 57729796874309)) (lf 7986798631) (lf 3440973))) (node (node (node (lf 9597689991) (lf 12885426211) (lf 9597689991) (lf 9597689991)) (node (lf 12282388627) (lf 918820091662532636) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898653896) (lf 130851414065166) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1974385)) (node (node (lf 96217938911367) (lf 918841537910636588) (lf 96217938911367) (lf 96217938911367)) (node (lf 106115288703145) (lf 9150539935839179931724) (lf 106115288703145) (lf 106115288703145)) (lf 136354476007624) (lf 13872496542763149099064)) (node (node (lf 10478164998020038606860) (lf 94568469331996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 1044920335768289302) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 942181) (lf 3408159)) (node (node (lf 6715398561535624495238) (lf 105565196386356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668906183) (lf 14496784472) (lf 128107668906183) (lf 128107668906183)) (lf 13282160193960349040712) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (node (lf 7181033515) (lf 116561118134336) (lf 7181033515) (lf 7181033515)) (node (lf 1053954476615417994) (lf 7674593206973476683784) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 9150666052578913616040)) (node (node (lf 11342520453) (lf 16107044931) (lf 11342520453) (lf 11342520453)) (node (lf 134702322458773) (lf 810743601713020974) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771155) (lf 8781587019075087368230) (lf 134704738771155) (lf 134704738771155)) (lf 16712114419)) (node (node (lf 46731190509587) (lf 1080959579020197934) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564843) (lf 698136016963354636) (lf 1564843) (lf 1564843)) (lf 6510321741) (lf 16376365244)) (node (node (lf 1581215) (lf 112160789856286) (lf 1581215) (lf 1581215)) (node (lf 125907840344261) (lf 1071947981182058534) (lf 125907840344261) (lf 125907840344261)) (lf 1990819) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 136353133035596) (lf 4228243495) (lf 4228243495)) (node (lf 5436399631) (lf 8560262102494514708488) (lf 5436399631) (lf 5436399631)) (lf 1974445)) (node (node (lf 9887652997285959254020) (lf 918841536836894748) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107957927) (lf 1080973873006903368) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 7969930296323065118788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 66528440377431)) (node (node (lf 7822230220957683957892) (lf 954868679756505152) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058221) (lf 698140415144149006) (lf 12685058221) (lf 12685058221)) (lf 6510338135) (lf 3260675)) (node (node (lf 29140078338053) (lf 15033761888) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 1098986071620747332) (lf 1646665) (lf 1646665)) (lf 16443547845) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 11544059948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583834157) (lf 139654620758136) (lf 7583834157) (lf 7583834157)) (node (lf 7584096337) (lf 7674593210272011567118) (lf 7584096337) (lf 7584096337)) (lf 132507192090799)) (node (node (lf 2080497675) (lf 109964250382408) (lf 2080497675) (lf 2080497675)) (node (lf 1515577) (lf 9371810776238875213870) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 8560262142076933308496) (lf 66526963769431) (lf 66526963769431)) (lf 1117028513516142774)) (node (node (lf 100066162565254) (lf 116554004594755) (lf 100066162565254) (lf 100066162565254)) (node (lf 8523341855) (lf 882790749048438804) (lf 8523341855) (lf 8523341855)) (lf 12986944728738600517712) (lf 3162383)) (node (node (lf 10846928735012479320070) (lf 98967723868206) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 972891879123910736) (lf 57729259970569) (lf 57729259970569)) (lf 15638257863) (lf 3457359))) (node (node (node (lf 10134610055) (lf 13423108168) (lf 10134610055) (lf 10134610055)) (node (lf 31339638579221) (lf 774711505488019486) (lf 31339638579221) (lf 31339638579221)) (node (lf 5704933395) (lf 7674737328758622568468) (lf 5704933395) (lf 5704933395)) (lf 7584161873)) (node (node (lf 14026924173) (lf 1008900885470511148) (lf 14026924173) (lf 14026924173)) (node (lf 864792845495992488) (lf 91269867986982) (lf 864792845495992488) (lf 864792845495992488)) (lf 761931) (lf 136905775456473)) (node (node (lf 14832345237) (lf 105563585773596) (lf 14832345237) (lf 14832345237)) (node (lf 565315) (lf 747687708499165220) (lf 565315) (lf 565315)) (lf 843811) (lf 3522847)) (node (node (lf 8486322024707295297670) (lf 12080300084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 1108013062084804712) (lf 114912455598217) (lf 114912455598217)) (lf 136905372803303) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3195253) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 136352327729216) (lf 11745452171) (lf 11745452171)) (node (lf 12249052440094493458500) (lf 7674728314962298044424) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1925291)) (node (node (lf 900812293645844612) (lf 16644595832) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002839869819446395028) (lf 918829992770109486) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007239381) (lf 108863999754296) (lf 134705007239381) (lf 134705007239381)) (lf 16443662517)) (node (node (lf 10182981059645083369476) (lf 918833285130903604) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1400987) (lf 747682759690207244) (lf 1400987) (lf 1400987)) (lf 6241755165) (lf 14093884496544365527102)) (node (node (lf 1843393) (lf 131951999451166) (lf 1843393) (lf 1843393)) (node (lf 8412634141899923931268) (lf 882806692436803640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047258181) (lf 3522871))) (node (node (node (lf 4630683653) (lf 1597475) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 131955623329876) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375923727) (lf 7674584201973245181964) (lf 6375923727) (lf 6375923727)) (lf 15369609389)) (node (node (lf 11610988683) (lf 878297595452440606) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669479) (lf 139649252048982) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 8560262135479863541828) (lf 65426915254295) (lf 65426915254295)) (lf 66528440148023)) (node (node (lf 47830836371475) (lf 1144019869408149568) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548461) (lf 882790748645785614) (lf 1548461) (lf 1548461)) (lf 778327) (lf 3449251)) (node (node (lf 10773348927598900822020) (lf 95669054717996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 40136939708425) (lf 13154345028) (lf 40136939708425) (lf 40136939708425)) (lf 7449944167) (lf 3342661))) (node (node (node (lf 2617319431) (lf 11677491246) (lf 2617319431) (lf 2617319431)) (node (lf 167133284139054) (lf 1008898685977493532) (lf 167133284139054) (lf 167133284139054)) (node (lf 123709085556937) (lf 9076626824669780443150) (lf 123709085556937) (lf 123709085556937)) (lf 140203773485231)) (node (node (lf 3154370575) (lf 783720904101576748) (lf 3154370575) (lf 3154370575)) (node (lf 66524816023605) (lf 9371846805035894243374) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769417) (lf 135253889826896) (lf 66526963769417) (lf 66526963769417)) (lf 66528440393833)) (node (node (lf 1286299) (lf 1117009263874179139) (lf 1286299) (lf 1286299)) (node (lf 17114341567) (lf 1071941933398343700) (lf 17114341567) (lf 17114341567)) (lf 1585320401323098192) (lf 3277079)) (node (node (lf 96218610196615) (lf 112161863598126) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745161) (lf 1107999867945271376) (lf 57730333745161) (lf 57730333745161)) (lf 16040911015) (lf 3539285))) (node (node (node (lf 13355901063) (lf 13690830915) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 900812295054622750) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1089987672217763986) (lf 7305658333195195957270) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 16175145169)) (node (node (lf 1712269) (lf 878300895061114926) (lf 1712269) (lf 1712269)) (node (lf 1116998273120764072) (lf 698139315229851656) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1810643) (lf 136905641238713)) (node (node (lf 10551960965571011592206) (lf 10469687324) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 972867689868099620) (lf 1614019) (lf 1614019)) (lf 1925349) (lf 3309861)) (node (node (lf 101716168335497) (lf 139650057355316) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668971721) (lf 15973179502) (lf 128107668971721) (lf 128107668971721)) (lf 136905372803301) (lf 3440993))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (node (lf 828755251310133384) (lf 12214517814) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262138234951729288) (lf 7231790284410349322248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789159081)) (node (node (lf 1188989884648439812) (lf 1335382) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702591025331) (lf 7822338308443889827870) (lf 134702591025331) (lf 134702591025331)) (node (lf 51132995510293) (lf 108862657576996) (lf 51132995510293) (lf 51132995510293)) (lf 16443662515)) (node (node (lf 12013707411) (lf 900827139535339566) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 891797947497889800) (lf 417835) (lf 417835)) (lf 1826971) (lf 1121531563521802424)) (node (node (lf 14966579351) (lf 11275583518) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 11007123492) (lf 46734412161093) (lf 46734412161093)) (lf 1990887) (lf 3309863))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 131954818023496) (lf 3020251149) (lf 3020251149)) (node (lf 14027432133) (lf 7969885227341442498568) (lf 14027432133) (lf 14027432133)) (lf 1925325)) (node (node (lf 11476787339) (lf 107213659275292) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508519) (lf 1144009974139043886) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 8781695115361749106744) (lf 134705007206597) (lf 134705007206597)) (lf 136905641074869)) (node (node (lf 117108525670533) (lf 954863182198366262) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575901) (lf 972862741059141644) (lf 4362575901) (lf 4362575901)) (lf 14832804045) (lf 140204243140798)) (node (node (lf 352291) (lf 12080971828) (lf 352291) (lf 352291)) (node (lf 6912925767) (lf 1107986673805738040) (lf 6912925767) (lf 6912925767)) (lf 1908965) (lf 3522875))) (node (node (node (lf 13221568645) (lf 10603487262) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 16643981398) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879004368910) (lf 7674512145478718750734) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 8523751535)) (node (node (lf 13758603405) (lf 918841536971112478) (lf 13758603405) (lf 13758603405)) (node (lf 135801968320663) (lf 9371765739143089799212) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 8560226107782356140102) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 140204444672231)) (node (node (lf 10256777044238822162438) (lf 954875276826345539) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592287) (lf 1071941932995690510) (lf 4362592287) (lf 4362592287)) (lf 8523603999) (lf 3211529)) (node (node (lf 99517413499013) (lf 112161729380396) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 1044943975603830854) (lf 48933166964745) (lf 48933166964745)) (lf 7449927751) (lf 3539273))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 9371810766343270563868) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 8781587005880947834894) (lf 15101206729) (lf 15101206729)) (lf 1144046262788374702)) (node (node (lf 11745222791) (lf 900814494413422636) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719529) (lf 9371954895824997842998) (lf 106115288719529) (lf 106115288719529)) (node (lf 136904298930377) (lf 135255903092846) (lf 136904298930377) (lf 136904298930377)) (lf 66527500640313)) (node (node (lf 33537050976269) (lf 1144050657881211000) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325167) (lf 882790749182656534) (lf 17114325167) (lf 17114325167)) (lf 15101272273) (lf 3490077)) (node (node (lf 100617059360903) (lf 136351119769646) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 1098997066737025112) (lf 110514274869385) (lf 110514274869385)) (lf 66528037642341) (lf 3539287)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 1044936279962452104) (lf 139650191573046) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7181279307) (lf 7305586267904576503816) (lf 7181279307) (lf 7181279307)) (lf 8855486620552901755048)) (node (node (lf 145140366778372) (lf 15033172035) (lf 145140366778372) (lf 145140366778372)) (node (lf 101716973625493) (lf 918828893258481708) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 107763280150566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 918841538044854318) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 1071941932593037320) (lf 1548459) (lf 1548459)) (lf 999920077649821850) (lf 1007731)) (node (node (lf 1302685) (lf 100066161770526) (lf 1302685) (lf 1302685)) (node (lf 97926681079912863791333380) (lf 936839992360697894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925315) (lf 3309873))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 11611185293) (lf 13690912844) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 8560226073697495678984) (lf 13758931085) (lf 13758931085)) (lf 16175112397)) (node (node (lf 42333143932939) (lf 878297595318222876) (lf 42333143932939) (lf 42333143932939)) (node (lf 93694038668630720082395158) (lf 1080963977402253366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 7969885260326791331908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9150688575524852891828)) (node (node (lf 954848892909928580) (lf 1144021519950659638) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559221) (lf 1107970729880502284) (lf 12953559221) (lf 12953559221)) (lf 14832738461) (lf 3187075)) (node (node (lf 1400995) (lf 13691584588) (lf 1400995) (lf 1400995)) (node (lf 109964519030918) (lf 972885282054144068) (lf 109964519030918) (lf 109964519030918)) (lf 2007269) (lf 3440961))) (node (node (node (lf 11074183301) (lf 1376419) (lf 11074183301) (lf 11074183301)) (node (lf 4362461229) (lf 139653010145376) (lf 4362461229) (lf 4362461229)) (node (lf 7583965261) (lf 9076473702282449567758) (lf 7583965261) (lf 7583965261)) (lf 69826438324271)) (node (node (lf 7527046286980775231620) (lf 95668787241006) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076626847213796245654) (lf 1080958476085805100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 118760544075846) (lf 48934106603593) (lf 48934106603593)) (lf 140204310323383)) (node (node (lf 86871553228934) (lf 1117004870861127756) (lf 86871553228934) (lf 86871553228934)) (node (lf 8523341879) (lf 738675560972320788) (lf 8523341879) (lf 8523341879)) (lf 139653010940062) (lf 3326217)) (node (node (lf 8412526037914533249156) (lf 131952938975276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 13288128539) (lf 44535120437257) (lf 44535120437257)) (lf 6912794663) (lf 3457357))) (node (node (node (lf 10134560903) (lf 12886237248) (lf 10134560903) (lf 10134560903)) (node (lf 16308953267) (lf 8855392004271011168284) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 101165002326036) (lf 1728595) (lf 1728595)) (lf 62129856913489)) (node (node (lf 783713206178758790) (lf 954857689941966892) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 136902151184565) (lf 85221547401228) (lf 136902151184565) (lf 136902151184565)) (lf 1117015867454554312) (lf 136905775554793)) (node (node (lf 85837127663780156267462668) (lf 95667980976156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575609) (lf 1071941933532561430) (lf 12953575609) (lf 12953575609)) (lf 827459) (lf 3440927)) (node (node (lf 8486322024707362447522) (lf 109963242962996) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502125705) (lf 14496522328) (lf 119310502125705) (lf 119310502125705)) (lf 13282196222757368004680) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 12885606464) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 9076545756577952743432) (lf 1679437) (lf 1679437)) (lf 13355992209000575352874)) (node (node (lf 13490004101) (lf 16107724912) (lf 13490004101) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 819750800967778350) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530389) (lf 118758396592166) (lf 119311307530389) (lf 119311307530389)) (lf 136905641320661)) (node (node (lf 46732801122323) (lf 1080971124630487086) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564827) (lf 698139315498287116) (lf 1564827) (lf 1564827)) (lf 6510321693) (lf 2089087)) (node (node (lf 1843359) (lf 116558836432926) (lf 1843359) (lf 1843359)) (node (lf 112713432342661) (lf 1098969578946330662) (lf 112713432342661) (lf 112713432342661)) (lf 8929278100447367282850) (lf 3522869))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 3154436111) (lf 139651667968076) (lf 3154436111) (lf 3154436111)) (node (lf 7449747471) (lf 118756383326216) (lf 7449747471) (lf 7449747471)) (lf 16174915757)) (node (node (lf 9887797112474035109892) (lf 954870333855924252) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802102669491) (lf 954875282463555660) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 8560226106682844512324) (lf 48934106587207) (lf 48934106587207)) (lf 69827109511271)) (node (node (lf 954862087519248516) (lf 105558888177728) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685058205) (lf 738675560569667598) (lf 12685058205) (lf 12685058205)) (lf 794719) (lf 3293443)) (node (node (lf 55528894341157) (lf 16107503728) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 1107993270875504708) (lf 44535120453701) (lf 44535120453701)) (lf 16443547813) (lf 3195205))) (node (node (node (lf 1105927) (lf 11543273516) (lf 1105927) (lf 1105927)) (node (lf 167130062766124) (lf 783718704608559132) (lf 167130062766124) (lf 167130062766124)) (node (lf 62127843418185) (lf 8781397854696597929998) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735783)) (node (node (lf 25840603750407) (lf 112163273637964) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737953558581) (lf 7527172397661583638574) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882121) (lf 118761215164496) (lf 66526426882121) (lf 66526426882121)) (lf 1144050661371723958)) (node (node (lf 1269787) (lf 116561319477332) (lf 1269787) (lf 1269787)) (node (lf 12953575607) (lf 891797948303196180) (lf 12953575607) (lf 12953575607)) (lf 1585320401457348696) (lf 3244303)) (node (node (lf 10847144907794593103878) (lf 100067235512366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 1044949473161969744) (lf 57730333810761) (lf 57730333810761)) (lf 15638257831) (lf 3342675))) (node (node (node (lf 11208351879) (lf 13422362691) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 783718704742776862) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 7969885233938512265236) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1657386792662138960)) (node (node (lf 1171593) (lf 1080958479508570156) (lf 1171593) (lf 1171593)) (node (lf 1116998273120780468) (lf 130852286586990) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 778323) (lf 136905775456441)) (node (node (lf 8117414155484147122316) (lf 109961632350236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 828752501791981604) (lf 581699) (lf 581699)) (lf 942147) (lf 3178789)) (node (node (lf 101716168335525) (lf 123157382692916) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 15570526312) (lf 128107668906181) (lf 128107668906181)) (lf 132506789404841) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3211639) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 139650862661696) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 7969876220142187741192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943787)) (node (node (lf 1006739467) (lf 17046683683) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 954858789789138990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237781) (lf 8560226100085774745656) (lf 121510599237781) (lf 121510599237781)) (lf 134706483601589)) (node (node (lf 99516339626131) (lf 918841538447507508) (lf 99516339626131) (lf 99516339626131)) (node (lf 855787295240175770) (lf 828747552983023628) (lf 855787295240175770) (lf 855787295240175770)) (lf 15101305045) (lf 115457101795695841518534718)) (node (node (lf 123158188507292) (lf 136350046027806) (lf 123158188507292) (lf 123158188507292)) (node (lf 8412670170696942895236) (lf 891813891691561016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047258149) (lf 3277113))) (node (node (node (lf 4630814725) (lf 1335363) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 136353669906516) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449665551) (lf 101164465455116) (lf 7449665551) (lf 7449665551)) (lf 1679533)) (node (node (lf 13758472331) (lf 819744752982736926) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669463) (lf 1117024660258488432) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 118760409858116) (lf 65426781003847) (lf 65426781003847)) (lf 69826975031351)) (node (node (lf 47832446984211) (lf 918844280247222307) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548445) (lf 891797947900542990) (lf 1548445) (lf 1548445)) (lf 8523604055) (lf 3482023)) (node (node (lf 99517413531813) (lf 98967589650476) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852103) (lf 936857579513495579) (lf 48933703852103) (lf 48933703852103)) (lf 7986815079) (lf 3162439))) (node (node (node (lf 4764803079) (lf 13087653934) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 7379472334386467536924) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 101164599672846) (lf 14027432137) (lf 14027432137)) (lf 140203773452463)) (node (node (lf 9961448981879698046982) (lf 783720897659125804) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1405189058262908980) (lf 8855355985369596788782) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12691900403601495457864) (lf 127557845188696) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 66528440295513)) (node (node (lf 1302683) (lf 131948912230467) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 1098963531162615828) (lf 12819292335) (lf 12819292335)) (lf 15101321433) (lf 3375389)) (node (node (lf 127005338443943) (lf 116559910174766) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877828) (lf 13959913552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16577781959) (lf 3359063))) (node (node (node (lf 13356032135) (lf 13691805772) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 1080956280149770270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 9076626829067826954262) (lf 1744981) (lf 1744981)) (lf 132507124957392)) (node (node (lf 1712265) (lf 864786796906020910) (lf 1712265) (lf 1712265)) (node (lf 1007677) (lf 738675560167014408) (lf 1007677) (lf 1007677)) (lf 1810635) (lf 136905641107641)) (node (node (lf 10551960982613777399830) (lf 123155772080156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 1044925283906158628) (lf 1630403) (lf 1630403)) (lf 1990885) (lf 3326245)) (node (node (lf 128105521160359) (lf 105565330604086) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906121) (lf 1108019659154571380) (lf 128107668906121) (lf 128107668906121)) (lf 136904835899593) (lf 3473761))))) (node (node (node (node (node (lf 548883) (lf 3309923) (lf 548883) (lf 548883)) (node (lf 1044936279962468516) (lf 123157516910646) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262142083443769480) (lf 7305577260705321746440) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136904835670185)) (node (node (lf 1188989884648439812) (lf 704579) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702322573461) (lf 1144001175227121694) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 114360215797796) (lf 64327135043605) (lf 64327135043605)) (lf 16577880275)) (node (node (lf 14161191059) (lf 918829986595848227) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 936833943771676680) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1728715) (lf 1121531562716496056)) (node (node (lf 14966579343) (lf 94568603549726) (lf 14966579343) (lf 14966579343)) (node (lf 55531042086981) (lf 828753601303609382) (lf 55531042086981) (lf 55531042086981)) (lf 1892547) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 136352864600136) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 8560181037701221892104) (lf 114912724033677) (lf 114912724033677)) (lf 1925293)) (node (node (lf 7453250302387237781643) (lf 774708756574732316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 900818892795478068) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 127555697705016) (lf 134704470204565) (lf 134704470204565)) (lf 16443547861)) (node (node (lf 117110136348821) (lf 100061330038838) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074925) (lf 1044920335097200652) (lf 4094074925) (lf 4094074925)) (lf 1810645) (lf 140203706269886)) (node (node (lf 417827) (lf 12215189558) (lf 417827) (lf 417827)) (node (lf 5839052807) (lf 12349300792) (lf 5839052807) (lf 5839052807)) (lf 16443580645) (lf 3350935))) (node (node (node (lf 10000375941) (lf 10940039198) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 17046683734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 6124994650483552600078) (lf 1712209) (lf 1712209)) (lf 69826572574767)) (node (node (lf 13758734477) (lf 1144021518340046878) (lf 13758734477) (lf 13758734477)) (node (lf 7010591510958326464662) (lf 9371810775139363586092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 8781587036667273412678) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204444672183)) (node (node (lf 100615985488019) (lf 954875284275494988) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523358271) (lf 1098963530759962638) (lf 8523358271) (lf 8523358271)) (lf 17114603743) (lf 3227913)) (node (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 1071965573368102982) (lf 57729259986953) (lf 57729259986953)) (lf 7449927719) (lf 3375437))) (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (node (lf 12148170899) (lf 7527172387765978988572) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 114358739402766) (lf 16174948553) (lf 16174948553)) (lf 1144046262788341934)) (node (node (lf 11745353871) (lf 900827139401121836) (lf 11745353871) (lf 11745353871)) (node (lf 136902151184567) (lf 9371864829330008408128) (lf 136902151184567) (lf 136902151184567)) (lf 123159866671304) (lf 13872496543863466033208)) (node (node (lf 10478164980977407000588) (lf 86871887822876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325151) (lf 891797948437413910) (lf 17114325151) (lf 17114325151)) (lf 1013431976714764496) (lf 3522845)) (node (node (lf 127005875364007) (lf 139649654702126) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013063) (lf 1108004265991782488) (lf 119311039013063) (lf 119311039013063)) (lf 66528037642313) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 109964048269376) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 90169080578056) (lf 15772262603) (lf 15772262603)) (lf 9150634525732254580904)) (node (node (lf 11342520455) (lf 15033983072) (lf 11342520455) (lf 11342520455)) (node (lf 134702591025317) (lf 1080958479844114476) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 7674737338654227218470) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 66528305913909)) (node (node (lf 1220629) (lf 1008901984982138926) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 1098963530357309448) (lf 1548443) (lf 1548443)) (lf 1810525) (lf 1007723)) (node (node (lf 12953313437) (lf 105563719991326) (lf 12953313437) (lf 12953313437)) (node (lf 97926681115941660810297348) (lf 972868789379727398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925283) (lf 3162419))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 846771849111306380) (lf 123158993305676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117504253868195217548) (lf 8781587002582412951560) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175112365)) (node (node (lf 42333143932933) (lf 878307490923020316) (lf 42333143932933) (lf 42333143932933)) (node (lf 93696104730989123407855654) (lf 1144019869743693888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 8560181070686570725444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543)) (node (node (lf 954862087519248530) (lf 918839882200670272) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953559213) (lf 10403020812) (lf 12953559213) (lf 12953559213)) (lf 1810589) (lf 3195139)) (node (node (lf 1466531) (lf 14228455508) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 1044942876092203076) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1876165) (lf 3506497))) (node (node (node (lf 13221666949) (lf 1597608) (lf 13221666949) (lf 13221666949)) (node (lf 7583686701) (lf 136355548954736) (lf 7583686701) (lf 7583686701)) (node (lf 6510223433) (lf 8781388847497343172622) (lf 6510223433) (lf 6510223433)) (lf 8523735087)) (node (node (lf 1171471) (lf 107214062026798) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 7379508373079091216430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 130855172161606) (lf 66526426882133) (lf 66526426882133)) (lf 1144050661371822310)) (node (node (lf 100066162565266) (lf 1144026466477916236) (lf 100066162565266) (lf 100066162565266)) (node (lf 4228243487) (lf 747682760227078164) (lf 4228243487) (lf 4228243487)) (lf 1843297) (lf 3195149)) (node (node (lf 8412526040113556504708) (lf 136350985551916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 13288824902) (lf 57730333745221) (lf 57730333745221)) (lf 16040927463) (lf 3359055))) (node (node (node (lf 11208302727) (lf 12885450816) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 1080949679992782876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 7305793440084505690132) (lf 5839167571) (lf 5839167571)) (lf 7584211049)) (node (node (lf 9597722761) (lf 954857684640227372) (lf 9597722761) (lf 9597722761)) (node (lf 136901614280873) (lf 85221681618958) (lf 136901614280873) (lf 136901614280873)) (lf 778333) (lf 136905775554777)) (node (node (lf 10537312397) (lf 98966515908636) (lf 10537312397) (lf 10537312397)) (node (lf 106115624304824) (lf 1107970730551590934) (lf 106115624304824) (lf 106115624304824)) (lf 827427) (lf 3473695)) (node (node (lf 8486285992611741450374) (lf 112162266251316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311039013061) (lf 1071984265065775208) (lf 119311039013061) (lf 119311039013061)) (lf 13282196226605860044872) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 123158187999296) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 101164197019656) (lf 42336231399437) (lf 42336231399437)) (lf 1958123)) (node (node (lf 110512261111941) (lf 16644333688) (lf 110512261111941) (lf 110512261111941)) (node (lf 9002857885867424759972) (lf 864786797241565230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 130853024677926) (lf 134704470319301) (lf 134704470319301)) (lf 136905641320629)) (node (node (lf 29139004465157) (lf 1116999921649516590) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466539) (lf 698140415009931276) (lf 1466539) (lf 1466539)) (lf 6241820749) (lf 14093884496544902529118)) (node (node (lf 1581213) (lf 10603905054) (lf 1581213) (lf 1581213)) (node (lf 117111747289221) (lf 1107976778201088038) (lf 117111747289221) (lf 117111747289221)) (lf 1876069) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 14227783764) (lf 7449468967) (lf 7449468967)) (node (lf 5033746447) (lf 127552476479496) (lf 5033746447) (lf 5033746447)) (lf 1876173)) (node (node (lf 9887797121270128132100) (lf 1080971123422527516) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802505339063) (lf 1008918477992099916) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254343) (lf 8781587035567761784900) (lf 65426915254343) (lf 65426915254343)) (lf 69827109511255)) (node (node (lf 1237015) (lf 107215269314624) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 747682759824424974) (lf 1548469) (lf 1548469)) (lf 8523620447) (lf 3326211)) (node (node (lf 10773132750418740527108) (lf 16644374648) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964805) (lf 13153894427) (lf 48933166964805) (lf 48933166964805)) (lf 15369543845) (lf 3227973))) (node (node (node (lf 1006706695) (lf 13087637548) (lf 1006706695) (lf 1006706695)) (node (lf 167133283991596) (lf 900812294920405020) (lf 167133283991596) (lf 167133283991596)) (node (lf 62128917192781) (lf 9076545759876487626766) (lf 62128917192781) (lf 62128917192781)) (lf 132507192058031)) (node (node (lf 2080497671) (lf 123158389915744) (lf 2080497671) (lf 2080497671)) (node (lf 66524279136309) (lf 8265042160611307880494) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332425) (lf 127557308317776) (lf 53332287332425) (lf 53332287332425)) (lf 1144050111280365750)) (node (node (lf 237595) (lf 1080980466318344259) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 936833944576983060) (lf 12953575599) (lf 12953575599)) (lf 1585320401457348688) (lf 3195157)) (node (node (lf 10847144912192639614982) (lf 105564793733166) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 1071971070926241872) (lf 48933703852041) (lf 48933703852041)) (lf 16577847527) (lf 3391829))) (node (node (node (lf 13355835527) (lf 13423370312) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 819747501761806366) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 7969930269934786052116) (lf 16309199059) (lf 16309199059)) (lf 16175194345)) (node (node (lf 1712271) (lf 1080971124496269356) (lf 1712271) (lf 1712271)) (node (lf 1116994424628740264) (lf 1269883) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 104576584825608356753915930) (lf 136905775325369)) (node (node (lf 1302559) (lf 112160655638556) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 882795697320525860) (lf 614467) (lf 614467)) (lf 106994141370981130044981282) (lf 3195173)) (node (node (lf 92919941079177) (lf 131953475846196) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 1099009161364930670) (lf 119310502109321) (lf 119310502109321)) (lf 136904835915977) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 116561655005256) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249052440094493458444) (lf 8560172030501967134728) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1974507)) (node (node (lf 2885787659) (lf 17046986878) (lf 2885787659) (lf 2885787659)) (node (lf 9002857885867424645268) (lf 95668786610222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 8781587028970692018232) (lf 134704738771141) (lf 134704738771141)) (lf 16712114389)) (node (node (lf 117108525670547) (lf 954862082686738484) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 882790748511567884) (lf 1548349) (lf 1548349)) (lf 15101305037) (lf 140204310388959)) (node (node (lf 1335331) (lf 139648580960286) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 1044936279022436408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852564549) (lf 3359035))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 139652204838996) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054918) (lf 7969930265536739541004) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 1080992568731861164)) (node (node (lf 11610988677) (lf 864780749256523806) (lf 11610988677) (lf 11610988677)) (node (lf 100617327796375) (lf 1144046258022760560) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003799) (lf 127556503011396) (lf 65426781003799) (lf 65426781003799)) (lf 113039213253971786519593014)) (node (node (lf 47830836371463) (lf 918844288233209928) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564735) (lf 936833944174329870) (lf 1564735) (lf 1564735)) (lf 6376054815) (lf 3514795)) (node (node (lf 95119098552453) (lf 100067101294636) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874311) (lf 936857584546742342) (lf 57729796874311) (lf 57729796874311)) (lf 7047274567) (lf 3227975))) (node (node (node (lf 1543626759) (lf 12080930868) (lf 1543626759) (lf 1543626759)) (node (lf 3691421747) (lf 774704903586414620) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 7674728318260832927758) (lf 15101206733) (lf 15101206733)) (lf 1144046262788374758)) (node (node (lf 10671480971) (lf 810742501865848876) (lf 10671480971) (lf 10671480971)) (node (lf 106115288719541) (lf 7084369478396991160372) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493385) (lf 130856380121176) (lf 123709622493385) (lf 123709622493385)) (lf 66528440164409)) (node (node (lf 1269907) (lf 136347495612483) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 1107970730417373204) (lf 12819292319) (lf 12819292319)) (lf 15101321425) (lf 3391773)) (node (node (lf 100616656707719) (lf 11677646894) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614661) (lf 13959651408) (lf 114912455614661) (lf 114912455614661)) (lf 16577781927) (lf 3408215))) (node (node (node (lf 7305658333200028598407) (lf 14228414548) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337364) (lf 1116985077168799774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 118757322850326) (lf 46734814781461) (lf 46734814781461)) (lf 7986896979)) (node (node (lf 114358739894408) (lf 900815587817930787) (lf 114358739894408) (lf 114358739894408)) (node (lf 516147) (lf 747682759421771784) (lf 516147) (lf 516147)) (lf 1810587) (lf 136904835801273)) (node (node (lf 10551960982613777399822) (lf 131951865233436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 1071946881670430756) (lf 1663171) (lf 1663171)) (lf 1876163) (lf 3162407)) (node (node (lf 128104447402121) (lf 109963377180726) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769540) (lf 16375832692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108474212521) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p27541 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ac1628d3e9baf06ac15d85df03d936560d58d94875717741d547d78ff21bc641587d6811b1bc40464dd186e6166c6e84dc186ea375a341c5df05763702085c6830a1a042c23d438f86e60e3a0ebc1a303ad07ce03c81ab058a07ca70bc5990dc20ada70ac02d0111375e25c83a88fdb068c6eb47e1898613dc3f088230fd9384e2e08de09c2301dc6994df78b3616ec33785ea811b1a042d9808c9b2b177c6fb47539b2a1d4a707c07d1a6136c66d8874c9c1b368c041474b8e96095c3fa878c892b125428643af8ba60df41d983ae9adb14dc6b64e0b89ae28f2704c8270ea51dfe3bf82569c0f03b411882569bc716a46f14183830605326f1c4a11bc51e7e417879f060d37860d18de09a4f1a04367481f8b4a185c33b863e8f7f162c33144b38356349a257c4af09f612ca3aac7bf103e1d5406e439d86f60e723c3c57b0cc51dfe3c3877e8eb3209c3ac4e0186f6012c70042bd857a0be2702c5870b12009a6ecc375055637346f28dd90f851ed63da88291bf1380e1be85a500960f8c700c42d073537fe36085949bfb01742e442c38d0a0c72160c2c105860c726fdc6771be907c60d581f09bf31d14042408d894e0a44356408b8c2e18fa000c08b000202326fbc2bb03e137d630b86629be719dc2e786629bc70dec6f14df18cee198a6f7c75f0ed537b610e831c9b3f367c3da4deb806212026f4c5d31bcf0df41f583ae9bc7013c6f14de5834617340eb4d678baa359a6f1c3f5073937760d182a303ae37743bf4de1846a07526efc23101d937764138743011517261ba85c9096e0ea26edc4a1025937663fa87849baf08dc0ea448186e6167c240838e9bab01f469d4dd38d0216cc2ca4dd189060e3a6e7c5b3093e0fda6e1c2ab1b8530ee017802b187537362e484c10751372e02e8dc9901e0224167c7f50e950b361668311059d371e2d386f90c1d00e60d080389b87068c6e1414b801e002c0a54dc5801605326e1c5c100ca075a6e0c6810de21b4a40ac37d07551d6e40a875a853f01dc1d7429b853e0c2c14d4d2780fa349a6dfc3f10b5218226dec4f902a70d84392414f82a6005c0a74dbb8d8e3582081c103025536e61848726856f16fc2f642b5856e0ad418e4db786ba0b1a6dac103029936ce23c850c9b631e9c40846d58d021ab2368c6d10b0a1b526d7c1ab03e7177c0f94dad86ae34da3d2c839060e1ecc3d2479990461e626d5c6bb0d6e283223bc4770d15206e414881a9b5300642ca4da7861e0c6c1174da58356176c2ca4c9180b601746484da38cce1d0a6c8c3c11b21368604387778eee367e41487449b3b20343c5c81f0f15366e2f581d51b33199c4044787904e1e1a6c8cd911b2a021a6cbc0870f7b1ef46cac8270e85364e10a82408fb3208c3ec43f786f60fdc022839c9b230dd40d1877f0f7a075c35d83a890430fd4304473b8e7620821c6c3730719363e41387bc9b1b13fc285842e837306840dc4d8b8482198a6c4c3730b360f2c1c646838d06143201cc2750b3a00e40dd4d878b360f3c2f64d858d561c4a6c1c103025936062a583670e4d35fe2928391085d35f60ac834f01b605fa6bdc6c10e491a9e35386990b2935e638586b70e2d35de3ff88010f5d35d61ad8726898f131c6b9cd210ed935c6229864519b104d638986810b5a1652097c12f001e04d2398c1a9008616d4147820103991cbe00487310e5d0ec603d83b09adf1b0439285010d1535b62ab871b1ad720b43fb43b186fa17741d84d698b5607e43064d6783560ae40fe81f09acb19bc2dd85ee9ac716740dc4d6186c21c8a252c4a309d1125e24b84a50a19357e136831c9abb09941644d5b809e04c23cec8150f3935661bd81a900a2009a215c5af08560e626abc3e31a951d5e41487569aab2d142864d538b6e01441cd47b98fea1ee26a8c8290eed353e13882f49a9b0fa46a5c5d31a911df62418a1e8e731ce43be40a782c2029a3f3c8150fcd0eb61be83ac9a930df41d74d418bc2090a69dc37d1a811da669d87689a8f19041234441888233de39e876e8fa733dc3e94d458c2e197a6a1c1f30bb6177c3944d418bc20eba69fc5df03e134f60d581f28f9f1f3c69dc82f0fed34e6092811f004d34de10a82469a6b14942554d3386fa0ec2698c37d0bc20ec2697c1ab0bc207ca696cd0913e934ae28f845b085d1d4640f87508f2b20bc3e747418e821e52694c8290f69349e2f081f09a4b1fdc3eec82f0fb9348e3af87f88e7b1cf43e947e390021f8a690c73b0fc1347e198836e9a3b1ee43fa877a9a371e4c41187609a331ed4414880a9a2f175c32f4d15842a090a309c5d10c11184630885790c25344e2c2858b0cbd34462bc857b0cbd205e39e88169a1f1c2c2a086450e2d092e1688317049534360d681af0639342e3d5875f90561d7a684c1bd066608ba3c8c82b0f21341e1bf83810a193416267846f0919340e23784c69a030a0c67e4cff84ca33f610a8333063933ee236850c99f31aec402c25f05611dd63ba8667904e1dfa332c6650b06199a3d8c7410f611cb639688050aed33de40c883499e31c2c6784cf58f5233ce417876899e3150c0ac864506a61c6c0bf8cef906e1dc64008770905b20bc4164ced905a20bc3d4473f8e7e1d92675c45319d314d42ab4ce782ae145419281688ab7056429c834502f915662ad84ef0ab1) (q (ReplayFast.packedGroup 6 0x107a779c6a10e250e262d6808a870f0e241c38ef18e6a15da311c62f0c461652765c53d1d953bbe1a387189d9b150476648258aa21e9c4124ed18a420cec2a383610e4a1c9c3138ed0817702fc05d4eed842a0d941234eeb8a860d4c7664ee98c8e1c6a05dc0bb004d3b9e0de82049dcb099414c4ee3885e3b862d7839c9dbf1abc09b82cc9dbb0cec29087129db7102c20d4ed983a20aba76bc7990ed93b562ed81ec9da701d41234ed18bae04d23edc82d0e351d063ed874105013b3e3b387da9d9b191438d4ecb8d6e1c62764c1bd052d3b1e20584429d8b33dc22146d78bae1b5a761c4d30ab13b061a987191d7f33bc0bf4ebd8bba20523e9c7d3087d1106327871a8303150c0a083a30882060275dc71b0fa6110a75cc357048d124e249850c9d6f1af438c4eb58d721c620b6c3270a2e02c408c816c9d67039c1234eb18f9a1d8a3f1c7e3106d31ee027882a982304dc35782ca981b07641204c0b8b560722033c0db1545019663d806500d2019c605406598f630440328c0c98f7016402d805d18f53abe02d83c50b9a1ef604487bd0751392e2d18e4a9d5b015c0414eab80763aa63bb80009d4f17340ea4ea59b42392a30ec61d06393a8e03a8d18830701cc0c14107820e04aa750c02f1b423a2274fc5c10b3a19cc2f54e9d86ce152c3924e9b8a8e1c9274cc0771c3538862438e208fab1cf43ea482380ea208a74bc09d03a6037409c872e9d2b1d0c33387fe8f7f16143df4e93805a0f447214e7b8092072a2dbc5b71cf5399e2d082791ccd39a60268e689d2307e40e64e8f8d0a09ba733c1bb1cce1dea746c04d0b6a0a4c0e64e8b88962922744c59d1c9501462db8051073d3a1e3c582569d0b16fc1e3802f1ce316747384e83843e0c7230ec61d043d15ee2c5857b0d593a062ce85bb0cde39147254e7f8056015c0434e7d87c234ea73dc051073939e620a838c884f0f7c2134e77901e39d616780009ce70a340954e719b9217aa737c59b1cd9109e02584269cdb0e3c1c6851708de107c3e687d48fdb171c3f64e6b8e86020a734c2030b560a340e64e618b8e1fd213bc2771cc1399e16780829ccb1054731c5a3071939562e98e549cbb171c0158e5c9cc316840dd4d918b46364272fc2650595397611d8e5b810e39666d181d49caf1bfc1fd86109cab0fa414f4e538ba61bfc1f5860e9ca31bfc3054e4f8bc207ba726c673077e17aa725c035044e06e201dc03b04ea06ea724c0650546075a723c26506ba0b2a6cec2571b3a17ba722cd51101617aa721c483071d39060f881ef039a33fc0e54e29807638a268cc23f0bb634f2411c23f1045127668c882e88f311e4344810c892b127424a4dc180ce370271fc6930b2938f61aa836e9c7712f471cc5550f1e1fe271bc5df03dd38d613684769c6708742ca40a38c3a028c10f4e31949e134c52148298bae20a2717c1771c5b153c0ce4e2b8b9e169433b860a9c53120c1c54e2786c20c7236bcd130dad38960368db49c47176469945f19ac619cc33385f08fe7185c3f946e38b321b8c2f6482f806e20ba710c59f071d387e2cd88129a4f17443768d269c2f15a41c648098a0e10ba2f8c8090bdf17c42b485ee9c270404019809d0e5d376603883ac9ba7152c0c54dd196f21432125c35d0495373618b82d09b371cd43c24d9188320e3268ccd19189d35e6627859b0076202c694838e9443134c5104d6380c2384a6a1c5c103a9313e2cd85ea844b08941398732905f10646c4482b8b5e0e6a414cd130d9d209e2198431189d208e2ed81ee90430a840a748198b963642085cd070215204e2e08d9a900f06ac6a1442786f6109a400c3c31c2d1ffe02b8e128feb016c6f047f386f6374a3f8c0691bb11fbe1ba8dcc8fd706846b147e98a7a35e22d4c5a9104105a60ab816882f305640bc417f82b205fa0dbc1a1036d06ee0d081ba82d7055c0b5416d82ae05b20b3c15702cd0e2e1b9838a830305640c0417d82b205f20bdc15902f5074e0d181d287530dd41d441d58346075238ec70b0e391c6638587188e2f1c2c38b471b8e161c6a3d9c3cf1ba11e6e3d9879a8ee71ecc3b947678f661d9a3d0c8010f411e9e40087fe8e6f1e9c39b474d8f4e1d3239ac7f50e691f0e3fa87c28f9b20643e6479390461e4a3c7c82b0f1d1cce41587328f9320ac3e44615905e18523d1c82f0f451e5e41787968e9f20a43a74263904e098a395c8270e55185640986148aef201c2bb44f78fe613da3eac7ef09ed1e8e3f484f68f431fc427b478f8fd613da23ac7d508e90c1e3d183068e671e8418342638f1e098a004c73300111cae39580088e6b1cd400447378e6e00226f2c0691bc937f61e28dfc853f0df414f4db98a8e36e26bec5431af910ae1bd842a9ad317546b4410d82be043210fc1ad043d07be0d581ee83db06ac0f6441386fe104a0bac15b02e9073e0d481ce839b06a40e641c9835207220e5c1a9039507ae0d581ea873f0dec1cf426f835e09ba23dc38108f5062e0ae818a87370dec1cd439986f60e6269fc0791a7d359e03c8d669a5f01f46974d5386f6354a213c4270735387618b83130591361e1e78d8687cb0f946a44e1989ee0c1c70c87f09ba300ec6e84e1b8bb23522700c5af1c0133fe1ae8cfe8ecb1d941838e1990021e8a6cdc1a3046e19bc6cd4d878076361c68c8dd09a7f) (ReplayFast.packedGroup 6 0x35645eb8bab0cde3e5a740cb111eca3a24740877b1f1e0b3c3398f9117ad3d965888f650572359415b8b7b190e19cc7c98b7f0b7612745bb83e114493e4e64382b716f62c447b282b91f221d14694882f16ee0f847c5ce9901fd3d96015816102ba16fc02e8ea11ec9359658882b702c205743358d651f1600ac7c98f57057216fc02e8e851ecb321c218843316fe2cd479c80ed047e2dca15cc5e30a16141427f85091ba23a84740805b00ae01645e38b8b167a2d9c4118d19057208327afcba91d0a2dda7abc02b0bc6057c0b0815d1ab23d945d48bab086210cc5d88b3b1eae3d7a7b2c02b1eca2efc2df805d1b913d967b2882e9f373a84740805b00ae2f8c5c78f5916813e4e15b8b111aca3e2c2f18f930cf93e664d680ad12d13e5e0158f971016203c69482cf105e3da47bf8b689f2f313c7cac5b91a653e4e3358f8f06fa00ac0af81610c2e17647c88745059e34a44078b85035216c46ac8f930b2a2ee44178c4f1c4216f45ec868117b53e4e0af816103523564013804d16ae20bc5a94f91805639fc043805b00b23dfc5b18f5916653e3e1138e891d421de402b80590f16095c1188f7f1e7e2cca7c5c66b164a2c8c6e5837d1f0a2c642ce802f1f1a0b3c4078e9f163606ac7c585eb163e16ec1f08e1b16513e2e335830f09fe37dc6278b290b7216f430b81351f153e3604380591f193e166e5837d02be05840d485b11ab2009c58f8029009a2c547c28f691f1b3dfc58b4f858e8a0b3c694880f1c4237dc6278b2b165216f42e08617165a2c6c3408da49b97057c0b08b211d5216fc02e8d59163e00c46e4cdc9189d35965888d650cf219ac285850509fe14246e58ea91f0a37447408bc69f0b19ac7428b849d532c645908e8580ba3a126e5c67902be05846ac8ea9163e2ca459080311b9637da754c16102be35643358f8517622f1c2df8ea89f0b05840af8d590cd616ec7548ba9087a03dc59d4ea98056313c40782cf1cfe021c02e80f71679359633c866b16220adc2f1815f02c235945928be30b763a045bd8d59175a313c40782cf1cfe03dc5a04d658cf22b3e1f3815d0636056c18a816108d211846a48e050bc2090c0768f4114c22a6456b8ad5041207040df8acf15860ca47584b0f80d2204a372c7250cbd1b761ca8026856f2c3c58886dd17720c6c0af830f02c2356411786e51cee0ada081c04f02050ade0b0815f1ab22c642ce85ef1aca0adc3398b2916422c8c1ef8e1a8dcb1b940b0815f1ab216bc00082cf101e17bc6b2867316fe321c5d1c42501151b967548e888dbb057c0b086e50dc21b745dc8d591f163e145958ba317023a84740805b00ae2fdc5ca8b47057634627c5cb2d17063a84740805b00ae2fe45cb8f5916913e160b0815f1ab20dec5978b851d423a0402d8f88961f2c3c5884f4b9e96176c2eb8b969e972fe42ef8b92961f2c3c00080310dba166c3a282cf1a52203c1c78df7099e3d2c2df85c1179e0df47c54f4b8e86363c6c38bcf06fa0b3c4078df70e86199c3a28d291f161ffc02d81d504623d2a6c3c05d07512c3e2cd815f02b63e142f68d871016203c6948d51059e000457c8afb006e392c1c7848115fa11f4587804d052604ca7c2cf850e8a00045884f859a5217042df85bd0b763e145888f8b9bd630065ff8c011f1316b43408bfb17323e1e30b8da49f0b0df45e74f838b5e3dea7c0cd970fdd3dfe0af815d02993df62d783ef1ef710941cd4f798d3e1c4a702c15f02c238127bbc31b062a05840ae85cf0baa090c0764ab589062ad27bac5a50cf60fec3044f7387ea3dc618784ff0cf63dbe2d387129edb1a7c2564f6b87ce386a7b4c05901053d9e04e80b68b4f169c37c86089ecb1eec3a680009ec701740b0815d01da08fc58d8f618b9a3ce27afcbaf1712016c2e08f389ebb0ecc1ec8e991789001605b800501053d6e7ad8bbf07ae2f0a7adc3c1078a2f4a7acc16102ba3d5e11f80ec9eab03d41234f539aa21e227a8cb6517363d3e15c814a9e9b14e478d4f4b82c205740768b4a9e9308e412b4f478a16141427f850902c205747568f4581da35527a1c0f7048d3d067a08239046a2e4a7a0c50b0a0a13fc2848b37046e355279fc16102ba03b279ecb89046a2cea79ac15f02c23cd279dc0990c0a100a79cc16102ba03b41188e5a9e6f368c0434f35839606a42bf802691d70d141b548e982be058447488eb004d3cce33180f704813cc61bd8bb89b0b149c19b8d848c5b02c40b546218c4218b42ca4eb18896144c058816b1d623ca2797c52f1e1a1a4c79342ad86820ab41b587ad8f321eb2796c5370e16055c28a878e9e570a4c1244f298a26107a793c62b0c3e1652792c69b0d521652791c5371d6a35ac2aa4f218b0a15e43564f1f881210042e98d329d6b0d3475a4f1d9a461552065c0cb02e93c6e0bf8f198ed2155278bccb5185a0eec662408b8cf2022a61bc3cd079630da78accb918420f6465f4f138a521a7c7864f1183b20912787c61908253c3619e8712849316d40e7424584920c4c1224f0b83b20b32784c6591e053c1e70e82429e0b151c781c3650e4d3c062ef81ec9dff0d4c2a2871a8f4b16c40e5427b8e161ae412f87a50e31088e111827a9dfb033c6a34efb8d8e1c9277cc51109b2154275ac5371d693bde4168ecc860b0c14111827c9deb19646dd441f8816))) (q (q (ReplayFast.packedGroup 6 0x2a5a530c1c9062a14143938d2703920c5453083e907f60ecc33d816102be169431f858d0b1e009c4838b11061e056c0ae846500ca0dbc0ce40658052057c0ad815d03fa080c7a0819d029a0da403280870e8a1d1c6a8878b04aa2a045608b250db62c82560c22716fe2cd472e8b7295032cb45da8e4b1705298633d816102be169431f858d0b1e009c0148583120e056c30485a70dda1a8434f8a610b2e04bc0294a61920e2c440e480f714c22fe45c98b450b96242a530cb990b8e2d2c485c0570fea1e141678d4d11ba021a483c67b0b4a13fc284842507e231ec1cc863f0b063dcc7b68dbe8b2f0c3c18c85d503f2182c6058f3503e21a8402682e305310ade37d87128393185c33c8597056e072246ec8dd078a0eec5d648dd97520f445e148d9861e13fc7b747bd805e00ac58c45ed9df6197a15bc5a50116173c1878505062a13fc32f845d0c121c4c37687248393165c5d180b3164e2c2c5d7802b03922df472585a30ef60b3c15b8ea51cfe016c5a18f5917210ade1d983bb1c362f120e4cb0b056e07242dc85d90bb632445c880870e863ce437741c98c2e16c404581c90f7a17b402b8f59168517b62d8808b082a185c33c8ba3175e141418a80870e8a34a41c6859f17e21f545ac8e2917c2197c331872503b21a042f686d28fab013479547bd9722117402d8e1b010e2f143a180f70b9a1bbe33387f5168507260d4830f09fe3cd40e480130dcb3c9438945978166165c5fa46db80ba365c6fe45ed861e13fc2f4c6ef0e25165e2cb85050b9e19e430b83150dc9165e2e78679061e0c6c11785b10b2e182c0fc86790c2e173c18d83151e65165e18784ff0dda1c4a15cc6c10cbd0ade0b0815f1ab20ecc70d8b1117720eec5e740b38636057c1878161056e02cc15c84171ab208bc5d144178766386c20b83db07a60f1c3de4417960a0ee458142b981660adc1d982b9160e0efc7c58b04857305840af82b707de356405983b307b20f1c5918c3b190e2efc7448e990ef62cfc1678eac81670adc0af816101660ae46ac83ef87de0f4c1ec8baa87df2c1c1e58b02857302cc15b8b1107b60f4c1ec83c717562f4c5918bd7190e2efc33782271d121de43c58257046e39f45c6429f9ed22da2059c2b707660c6c18782b9045e2c441ed83d3078e02cc5928b19163e2c8401785af084a31ec1cc829f162a127c5898b2b00ae399a059c31b062a00ac1d5829f048e02cc5bf8e890ef60b3c7a340b3853e19bc20b80b316f60fbc5a044178cde2ddc1f78b3a816719bc14f830f063216bc7be8425009e0e6424f829d01662d3459883ef844e3a247a98f4881670c6c18a829f048e00ac2f1815b0166089c59a809d00ae08e420b80b115a20fbc04144178b2e29521f7c0b10222241c485872e816719bc01583ef0e9e35447448b35013a015c11c80b311b2237456081110e5d0fbe3c482571cfa3d021d5c02b0a16141427f85091ba22ea45e38bc3044e167474485af084a0e6433785bb0ef21dec6a8849f0f160b3c4058bc904ae3da42f486db046208dc5b38bcb03e62e2a15cc2b7162205840af8d5907a62ee214fc31b062a05840ae80ed1a820a7a041c74501050ade0af8161056e2c446e582b91ab20fbc015841707561f542df805d010e1d141678d29101e2acc07b88d71762166c1c785ed08fa159436c84e891af37dc408c43d16750eae20b8b11056e372c15c83ef02c2057c6ac8d6507562acc408874d01ee235a1d5c37d088e0c6c0ad8505062a05840ae83e70756352439485e1048603b47a0856515b62b5c56c8a8114c21c2c32283530a2a35b2559cbe31bee2eb246bc02b1cfe021c02c8f7f16651f560b0815f1ab22f1c5d487d19cee37da20bc2b71b96105c3e88e2317851f467b58bce8f7b2eb47b58ba8882f0ae40b0815f1ab22ee458882b71b960ae41f7802b0b7e017404387431b1e361c29d82cf101e199c3a28d290c8216c42238d650b360e3c1c685ed08fa145c2378415082e1ef43e887ff17d6185c5cc85db0cbe18fc36c8641088e0c6c0aa830f0a0a0c5427f871315ee1c9434087a30aca3e2435687f71a12154446b47d182aa110c57787d48f7b19040aa816102ba033c0768f39088608fc3e88af30f1d0fbe0b0815f1ab22c9458f803115662ca47b583ef164216fc02e87bc956719bc7c243ef8062111c7b58ab316410ae66e5844716220adc18d830f045e0fbc33782b9164a2c64594802f1ed62c842df805d010e1d0c6c78d8715663a0658f8ba38b5e2e8a559c05d15da0554043853b0e8a3d8c6948b13086e39ba15cc3ef0cde372c58882b715660ae402e8ea117092ace285850509fe14247ab8f6b16fe3a8402b80f71aa90fbe6e58d6516220adc2f18e8100560fbc15c8ab31eaf3e6c5bd4ab387ce2acc2cbcd3b04110fbe2df805d1d0a021c5bd82cf101e17ac62785970b322ddc5c083ef084a127c1cc4e81964a2c642ce802f1d523dac59485bb0bd636c47c64dcb96223a0459186731b963e1458c859d005e3e34167880f1f2a17aa740cb111d023d947cb8f569ecb142c27f816102be3a046ac842f0b622c446b28f650c2e18fc1108f910e8e1e2c7c98f978ce62f727c9c25701fe3e3e1188f3e9ecb2c447408f650ce605840af81a906fa009c28584ff1ab210bc6b2815b136a28c44bf81bf016227327b2c16102be) (ReplayFast.packedGroup 6 0x2a3452c88d50e8a009c694804d038a0e2c5a881191551050e02e81f904062e1c21985cd1e722ce2089c05d04b102e600087430cce1d1411382210056019405983e3014216940898143086202e45bf86170cee207c6c6816504b32dcc21985cd1e722cd20b2c37b0b9e057c18784ff02c206ac6d28027072a2a4c30440b988620dd469482210056142c0af815b0a0a13fc28481611ab210bc40f8bb1071a15a42b7859f17ee10cc3ea8d5516b63ce45c981f90171050e69482270442142c0af815b09fe05845bc8d59085e2ea440f8373071a2f1c2b7859f0fda2f245c587d503f22d5405cca59015602e2089c06501660f8c050850b02be13fc0b0805d00b62e2c5bc8d5903f210bc4d640b796fe2e847348b5a8143142c0af815b09fe05845938b0b17aa2f1401583c106ea017405080b7044e2df40d48d59085e100c5d78a67127a24fc0558027009a2d646fc80b99a521cbc089838a816f2c9c5858bd5178a028402e83c10056142c0af815b09fe058405b8b7d035235642178403175e299c564893f004e01340e28b5915c604640428d9f071502de050805d078200ac0b0815d0862021c7528bef0e8a15a43a78f6716863ce4076823f1721028602e83c10056057c0b0815d08322ebc6ac8b7d044e021c3a3878b086611347038b42813f016408080850e8a1d0c3a38d290e9e1d643c5838d071602dc05c8145028609642b5856f090a11fc08c80a1013e059429f834504c63862485c3cd12290f8e05983e317e922b6349868a87c716941f180651aae22b40fe8e531e3e352a467c8cf175a0f345e948cf87a20f5c5d548ad80ca352c1f5830f062a0dbc27f85050ace056c0ae819c890307e430543e3915a0ebc0328481160e2be445685d30b4a0df4285815f09fe14240b083e30c2e19dc46781a91ab2009c2178b03009a245c31f841915f60fac0df8b0909562ad2467c8ad07c619dc30b80650b4a142c18d830f09fe08bc467842f0c7d0f8e2408aff00ca2c1c57c88ad0636057c187831502c2090c58682370ce2242c6ac83e3045e2bf41138ac292172c1c57c850b09fe10bc581841915362b543028adc8903019445685d30b4a0df4285831b02be0c3c27f816112162c6c02d8aef15b210bc4838b1f010e1d143a18d290cce1fb459486170cee245c31f83eb045e2c940d48481004e165459581bf0d2638aa56ccaef12162c6c02d88ad02be05846ac83e315b21ef45948af3810e368c3f64aef92162c6c0328b2302be05841d983cd163e356456c87bd153a2ca2485c8ad075e242a56cc0651f152a7602d8e0d0fd9245e2d2831b02be0c3c0b086170cee18fc306822f037e06a4013490b80ca22b42e985a506fa142c18d815f061e13fc0b0890b085e245c30b86770c7e08bc0d480270b2a06fc7158a938d261c4a48bc02b06fa057c0b089110352009c026891700b6021c3a287431a52199c3f68bd717622d6c20c8e291bd22f8a48bc91102c2057c1be81a9004e01342e98b8d17122d3c20c80010e8a34a47148de7171d24460158911171a2e245b989159c9634746c849118056016c04387450e86354433387ed16fe392c5d8490b9aae22b2467c3e31f1522b61d080650166057c0b08b2716162f545c8802b00b622b45f788cf175e35645be80ff1eba3a942b48f38919f016c0158419079a021c3a287431a52199c1c685690fea07547c78b42915b016c015815f02c219c411b87ed0f061e143c582cf04ae021c11383cd16fa35645d74065816601945fa41c99e9e2daa032cb11061e0c6c032822f0cf6072418a80f7048e2b6445683fb15de35a47a08a98915b03dc18d81c9062a091c0b0815f061e01941178d59120e19ec285850509fe142446785b90baa174c2e88f41120a22b4394890b154a2a8c3228d54919f2b6407b831b03920c54123816102be0c3c032822f1ab2241c0d4867b0b4a056c27f850915e622b40f78f41119e009c0e2804d0956241402d8a551526021c54e87430232199c5ad8e611661233e7a088ce920b2e4c5c588fb887a2cda456c1c901ee2b6418d8315048e05840af830f00ca08bc0d482210cf6056c0ae81bf037a07e400080271e821d1c45688bb122a23ec482878b08ba1194194860704aa24344888917068a146c16d836b1aee33aa579c1a902be05841be83e915e52b660b0815f061e0c6c032822f1ab206a433d85a507662b6446e837d0ba62bce01381bf0c192b660e480f7061e0c6c032822f0cf60ecc6b48f41062a091c0b0815f1ab2169418c8ad915de18342e985d11c0a0b240e2836f15e62a5c54982d515292bce5ce83bb17352bbe33d830f0636019411781bf15b7381446c4ad784863cfa530c30f09fe184437c87128b932c7c5908b251bd6172459586ed1659241e0158031163d01960e4831b062a3d0c56b8f3f0392241c7a08064920f0c3c18a85d503de07f41b74065920e2c4453081c908ba117c6a68f3f15b619ec0328aef061e0c541b74aef8dfe13aa032c5a502be058446e890512022a64013820505e2184c0324adb95b623744ec4adb8cf60c3c18a836f15b3080c72b4ad794c2056c0ae845f0339298618784ff14c21c4a568cbc917ee10f45a34a6181ee2982560cb1d173a2e6c5ba805d0b463a92530c31b03920c54123867b0b4a18fc2c1830f14c207bc3058f410df62a24551836f04a6)) (q (ReplayFast.packedGroup 6 0x9c1be84331641059658c81ab0ad62c7c01e859b00822c540b28d95165a16f46278d791016203424384831aa21e2c5958b250376096c37e827106d20bea0b2c041162a2c641878319163a0a5413a8095154d04ce0028035035615ac58f81ff03f607dc5938b1d1632024c01e859b0796057c0ad8161004e0df459085bf1c9a202c6948d51071e06ec01c847d04e204cc58a40b98a16001401a84ff035615ac21782b701720c3c18d81f7045e024c1f140b9856e001401a81ab02be058405c816516462f5c5ea866f04b20df472780270462010c6438e891d0e1de212cc16517ae00145df843d01ea2cfa0b2c005006a0c6c18a81650086381412c4165800a00d415b80b90a1613fc0d5856b085e0c6c187822f07c605942f086f5812a35220b2c50b09fe10bc0b282630832025456483b507962f12131c26317510f8e0af8161004e15fc2c6867d0c7d02e611086f507c602e237ac0431e690f96593822716f90f8e1f18d3100c90f8e1d08165044e10c45bf42b7800a00d418d831503fe175412ccf5503dd02e659180b3844e321a050c259163d00d6059803480cb142c28284ff0a122c841138dd0806b02e4187831b056e08bc5ee8005062a09041f180a11e8215bc2cf8035044e1b7474487790ef61d443dc8065105e3cf2032c5af008a019404c839b082a3d9c59e80451c0a0f9236ecb43046a2e422cfcb73046a2cd22b7c6171be502861f183150636090405c830f056e08bc002815b0142162446d88ab044e02c45bc890907ca36320e2cb731ac62df2050cbdd062a0c6c12080b9000a142c0af84ff02c215ac21780a1038a009a2b5c15f02c20dec022802687c70c5418d824101722f740028b2116362c4c11a837d02be05840e28e05004e0f8c6a441c58a1613fc022842f012a024c54c8449153502e65ee80b3038a02e21cbc093004d071618a831b0166090428581c5061e0adc1178bdd000a13fc1cb856f085e044c20c856b090a089c04a8ac88ad715ac474456f862a0c6c120839702be058402280270ade02642b588e48adf23242b5c227090b10cc59a43e3813223321cbc15f02c20ed408980451c0a009c2c783971be23d0446d8227104d0e5e187831907660efc1de8ee116fa2f8424f84a1044e2fc45ac829d04f2237a1c5c31b062a2b5a0e2c0b3038909661138b76838b1634187831b056e08bc2bf850b09fe0dec217863f0cd62f7418a8241017207147a0881f04b10ade5ee80050a160c6c0af831509fe05840d48d59008610bc7028027014202cc12080b9038a3d046fa866b0cee096612c8433166d09662e6823516760ed424e8b42838b243420c811388662cea05cc433162502ce07a800481430df40028b211752106407a837d17160c6c18a8241167a08d4486406582be058446488cb004d00160328bdd1622071400280b300ca0f8c05084490172095420c8b210226059212acba900ba10c42198bb11676185c33b85cf0cc608fc7b08b888173001458881c5089a1124032841501660f8c050850b0636057c187850509fe14240b08d59045e207c0b282551ba22f1c11380b91cea1e3212ac50b0a0a13fc284816102ba0174218843316fe355411380ed010e08c43a5416582ca2c820e2c15f02c21ef46ac8906800b0014588409f861e13fc304860d056e0812002c0b300ca0f8c050850b02be141427f850902c2027c1d983c1079a3d6c5908ba91ab23744113800501722f1c0dbc6770b9e236205cc16102ba19c47a482571bbe2cf2002c02b0f121e343a782cf0009027e03280b307c6028404f80b9164105962188b288173057c0b080b91632356448384311652044e2198f63162502e602e85a506360c3c0d8802f045e021c3a28d291cc62c7c2188b290c2e19dc40f8165163610cc2e68f391625027e059806507c60284285831b061e13fc015809f0362242c11780b9085e2ea440f82628173019405c809f061e0c6c0d8822f022627141bd830f063606c4117806507c6142c0af815b02c206dc01388a711ca03fc6bf88ed179e04b40e241b7861e0c6c0d8822f005601941f1815b009e0e541cb8a5d159603fc0e28b55023200043bb81b6838b00ac0b0815d00ba10c475280870ad21d146a881b701da3ce408c8b4f16b6076468c411382be05844648a8d11962a2c36e8d8c813f019405983e30142142c18d830f0a0a13fc284809f045e374401585a508622dfc30b8677103e36340b28112813f02e4015806501660f8c050850b02be13fc0b08d59085e027c4d681f904062e2c5ce805b010e1d143a187470e9e199c3c58f670fda09520a1cbb102862cea04fc05d0a16019427f816102be356421780b9005602cc1f180a1013e021c21887450e8e1d3c3c58f67038a09560fc81a902be058405b86170cee173c40f8663037e06f41188027123a095449f82db0c0e25320e2c50b00ca13fc21780b307c602842d2816102ba2ac420080ff1eee03b411882570cd6114c30584e5156d050e4118b88813f00ac0a181c5013e141418a8431086602dc30b85cf1c561bd439286770cbd02de285831b0a0a0c5427f850902c205741218f44813f05840af8d59005616940aa85d503de07c46b3825904620a84335867704c610c405b8b6d15ea027a131c431176109662ea8d690c161bfc20041c580ba00ac0b0815f1ab22e6c0d4815b010e) (ReplayFast.packedGroup 6 0x3df446b41cd80f22ccc32081cc83eb001403c843d16e2073602a87ef03a23d2c2df85b10016006c18c850908762e9c0fa81cd051e1b8c3458f8717f11b8e00c801b061e13fc3e084b78c2e04d221dc6e3180110de2df83c702aa2bb45898b1700021d143a18d291b1e0ea46e08437087610cc5928b231efa241c7378b1e87cb16fc1e3800500aa002c18d831504820f94483802b16262c6c3ff843d08661e145948b230f86185c33c8f7d0752208c59284b716590f96040800500fe0f1c02a815d010e1d0c33383e50dca2cda1f2c3c7000a015404387430cce0c5418d824107c91b964108de487cb10cc28283151ac624145c686170cf2209a0f1c59b071904ee0ed866280cf04e4002805506360c540ae8da70f7a07ec04387450e8635446c781e306ea019c118824103ca091c03c81db07ca2df45938b4316d606847528227013a1cbc2b48a7302760ea21f2c375000a01543de80870e8638246c78da70b7e0ea41f28b3516322d8404e80dd02760504468872a87cb001402a859d1d0a16fc0aa8ea10ce62bb4589880d1d022c8a0f1cbc500ca1fac5bc4067800a019c040820903c6015409c81fb07ca1b940508e851d4219bc59446e58c2e198c33586791d0a12162428c8687cb0014040820903c601e402a87bd027207ec04387431b1e1d146a8801916fa2c9c5a18b6b1c963a9421e87ef175e16845f78bf307571fcc5f841fb9b4e001400581fb078e08ee11d83c117a907ee1d98bc516420f641e983db177e2ea45d183aa80cf369c09c8005001602040ae80ff00ce08ec0328b3d03f62a2211dc3c7078a0eec5f08f7d175d019e09c80670a16141404080ff1b4e056c27f850904760f940508dd0847729545448a9908ca1174195823a87cb001402a87bd010e1d146a883e50c92093c3f58bee87cb369c002805502ba0adc750822703f62d0a050cb35087a2dfa033c081027203fc6d38ba30cf2056c0338a5515122a8c19580650142094c1dd8a971532066c22e823b95423ac454d40679b4e057411d82b7151e29f41138067166908ee12789a082730014040807701fe0204002807d0272082418a80770636090402a800b0dba0f7c11d8b9116e62c6c1f28b8887bf0f7c7c1423b800a015411d8bef16fe2ca45d883e587a63a8211dc7bd1b4e001402a87ed0f0a0b3c043890d04762a2405083d307c904e618a800500ee0c6c03e824100f6015400580810dca082c48586dd122a04e44748b4516862cdc70f8b3a91d323a43a182cf0cce203c48b87ff1cc22fba48bcb91172637dc5c4491587be23b236ec6170bb219e43314139876623b4483890d02720f4c5c48b650ffe1e141678f68827324344838b2716d62e4436e8138921b2d0c1e98b3a92170204002890980ee03fa09cc09d027123a60438e7f01711b96002800b0b62072c0e6831500ee0c6c03e824100f60204282831902ba23a47a08a750c4e1b942ee8a9f05a21ca454a856b15491b9600c801b061e13fc37248ed884a354a474c315000a01dc18d807d0482185c2ec86630cf203fa472cb8d046a2cfa0f6c31b062a01d412381ec8fcf012447247c186360c546eb8ed31b2913762d7837b16f60f6c0d5850b02be141427f850902c2013c3c680271ba201e42df8b61097237043e087e709ba3b841cf8425080d137623e84a709ba1b845c048e58b6208b40e548c9812200d2077c0ef000922ae005803f0009229e18784ff0c7e16b4389482f82be05842c6858f004d00d607e80f90069209e33287251047175c331480d80ba00c404387450e8610ec21b8d291b1e39b46c34139827239aa3dcc23505463ab46d181d28f1b057c0b081ab00fa009a3c4c5a3007a36840dc41398346382433381d503a603742b881390e551dfe07280048ef315140bf475980ee3cfa3a8c3c11eb91d2e1f78dc917551d1e5eb87ed171904ce5e38b6d172604cc5f146f58a0a17b618a87268ad7050435e8b6e893b33d41b544879532036c53d448387c610d41f9c433178d0f8e285850509fe142459f8d5508622cf21cbc15f02b6376a15bcea9164d09d62b2819c84b308dc3bf87ec83f7036c53941658b4a1832099c4b91d5d02e60af815b005a1ef47398b14806f16bc02283f31ef5001601a80fd000900d65ee8005006a06ac2b5815f02c204cc05c81ff03ee00dc1be8396806f05945d78b7d178a106401b82270b4606e41da8d1d07190596285850509fe1424339814302ca20bc24e87bb0b7e1ce47448dd082cb2ea45bb85bf1d12167472240b9800a00d40d5856b02ca096405c8143877e0f2c5d440b984b200d405c8641000a06ac2b581d103f62ea4219814283f705840af8035035607ec01381330a1613fc002856b085e106446a41fb84b2059401a8005035615ac05c882302660c6c1878043045e07ec41787bb0e723a2459a843316f1096601a8005035602e42ed815f02c20df437a802683f7010c05080951515059601a850b09fe00140d5856b085e02e42ed81f102ca208c099831b02be0c3c0b08baf083207ec1be8027008608bc5be8227138907ee5a18433178905962ed86170a0a0c540fd4133806a02e42ed86170a0a0c5409981f102ca2c9c0fdc6770bda38aa0b2c035017204cc4118b130bb607bc11880050356057c0b08165008607ea0b2c1ab0ad62c7c1e586731626057c0b0816503f7)))) (q (q (q (ReplayFast.packedGroup 6 0x19cc30b85d91c42313c5ca85bd0b5a2e5c340859484770b3c4078e9e83f72ddc5b9859b0ce617042f54155838a02341be806702be05843c68155082a10b411d83e5010e1d143a18d290cce36245bb8b8903521ffc013807703f50f960af816100aa016c01381a916e508ee03381c502aa02341be878d047610b420a8745059e34a44078d891d3e2e220aac08d06fa1e340e2806702b60584066822102aa1fac3bd82cf0477021c02d805701e22cda0aac16102b60334116837d0f1a2dcc339805b0b82021c3a182cf0cce203c3ff8d43189e05520e2c08d06fa019c040815b02c200a4018802f005a1e3433981390b5e10b4700839f019a0f84110822d16f62d345b984a717021b842f88d9d02ab07ec118875882732ddc5a985b10fce08b40e7828d041502360338081011a05540148031005e00b409c81c5088e08ec216811381e2044a11dc15b02c203341168b77169a16bc700839f0942101a0e2c08102b6058415b83e5019a08b46438b77169a16bc1cf8f7d094e2dec26e8b81038a36644004155886e08ec054815b02c210ec02e80870e8a34a46a881e3019a1664110822d0fd605541f241e3882a078c15b459980ba021c3a186670e8a35446948617015202040ad84ff0a1205840668221045a1fac0aa8c87038a2ddc0d585db06f616bc1cf8f7d09ba1a9c256443b82b605845df842901e6033459e8221045a015c5bc80870eee1faa21bc23b086e1d14043805d00ae03c459e44378ce602a4285815b0a0a13fc28481611a52354421d84371b1210540668221045a1fac0aa8dd08877111c040850b02b6141427f850902c216bc2168e01073e0334203849f044208b43f58dd1170201742df8599010e36c472644379ebe2ea40d8826381e210cc0fd423b8c2e02fc0608049008e012c054815d04761d14043805d00b601645d48b5516f22e2c5b3859b1d563d3c5ce423b9aa208ec5a98f5f16ee19ac2ce81bb0c7e09e42d68bb284773544694859b071e11f40aa8b5516f23aac71087b303762e745e48bc304e21bf42d680010d5a18fc16786810cd6203c5e585bd189d05562cd837302aa01742df80870e860b3c6c7880f075210ec386870f15e20684396408d80ce02340d5826304762f1c2dd866f0fa2057c0b08ba906f6012c013813900aa39c211dc0a902aa056c0b0805d0b7e021c3a28743059e34a46a88d8f101e0ea421b8af50cd210ec5d8823b085a1fac11080cc887714ec2df859b1c9a10ec1c6466995ea14ec2df80a902aa012c0248bb116fe166c7318e4d0877102c73644378cde10f42188df71d0a0f9402580491ebd0f9615b815b02c207ec06680f3072f08b464342b7885210b45d542638356057c0ad8161005200c4017823b0cde04e421e81fb00ea009c1bd8f5f045a03342148431175504e6285815b0a0a13fc28481611ba204e45d4423b82b605845d8813916fd07ee0ad816116762cd409cc42d017308b406640b780b6002c0148f38811b023402d8067017204e40058029010e3a5405b41398172016c0ad8161027210a406680f3045a2d145bf802f039b3a54043413981722f1c285850509fe14245eb843301e2355205cc05b02b6058433787ed102609643c2859b04420b3c0438029019a10a4216826317550236033815b02c22e2c5c9866f1d0a2dcc1168049019a10a42188b8c80cf001400580550272019c03a8073017207340fd808d16362e2c5b18b93005616fc2188087171a1d0c1678d8f101e370448b8f7d171d0236002806700ea02e409c81cd03f601cc02a85c10476241c015802d16422c5c1f28b29162a2c3c6ee8599163a0234595423b800a015404387430cce350c11b800500aa170404387430cce075c150831500ea01cc2828bc716da04cc3f88ddd17f22e8437b87270da107ee0028055164e2e445f7802b15e50736002800b03f6073411d8bc4839b0f1c0e640b980ce03dc05c8617000a019c039807502720adc3bf8397178a2e445b587f110462fca1cbc13900ce0adc002807300aa002c21b8785059e1f0c0438907005600b45908b17162a0e5c2df8dc1164910de09c806701720adc3bf8617000a01cc03a8df5104610dc5c58b671b862f2a21bc00500ce01cc03a8055001610dc3398b8d16d21fc45ed42b78ea22f541e38bbe8173185c002806700e601d409c8055001619e421d82b701ca02e215bc66b000a019c03a81390032006c040815b0c4216542d785b10c5e100c0fd8209056e295c54580b1156110ee33c866b0bae10dc5e28b2117162d9c5df8bcb00560f6479b8dc2886f0f94015843704762e445b587f117e510de2dc83c71d0a021c3a182cf1b1e203c2f785eb189e1b642cc843716c62da440c8b6e886f16e43f78dc117062e5c5f38bb517fa377424f8ba5051e3c821f2cb27162e2c6c59683c70fe102e6002806700e601d409c805500162f3c1f2802b164e2c5c58d83c70b7e377405c8b1c87cb001409c806700ea01cc5e785850c2e0064005801b061e13fc1f2823b17222dac3f8813517e50f962c2866b0c2e001402a8505062a0f1c2df8087059e203c33485eb0e4a16643408bfe80cf04e40338bce83eb04d428283150e4907361ec8bbf07660f4c4768ba880cf019c09c800500aa002c5fa83c70b7e0f9403c84370056021c3a182cf1b1e203c0fa8b331b822d040e683e3168a) (ReplayFast.packedGroup 6 0x140258001011a23740e880490072169404080b7080219dc2e7809e811b074400080390102023403e80b702ab19dc0a5c5cf022b185c0088013017f0c3c27f81f50cbd02de0e8802900160e2c1f1805b03a2021c3a186670fda0fcc3a3407d8016001402485a50cf610a41fd807c811b002c00280490096169404083b300ce19ec214807d94c2081437f8f750b0602fc31f406780ce0eec1e68bbe80cf2ea41e08baa8003002c0028039000201f46f4805b0ba60124023804b0052004400580130b4a233c033808d169a021c3c487450e86088469486671cc61fb420a881f16b5023602588cf00b601240148e150e8a1d0c69486670fda0234749838d16f62f8c20a87890442207a046c0490ad2168c0ea8b7f04620044009830f09fe185c33b81f50cc1019e467805b16a62ddc70a8a9d1cce1d0c5d88bb30cce185c2ca8681176a172c3fa8f391675000603380008117168c755403b8b4600ea033c00b1a6100060338039001600140248047009600a45c48b4f16e6168c00087451a52390c6f48b8e80fb002c6a6406780160ebc01cc08100ce00e41d98e0100fa0f1c1ec83d307de0adc5d4808b001600a420b8bb1153a34ec5c4408b86fa056c0b0878d019a2e240798221045a170459d8b770fea00bc3ba87ea80fb00e403383b31c022ebc1e680fb17a900e60338039011a2ebc018807d1722022c5e281150b9a016c04380b70dde1d0a08ac03900fa2e4402d8067011a2ebc01880810296021c5be87450b621f9c11681cf1a52082c146828f16b238845f8408b807201f45c8805b00ce02345d7803102b60584045800b00ee052c5a1808716fa1d143a1822d1a52199c0668de1082a385a045c37d0072019c0af816101162df40d48049004d022e033807d00722e4402d808d175e00c404387451aa234a4040815b0362168c0a58209071e06ec0238b59023225a203ec03900ce02345d7815d02aa0df43c6804700922d645be85a31d5601f45cf8059039101f601c8067011a2ebc0aa837d0f1a01245be85a30342011c5ac807d00620dcc04080870f123aac3a28221173e34a46a8838d071e388472181bb082a11f45f88be104e2046408a85ad0dfa1ab42c5863f038a022c56741c580fa19f47ac823b168505560ad8161178a05545be822d009203342148bd501e206e62198b4282ab01740468baf0296011c5ac85a300ba00c40ae80871d561d143a18b9f1a5235446c7838f1c42390c0dd847d17e22f8413885ad0dfa1ab43408bf30fde07220a5c08d175e04e62d1803102b6058404387890e8a08846948e79019902360af815b02c20dec2d7804b085a38041cf80cd044208b45be802f011a2e440d5878d004e2f1402a807500f2021c5a18b6b0e8a1d0c6a88d8f037210f43f785a117de2fcc7a583aa811b00bc040805b010e1d143a18d510cce06e42b485a10fea07545f88b430462127c0798759080d00e6033808102b60584046837d029600e40148031005e00b43c682b70272033413c83968073052c046806702aa071401c83e5038a0adc1be878d1eb2012c023804916762eac5a98b7700ae021c3a28e671aa207ec5d9403980ce02340aa837d039a1e34025804700922ec43378038839b019c046814b02aa07140af8161039a356413c8c8717ae2e342ce825a839b2e240f1805b039a021a13cc5af084d07367a08278838b002c02a807d00ee07341ef808717123a5459d415582960234033831b02b60c540b08383038a0554005805500ee09040e684290dba0334110822d010e1e242cf8278839b07345c64155838a052c046806702aa0f961f38b8d00b60f921f3c31b062a1b74079824087cb17041f28f39039b073459f43e586360c5436e8f39048105560e2859b0706052c03381e31e82055402b808704f31d0c1678667101e350c48b4155966e055412dc05b1025078e04080cf02aa03cc2dd866f171a016c3a541c580ce02341be878d0092011c03e814b1cee07145a68b571bee10a45ad86171eb219e459880570f12088445341c5811a0df43c68067009239dc03e81ab029600043a28d291aa2078c71087b3038a185c7ac825b190e2f643f585ad044218fc33583e484b73dac5bd8be503f71fac2d682210115071603e83831bee2acc5eb83e71a750556285850509fe14246aa80f317ad052e0468067038a0554005804b008e01240fd867302963d6401c859b1cee37dc62785ef16fe2d6c2de86d91d562fe45d082bb1b5e08c413c87b70f761e2c39c825b03760da46a742799bee38843418bf6807305745bb8b530b3a2ec42dd85eb1016203c6a882cf00723da47a8414b8ce6012c024804706fa052c5bb8b531676167402b80870e8a0b3c6a8880f037617ac13c85bd0b762ecc5da84371761052e3398049008e004421d815d0f7634a43a6880b010e313c02b80590b7a2ccc5a482c5029510ee339843b0e8a000221dce771aa2166c1c7847d189e17bc2de86d907ca2d345af81bb04e21a3c5ae85ad0da90f9662785bd0ae637dc2cd838f06fa38841f28b7f17062e0421bc6170d0216b46d243e59aa2166c1b985e106fa0c3c27f81bb1d56046408a83e5174212dc5d243e584762d243418b468477056c0ae896700ae034c39741fb8002019c0aa8049008e012c00881c5011a0b3c40781fb04760b3c40787451a520df45c48917169e)) (q (ReplayFast.packedGroup 6 0x73c100829880ab01ac5a5802d005203f418a806f063601ac120806d00aa0574033837507720efc5d58b8d16d216bc1fb8e010346358c2508b230f02384c5ab4067811e121a014c02900022c2c07e8029178a00045858bd5006a01ac0dc402d800223245884029800200b401440398baa07f4728402d87fa2c42014c5a5000200b401485d50c1a07fc5884029836e00b418d8505062a0c641218039008e01ac0368f41011e059430885d10dfe1ca41648028808f0004588403980020014023803f00fa00e2023cadb005b000418d8505062a0c6433b8727005a17542e885f50486011c0028b1100d601b41688f410053057453a80291549011e33b867b0002011a016c6770cf600040168005008f03e401ccb05160e10c4586402d8cee0c5428287270b4a0004588806b00de3d0418a806f063601ac120806d011e183c55286f30dfe057418a831b048229d418c82c700532a542b58a9e8003057c0b080810072000402383b3011200b40d580290cf6019c1bd8e01004e01d407f40298002011c0448039005200b42ea83b311b100b601c8001008e022401483b3036e00040238089007200b4014c8dd00523d6a016c001008e022404583b30072020403d80671c02378c002805501fe01cc05c8785059e0284015802d162902e63f6874707822e2a050c29f07823da45b3409f887a2efa03dc04700720ecc2b2807b09d5022e5e383bb07820f145d88bd71efa2f8a044c039008e174c1d9881480f70c3c18a86ff06de056c0ae8274808f000401c831b02be0c540b080a10116011c1be878d07d2395412086dd1e822404013805500f603ec18a831b04823d0447f8903010e1d143a186671c1202243f68b988113142c28284ff0a122ca45c98d551d2e2db2023c0390002028404580290cf6011c5d480b9000a006c00c8055010e1d0c333808900ea2e2c3f68bc70c2e027a044c505008e13fc2858509007200040508029175202e4590808b000a015404387451aa2392c6e887490f3a1d0c333867b0b4a02245e387ed171617540fc8e9103da182c13882a105c61b6416e8b9c8173056c0b0842901e6033459e822d00ae04e45bc40a1808e2f3c05080f106fa00043c680b900b6015c59b40b9862a0df4000878d063609040b0815f017e009c0d4882f014200e470185d31be202e205fc0a10072380c1be80010f1a0c6c0ad831502c2015403d8077048202fc7a080b90fce08b410180cd082a044c01880870e8a1d0c6948667071a15a40ea8b9882272d945c48bb11736171c6ee40bf8ba637ea05cc0bf01722eac3a380311e6d02fe0ad816116fe2ec40178789010e08843a280cd1a52399205cc15b02c219c405c8221019a105405f87ed0f0a0b3c043843500622cea05fcb73171200bc3da8e62817309645b987891711028604080051212011c00280550032006c01c8081164200ac04387430cce03fc03a8b8b0fda2f1c30b8677013f173c05f4047813e011c0158b2e813f00e40008047011600bc018809f04c6321a04fc001008e00c40ad8161045a03342168113056d022e017803102b60584014890716ee10a405c404780ba000401c815b02c2011c045809f005210a407980cd044208b405087890341027e0458047074203c41f18483087a2f5a046c1f90fcd022e01c85cf0cee185c023805d0002169418d815b062a0584045808d010e1d14694866301e209046d2809f019a165c20a84291e62398c242409f808e088411680fb06f600e45c2805d07421e2412a8baa811b006c6d4408b8b9e19dc30b85910b2602fa023c0050072011c04480750b9e185c33b805d010e1d0c333866304623a9c5cc40898b9e185c33b831b062a362c00280190b4a173c00d86170b2a0c6428480891c5622b400c85a50b9e006c30b85950cee0ae2044c5cf0cee185c09d8004808f022402e80870e86199c00280390116011c03c808d0b8a2fea046c05d010e1d0c6c7850b0a0a13fc28483a9011a35545b6843309722f5c1fd8be2811b10c421e8b3f16660fec25c8b408117017404387431b1e199c002807500e6022c1d4808d08621fb45c68b6307f612e45c7408d80ba021c3a18d8f000a01d404583a900e6199c3a283a106ea142c0ad84ff172604cc5948b6d0346379472483f507f604f45d0842f12221cbc1018f98811717142e68b928113017404387430cce001401c80810076022407f807500e61d1c2188d8f0cce01740ae8b9316da17346f283a902822642044c039000a00ec02e80870e86199c00085a50cf600a407b80470baa017404387431b1e35a405087451aa234a41d0860d0c1207f4560827715a2169c37685c91502392c36d8bac808f0e844828f411d4d00ee00c801b0b4a185c33b85cf0b2a182432f8505062a35ea014c3f11f05000600580050092011c025802900720c6c18a800101121754046809f022a091c0f781fd011601740a58155034200ec05041a190222ec20aac00b000a011c5ad843d1661052e5d0843d167100ee6d0803a81172ea45aa8b7901162e7208ac00b016f03c4002409f8baa002c002804b076623747b88066811b00e404485d50cee0452044c089000200e40aa800b17162e4c1c588fa811300040058005009600e40e8805b011a237404f80b707163d0404487430cce1fb40ea85cd178d02260148088816f19ec0a5409f8016) (ReplayFast.packedGroup 6 0x9f23e1c1d906ba345212bc34704ad0ab612f82ac8c5b0d8c2c4858f0cbe18b2156c2d505591f062c8802504dd1ef619087988bd714f42f54491870a12423ddc75f0e711ee60d481ab040d1ede173836e8f67149c7bc471982321c623cec66702c91e661a3878d85b60daa3c5c7a9105a3b2a13dc6b904f501a61ba80688f0f18dc02a4249840e09241054783826e1abc320824a84f70d3416b825f02b2151409981c904f620cc067820f0f323b64120477f86ae1df6178836e8ef714ac38986250c6e38fa3bcc35505ca0dba3bbc30b05951dd60ec824a80d301a46cd81648eb3181c105475186ba076417287510ee220dc0998eff0d5e1904783475185ca0d4c2a286db02fa1d3606781370e9701b418b811484471d743b0879f0f26088a124c04304910afe15f82408e9309ac18e474784da1a5634a847687d333cc41683e9062e0f9a33cc6790a0e35fa39cc3290a3204640b4472d86820daa1f3c35307cd08ee1a5823a8e571d7c0b442b1828214fc1588ed702f91c6668d827e81030204122459f8b3e1ea2387c3471d99096e32d825a8e1b185c2ed865e8de7002c09646ef866e168a306cd830c191b9619b80131e4a1b8e14c804d052d1b8602082048b7705bc2dd40ef869a03bc3ae46dd8a8a0d4c0be46db86a61de236ac3b303411b261d78a168d5b083c6a346838c82091233dc641019e091233cc3911a6919de39186698bbe1b4a12bc2570e3518b60d681ab0485185677f83530a8a3afa306c2950b4e072a2f8c1dd048917be32087168bd71af438e459b86ae166a2e6c149028e009a2e5c34d0a8a04cc154817c8b93091c12085db03e1171619b8ef28b833434297815b0a12185c6c045bf8a56189428441238a5a0cd409145bd8fc6130a2ddc5a71cf60a521f4c54506a633cc41683e88b6b0d8477d45a7852a16d414c410b830a042a2d1c2970b620e322d0c207041a01bc69e459f905a04ca2cec32d094d166e196836e8b331cfc41b45978caa1c8a2c5c54b1a0d120e2e784828ae7342c1b5456b8d7615a6237808b8a7e022a285c5411d75142674e8d810a96175c18d44dd86660a4c116817480970e7c028804b045d131e1ab836e896f161c2c6865e894f0d6c1b744a18baa182a1f8c6af026e0fc2153cc51054e311a243c5d504190fbe1a9854507de3bfa242c3b9184510de1a9843689071744394447b88f6143223ec53f06a6044c0a083ee88eb099436382c8886f08541208d15019e190421b877888833b54780872288770834103806f1b5d10de6778efe87070d941c144298d8e3a72213c53d03c5105e1b18cfc824f14a409341f38a960d9c0f9440f8d4205821fdc4b304890e0e32e865b0705011e6c08651008d0fde2f386ea8637341c09a41f383e60c6c13143f38a82110212bc25710710fc609983ef99de05f21f4c133182205f21c5c1af07150f9e77f8efd0ef10f9610c831c838f0ccc0e386a3052d0f7e077825684cf057c1338cfc8247048c065411d823a048c01343af94960b6450343ab88de01aa0f9c1f3100e01d401d43a98af21e1a18dcea3100e01e40c54305862e0c3418d8304872f29040a08998871f0c5c1868296871b0a5c14c804d03950e2e133802687070ccc67e8d0d04d2165212cc6cd04b10c662078411043d0c166868e3306390b760de8208859f180433e42b984d20c7215bc37b06fa0ffa0bcc14102f10a7e2be85790da50a36025839e850f00740a8428388120ffc0388d3283d701bc0f54279842a0ccc0008d01045d0296052821e84ef3a744118d8084eb0a0c18e42638a960d9c3944127824e05d212dc65d0b29096636585948403138c10042578f620daa12ac53f02fd08ee0a082038a7e05f2100c391095d07fe36186c90b2907f632986570b2906061a5818083f71c2c6b641f987a21df20fac05b0f7107be1958eb083db0c9c18241e386a23ba2039c53300e507562238482839b112c79441c98a8a3b020e2c3331d9106ee26d8a2083731c3c30a41b786f211d20a5c32b029504ce2a2813282270d3408941a1807a398a0b2c0691d4d00de2d88036805b0a1c01641618a5e3c320aaceeb1ad633aa0a9c51308ae155a0a5c51b0c59050e28d836b1a1618b209ecd531c0208ba09dc12502e904e611c8efe82670d4c38c411583b236da089c53d1d6d03ce2a3815281df1514679882d02fa0a9c38c40bf8a6e155205cc5330a2a1552050c6591b01022e263817c811314e438585571ada1fdc3208cf31b5a0206067817e80fb155403dcd6b0e3101ce2658d0280db0d74606406b8816145c27b406786ca19643914065897a1e3a02ac6c51bfd011e1b3854b1b021c9432a8dfe80770d9c6e94037809208b40e740358b5a3e1a016c1051d1d00a630b85d90cbd00060008b11005201ac0774029805200b401a8071006e0e0c07e8046806f00a401a807100762f0c5a08bad006e10cc5e9403b805a00d4037808f00da01c407e83150636090401d8bbf11ca2da425c8a9e80770ecc1de83d5167a2f1401d8435178d011e0238bc3177e0f245d44047808e2eb41de8baa808f0edc1da8bd2805b00d4048808f135500a6023802900e200d2014c047006a03f44558029005a0c6c187831506320574037806b048201545c58bbf167a358c11a86730f06019c3c5814304ae16bc6e783f71c02088403284a10396))) (q (q (ReplayFast.packedGroup 6 0x65c4214b298c622ac22cec2df0b392c9e28a851311652c9628c8b238d1e3412590cd85025612c258fc7391d9e123258ec4ed15b92c2e04c8b0a96370dfc1bd852d08c22c66062842e883f113420f4b179bde1ce258ac659048d2c4e29680c502e91e2e1a3878a96230cf40ba4b0f8a5e03ec0ba4b0d85be38f2585c46708052c2629585c485331a8419b8298960f0dec1c086ab160b149c258479988ce2b3a3c5c3210f161e62158c25f05ae1aec1584b0382b614bc6834aff9a1605a255bc87d0162215a473c8b1127e02c4473417b819e05ea305c3510fb5181622988b68ac72adc2aa447586c211d22a4c2ed06dd068e6b5855082772bbc09d81a30c0a213a09dcadd00360dfc1bd83810a421524305813b15322bf4553850d0a62158c0cc88771e3e03e469588a31096222438588431106218c23781590e721d9c035887c8ac7006c290856315fb141457885668c17068c2c3857f06fa0dec304860b08ca026420045498a420dfc1c0854895f72bec21e843118a52bee649843318a92be62908af78a8e159a291c15b0a462a9a57ac0990c152bce063842e83470dec1be8aef03460ffa578c0fb00092bbe56e88768a9305742a44aed86ae364a56ecadd06f60df41d045498a92143256ec0fd15b92b9607d8d08919323241e283db07a232ba56bc3b70786307a09dc69f02751f9e2bf801315ae1f9c19681ce82770dec1c0813a95c714ac3894add86f60df45464adb879e309a2b1c37f0702158a3b4c53906961da2552caa506fa0dfc1c08adb15aa15742b083b5179e143256dcaa506fa2b6c5f583b7179d2b6e1be837f06f60e041d085638ac6157c2864aa586fa0dec552844707420dec2ae85611772341a242c3d309092b66264855495af0cbc3f34a9f865a2a7a56ac5650aba15845ee8d0695a30dfc1bd852508ba10ba567c37d06f63cea565c4d911052a96565856315492b2e1bd8cb8959314d42aa4ac3868e0daa560c895089a21f255bc8890996220a55ac89b09a62222559c88309b2226a558c44b10f92aa6225845312952a9e2a38d06954b0dec5dc855f1a0d02ce07e80f9016630fa30dc6170c36091a551c5790b0618fa02cc0591f0124b60b1819c80b7016c72d42b78c020ada0d1c0fd080901a60d180689257289c4ff82d9141d24a649689290d6e24aa550c3310e252a7e17684c6953b173c2ed82089013149440484b0857f0c5c15f4a9b8c8e07ea54cc3370a423bca54bc2d90e592a561ad872495270ccc67e83e50cc52a365468a9318510e861d08cc919620f246664a9399620f446664a8d951a30d41dd8cbc951b0edc1e28c2087430e8465e83b519a90e861d083bd15192a3e02d8086951b32e41db8cc880e301c46a64a8b899602e227ec50709fa12a2544c51d09522a1e280856695030cb44a3836e89af28ec52484d7144901ee29b807a8de7005c3794a7f832e04b240bc8170ff91e1e74e86250f0d29f61b2872294f7174c40a4a7986a63b2a3c6c3210f1929de06d8ec494eb14cc269855494e70ca40b44a6986a201f223ac2e308e905e61a5817887e70d441f94a67805e321a044c353011115ce192857294c30d4445d47db8a6e1f6c2aa4a5d983a0f2c6194a5989b6382a52bc32b02d5255619f831c928325544a184cb1281255626884d712a915ce2b9816a94ab14dc29c8533150d16ce2d9839e94431fe42ab47698ed2155a4c8c35303f50a36216828c9223232460e8911186501ee03d85568fb71f6c3fb494d8a6e3bba4a3c31106120a5a49ec34703f52476697820a824f0cd4093491787a632ca0a1c32b02852456192816a9193232465d83bb199524461dc8c2491930f1c1e98cac87170cd408e838b1191243650984cb1429242e28a85130a2229a2484c5130a22251a03ec53700f9241e0d489068d3b0304013449b8a723c640bd438d8d3a0e32249c49b0925241e0d58204920b1d7c0a549039986334c1e38c2a92030d8439448ff8b5e0e62146c5af051923ee53c8a7f05b229da3b4c76902f9237629c8f1902f90a2646e84d309b228da13ac28904e923b61328e2691d314cc2aa48e5934e26dc16c89a891bb29142658a3c91b30c5c186829c91af14e41a288d18aae1da40bf42af86820aba467c49d02fd23260ba802709f60432455ca1309b2286a453c9cf09a62722417c24d1345209e29c83451e3506ee0dd8a4509a2289a143c5330985005600a8286904316442c386d287cf20b4679821506ba0f9a40fc7391bde08ea2dfc3670b7d088e0ab811904461ce21c4c38902c11f0629386a70e251c66347871885670c741598240872f0e5c50346858f821a1240cc2e505d609ba409c2e903b23874036461d803a09ac30e45c186ce056c19e85c0902310a40a845bf82ba34342df480f84be0ac61a582b08277149c25440c98a520ce4064813a901b0cbc3db480b82ea3a3411745eb8c820d342f543e986ba0fa2403c3310f6d200612f87188fff0cc43d947f5864209fa3f9c04d045d045613581148fe30d2c1a98ae48e6708441938732822b0ba408a47b786aa1eda3c1c0cf0f050fc61ae81d906a6151408a83f105911a16342825a8f5b097c1a0872d0f5a0aba3f7c33b15251fb667a872c8fd70cec18e471986521c6439c450986ce057468686270a111f9e1ad877c8b3f1ae42cf47d183b20d7421b427d84be) (ReplayFast.packedGroup 6 0x21da0e6c5530ff21d7c44188430e72218a032c54900ca15240e68b27102e19d432085e280cb073459388170cea14dc03285568a93065c43888170cea0734320854910f923065938197165922be77f8a610e35208649e899111812066225844f127d205e0e68ab08fdb112c46241758a5e1a7c09881748ceb0164331c20d1145019638586410fee1fe441687950e361c5c1808347126224dc2058065087d17a61968b0c8bc707ec1a985a08a93144c49e44b7869a07ea0e6c63100b30dfc1bd80590992073422384b7111e1524295842f0c7a02a406285350c0a14542aa87f90ebe05ac195845311ed162e1bf837b0fd912de25b85490a3e0004553454995820732251c25311e1124e0a5887c83ef22bc471814b1261073602c84b7039a0acc0fb82e70bd2151c44741f7896e07342c6857f0c7e01640fb8523067a05842528b1283ef12dc0fb888f0887000422141f7896e0734159858b1c5a12dc02c81f70336223c17384e8856716342bf852b0c7d07de0fb80590002124a0fbc4b7032e151c2a4888e839b12dc0e68523111e0b9c02c81f709f213a419c8161094609be061817483ef2c0c0e6c4b70b1a161c46b888f05ce0acc46b819d0cc612dc1b2826f11ae223c0e68059099219041be837b103207dc20185e30ab2205c33a41f781ea0cbc10a81f690330cbc10a8365111e0b9c2c3857f0c1220641dc80f503ef03e40fb8240903300942c88d1f17ba0c7440c88d28cc716342c3866284df12dc46b888f05ce16342c3826f05670d9c331821501ce00ec1208e9d058a2082137c58d0b0e198c10a84b706ca258c012801b0b220cec18e826f1a3e206407b82b30b9109be46b89631296223c22e8b2704de033c4a0426f896e16342c3866306ca0cec10a831d0afe006c009824104de390407d822e84df0854012859100da2b94137494b91ae12dc44782e709d60162221c521154d073625b88d7111e22dc02c84c90c8216342c38663152a14d410a83650a2a154c3fb87f90c7a0cec3ca87c91296102c22180cf048207340fbc5870afe006c009800501fe08bc0fb8e40952b08541b285870afe009400d80130b22258c07b80fb04820cec18e822f1c8201b4684826e92c7006c57848d795aa016245ac9290d721aec4b1488986a61f6a434cc371e29059e08780a902cd213e2c6857f0c7d12563ed8eff109d124e1bf837b070212542498b04909f0d1c4604059896e04ec44780590a93152442140598b1a161c02c865e902314dc29c88c680b304ec44782e7102203f40c68ab5186a2c0c1bd8cbd00620df46668add004a006c38f814d19c2016463f48118276223c2c3857f06fa0dec25b82e715de100457a83fe8fdb14b458c45498a2a1fb44258539102221c443485570fee33cc198884f0ef21522434c20d116920463f6884b05ce226c106889508a60c9429c85150aae235c401825104a6033c3d8885d10ae213c54b821500da21a23f6c2e71136083444a85150b1a161c0ae858b0a56149c43e888308ae198c29a8ef903261fe440188710ebe1ec41928739152e05ac55b886319fe21a2173c2e7041a16342c387ed0cc636023f6c2e7004a006c073881100750b9e58a8a9505ce212c438886910c6222416a83210fda08ea58ac20d0b1a161c012801b06c21b1c391814d0cc6213c1748f0a952b0b9c2a7840f0339250643888d7109522d622988948a93222411d886885cf0d6c17384b1865a1522173c35b1a3e009400d814d05ce065c009812b116a2a5427c84b110962224434888310c6207c42144b186f60e0425884aa916b1abc425888910d208ec0a0876d1a4201cc3ff88829163143c593815b1a0d1f561a58569828215a22f4cd07062a0c3c2f487248c03145428888b487730df41bd86011e2e0ee437bc3c7183518061be837b19561214662420d8dee08341be837b0faa2c843008add0c622c5445883251281180659086f70a9e0df4012801b06f6139c300846708062ca42a58367102203d40c54b298a9e08343ea836903392c8637b87d512870094009837b0702149c34f8b20928325045938943127e14cc22585530ff21d7c0b5863311cd1ff63e687fc8fab0cf458187d50ded2c761d1843e8fab2c6c43e853109f2144c22587d50aad2c56300846707fd1f5601280130ff21f2420787b3026205d40e6c0a903991bde37b833d02c214bc55a86330c622c0c29887d502ea02a443e85130aaa1fe43e481cc8fab2ad42a7816f0faa12946218c891597089c42b490587662c7246ac3651629232e6bb836a914b24143fc47e78896155a2c5c15d0b151bde10683690a9e06740ae858b0c621bdc233887d1136149c2a78acb089613a466a46f790ee153c56e852709d90bc62758adc841b0bc410684670a9e13ac57745a18326212a106c87105e203f4106884e89630094009837b07020bb437e86f7025612c2178c87105e216842a784e916522ad466a4799865a0bb425345a190e21e64178c193004a006c0a682e705e2213a258c4b109f22a52178c5870c061f9c178867d0cb216823ccc871032e14d4594854f004a004c1bd83810a4e361409584ab0c6613243188b270aa61fe43af84eb0f32232c452814b11a92cc639e87fd0aa52cbe3fb8cf304752cb6289863112611dde1ad88210e45083617886030fce0832173c36105ce1b1c3bb87b69657)) (q (ReplayFast.packedGroup 6 0x223c29a818d0afe0df4012801306f60e040108d850256022425584eb109e2b4422e824501f2100c250803903b20164654402190061ec43fc875f0fee20b40028d370b0e164436780210c6207dc2f18247068e3bbc18b805905960b4c1b58227064622a20b9c527003504ee07383631a6d0196032801b004200140b9815b0a4614a4683888f041a0b9c2988ab502760aec55485590fee33cc438884b112a0d146be825302fe217442b80cf1dd904ee09d887682e701940108443033904ee0328add154a223c17384ea80cb04ec00d8065111e137c552887680cb00842a780648277008409d8065833a1534581401b83c60194233887700ca078c233801b120a05cc230888f0a6a242422381a10aa6128c15b884282e701940128013067a103c0988b0e80cb008443881e30c62019400d888f004205cc0ce81871562319c002837d199210f466c417385e2078c00d888f0c6214d448483710aaa1fdc1068021031a10c40b988210e160e1c413884a870f0df41bd8439087a2ef4655847f0f450bc60f1863110fa006c44781e306e20194010800506fa0094009844b05e204b40ce8c7918e6061c21e8c4486e3152455942f19106006c44781e30c62242429a844b0aae06340b9893d0c961fdc4168eef0b861c2c205837d06e20dec41d884b02b2209c3d180d701a610f42398471070e32aa0b9c1e30036198c44740658946078c03286310a1e0bc415b817310850bc600d888f0a6a0bc215bc32503c618c43fc875f02d618cc55b417383c6006c4478065031a2c6c15b820d0a1e128c0b98494894700844384495911e008429a84c90aaa1fdc41684311096128c24a88a28947223c29a837d06f60564413843d087231cc5e08cab1c7211fe23f888288631fb42258345104e254421a87da856f223c002837d15de0adc5598cd5199a10c466f40659606006c010819d02ba341a00dc13b0ac21574683813b0aca006c05b806483c700140f184a3027615842ae85ed154d128e44781e305ce2acc01088830a22001443888950946212c41380cf01b621741298eed10ad128e06681e383c60654451813b000a0df444a884b0c8a2b546788433199d078e01081e310e10dfe1b18eb283c7223c1bf81e311450dfe288890912b218f425141e38042158c0ce852f111e20440f180bf0aae13240d0844706fd158e44a888f031a18044518537068e158c77b87f68927209c11c87da87c7151c390437f86f60df420083e306fe155c55480f9085d078e3fb882d03c50f8e48482bb0c010bc64588ab10aad0aee22e858a844f0c9456141e3804221c444a870f114503360028d8081130084438889b05b6218a030c3610e4d008606682270336223c0c980611022155c3fb8795105a0bc401080050c7a022446388c503c622ec6d680cf07c5022606682270336223c0c980611022155c3fb8cf305e202246be82ba81130334113819b111e0184010808911450aee41689190c8a22ba030c061044f00840cd888f0a2a144c0cb863d1165018600280610a6235d2030c0cd0336223c2ab87f719e60d6c1738021065e001401e806106de0aec2d082271afa2172066c0cd0042066c447863d15510f8e3228ec6877314542ab416586aa0592178c0cd11290b3e1a88a9a85670d6c68f422786ae34520eac0c3045d00c64168030839b119c16740cd8c660086595819b111e0084066853506d211844608447039a154c3fc875f0926215a0e6c021019a119c0d040cd90ae066c4478b2b0a2a033401081cd0ff21d7c2bf837d00260dec1958a5702d2043c58381cf0926117443b80fd044e303c64283bb190507360108447033633a444740cd8336223c010884f08ba14d40cd888f032e180401084470342154c3fc875f108621dc06689050a56171443141a189922bba0b2c2df1cbd033639c8882811b0cc43be4061800a1dda01ec35b0e45008601088568063228c1f9885c804300841bf837b006214ac2174031815200c40e6819b111e0df41bd8197019a22dc28a853514ae1d7c3fc80f915b21002018c19b111e114c335802106f607540e683b3082a00141be80f901e2100c01e8cc7196e3194617824f00c600c404387450e8634a433381a102ca321c0468c92807b0dec030808d190e00f41dc8c8700ba299c043843d0e8a317c69481a0807b0df41bd8cab1846318c0d0803d00ae1ed2030c37d06f60acc6558c23191e318c01885c700c22a3c11b8e58856700141bd82f105660ee621e8c02856700c415942f1887a317a159c05d010e192457d879d0e85073643b80210a56033415981cd15ba0cc417841cd839a0ee2178c5871edd0ace01080cd01f207561bf837b056610ba0e6c19b089e223a066c6310043066c44781d51032066c2c6857f0c7e0f8c066860303aa065c1788020819b066c44781d507c615fc0cb802115ba132459380130b0e072c3078dc70ffe1bfc5408535039900860098021019a239c62043e38b1a15fc1f1863e83ab16342bf81d50c7d178e45c8951029623e20eac1d5032e004c2bf8acf0396321c01080cd159631021f1c0050cf907560cd8ab1111d027e1df83d918310196002837d03aa0f8c04f8bd680b322d449489650d7a2582002c065111e001409d855d1605001602c863100ca223c09d855d0ac2016400d8013004218cc68380cd000915262648add056e) (ReplayFast.packedGroup 6 0x75202fc05f11d504e609c86da84c3146c2b941f78d5e192a0dac35d05a106ce26588dc833f225c16c886482eb11bc11540d185c2181202fc7a919e620b42c9401f835606a400f8491052a017c17786fb041203e419e817480bf0a540cc818d003e07dc14b82f50d3a0d841ae82c70abe0a540c68847112e07dc14a818d052e124400f833d05ea1a7419f836106ba0b1c1dd82d306d61ea4679855b0a7205fc02f87af0f4e1eac3c8882d0d1a067c1ac88791626043c42f8853107a227c42c87f505023bbc38d86b10d6a034413081b50366193477843598a261f9a14bc1f710da007c24882e1052a06640c682d30d560a5c1918852852f12e41b587af0f4e225c445887f108e14e424a4295852a225c0fb84910d1a007c17782e90d3e21b442f8865107e188443f429586b2007c31682e109d607dc0ce8853110a217c3c5889f0a8e0d8439382950cb20a5a316c35909d6124400f81f7097218b4355884710ca221443f856b828215aa316c6d905e9164e36d867b1dfd16063ae814a89d707dc275886c8abf23cc126890e89230d6424884eb891e0a5c429449589b2125225cc345068222f2248c359003e0b4c0b08853108e0d1441f814310f207dc3188295852a2242247c1ab035a0d8c09543bb86420c8c46f435983ee21b2163c8bf127600c447e401f803e241c04c8872816714bc588401f920e007c0fb886d0166214a14bc24d10b102ce44b80190b12008c2c98885016606540a68847058e219436982d90d76050463e40b3912e221426a83b3035213ac445844f01650a56436825310a5007e3dc8603120e07dc0d581ad035203d414b829504820d8c4a3801f02c2067214bc0f503ee06ac0d686ed052e0eec1ac812c877707dc00f819d1d3a18b414a439b8d4a219214bc0f501f207dc0d581ad052e0d66184824105290a5e35081758022008c0ba4295852a236c47e825312250a5614a88e104a223d214ac24d049e24e20fbc35903ee0bac42641f786b206a40fb8309035e0a5414b801100461aac53f435983ee0d64423839b03ee0d6c44f439b83ee0eec0fb8355091e219419f885f0e1605641cd448f835607dc2a28831067e1dac0bf80cf067e0e7438d43bb86ae21621cec239046e31621cdc25f0e66214a0b6c76502d907de0d681af066207da095c0e70481026e28e84e10acd007e2c485810356004400c8023035e148400f84c909c21394098839d1a9204ac439885f110a11bc0cc8565032a20fc0a68847023208ac40f839b0d1a219404d871305d2199a1cdc39b077631cc1e68c6e87770eec1e08c708737301c60283b5181104ae00f84e110fd007e0cc885f0022008c095871f073620fc43f84910a42006457e8519023216240cd873910da1d743b0834519e620b43ec801f0ace2be4298889f02fa05fc4428d33097212ec63984350e39007e290858f003e157c353845f08ca1a34209887910e614341c2846d091d124628c81190a42162400c819b0e7221b43ae8761068a33cc3ec84910ace31dc298817f1a6610cc63a44918d4e117c232868d10f21244439439b8a421a7c2568a870dfe0e6a38fc195108d1b3e22d8566873714842c080110d3e12b436784af0a020e6c23185668dff1a7c21284ae8d9f163c2c087b3067618fa353c58f0b023b74234845f0c7d1a9642f82d510d904b60088023035e06a414b82950d4a04b234ec15b067a3432163c5890356164c0d782c7059a0d8436746758a8e3c22333c309058d198e36286c1070d192e16a880e8c4709646b0462185aa2002307c44d1d8d18160ec8d5c8c03153c2298e8b146117b612384430481178e56b8c188b9b0b9c25185cf07fd171e0a082d70d760d2c402456b899e15aa24ec49d02f9170e28787248b4314cc24a40cb867a14bc09280ca8aa7132c23785530b2b1f5c2464089842a02222c8c2151a6e02261208089045d16361928aff044d162e3fe841a8b0f0cdc389457f99e635f22b1c5470a421c9428787268ac329dc6be422b8a32046458f4229845208ac18e41038a3a2a242b38501020612b22a4c5d10d120b9a294c71309f213fc3928d0d00a9148e3f786390c4e0b9a287c5d70c2e04d2255c6c701e50eb603b83ac8947185c2ec82e689431ecc18583091ade1c8c32a8386892b14442aa447f8c0619f2239c6d311da1b3a002c0050f0d0e2e002838a88e300143e0411d800a0472233c0050b991186002877a84b7001412d4383800a0e0a182c0050609011e002804684b3001412c4055800a0152221c0051f0d00d60028034887b001431141fd800a07f20ffc00503fd10c60028f2e870f00147934381800a18821bec0051e490dee0028d388177001405d4371800a3b42178c0050d4d04d6002813485cf00142ca4027800a009a165c82d07e50aee3d882b785aa1cb202dc02b00b5083610a835d03ef000418e41e3800233fa0d0c71f0d9d062618b830d0529061e00280bd0d3906164d48173936e0b6c4d240cd921a285a044c0050b623e1a032c00f1b8901664f98a8b13e900e61a288dc80630fcc6778d7c804b0b4c1f44021864a2a5a00dc6b71ddd004e28a80bf1aee089a002c065031a006c4a18065032a223c0668535031a2ad400987f7000a00c2009c5590aaa145459386310c090016002806502e605746838189030e34dc00d8195019a161c2c886cf030a))))) (q (q (q (ReplayFast.packedGroup 6 0x226419e81e3111a1ecc241451d83c62234299837906ea1704424851d06c219ec433451d83c6223439186410b7a078c44684530896147444945bd86ea0ddc598843e8a7b0dcc1bc837717762edc71c451984a623ba27bc54b0359130e37e87128907078c1b9837906ea0ddc71c8bb717d22f341f084e6888b0de41ba82871a4a168220dc41b060216f220dc70b06f20dd41bb853d0d6e1f820f1c19b03c50f7677f84350db5078e0f1886e83eb120c30441e38a3221d40ca88490cee078c0fa84d5110d078e0fa841b11260c941a283dd0f8a1ec40f143dd86e60dd42f3845107b9106e20d88a10cea221c2a1837906ea0ddc42d8d7d01b61dbc3b6873d1a42111426186410d5e0f8a20dc34503ea106c44341e3952e094c1b582db04a2219c42a886103c6216a0fac89903ea21ec28f845f0d4e132457b84f711411a9e1bc8375032a212427b88a10956219c44386a58a7e19ea262cd73098913de27b889303ea1476318887a89ef146443a845109ed12ee25d813289ef15041ba83770d49107628e85670a021a7c5448c7b0959106e26a85bc83eb19dc0fa86330a32215443a851b06e60ddc058814b0ec61f34224841c83eb07d444943b78d9e22620fac1f502c619da0fac51903ea21d218ac9210b8a257a0fac4550dca150c42086e50a3610540fa815906e60de41bb841b0aca2f7a0fac87b0cee07d437f85430d6107d628d832515f2111c1a283150a8607d218ac37306ee0b4c47586a70f5507d657c80f701fa0c5428c837300060dd41db8bbb196232646108c611baa13dc0fa8c8c862b0c54187856288371e8c3e3841a8dff1c2c45046b18a3605641bc83770f421e8c41b87c70d623bfc45046fb86ca158a376c64504ad1b960ca88488a33065428c46cf868e16f4443422b8d1e08aa2dec37906ea14f435b85bd1d9519e60878581815219e228cc8490a3216042328af88d6b0cf42b145819142066c2c0887b0c7a18c4449886f04a62152353c7c90835160635385450e1605641bc83770cee224c28d86330f46160442a46b186e60ddc338841a8d4f15141ba83770d4d1a96352870e8d4f113477586a58c8a1f4a27bc15906f20ddc27b877302f91a7628f86ce8d0b0de41ba867b828213143f287730475022e35d834b0282022a33bc199108113be27787e314f1146626484e509be221c44c88810972219c29f837906ea1a1426187df1a4219dc419851910820cf433d8a7911411a1635786b701e6228233dc3610ac519de1bc85210de20dcc244868d0d1e161c43046678ed635f20b7c16f0fe604c2331c2651dca0a741708e7a80bf0d740ec824300be0c5c16983f0827333cc4168138887b019c36286c1087913be27884ef0d6e130a330c62505cd193616c82d713d5125e4fc82d514350ede2908af90c9a20ac00683b70e260cec5d18db8876f151c787849680e30f3c1db83d1194e326c0388c168c9b109447f41ad86b60cc429581ac8c5b32541558c7e8c470d9468a40e981ce091200cc01901d1162600c858889430064250455f8032157a0d6c0190359083600c820c8c3b006431144a38032128a2e6c0190b99143e00c850e8a47006429145638032158a0c3c019030d001600c8004871700641c54471803211c208ec0190239119e00c846688c30064230425b8032096a023c019008d096600c82588637006418d40558032015221ec019087907f600c81fc83ff00640ff4431803210c21c3c019070d0e0600c838086fb00641be437b80320dea05dc01901750dc600c837085e300641784135803204d2173c01905cd009e00c80268c0b08a40e542c385861c4a2e1c30b0e221a2a2ddc9fd003f26fc12689d48033213400f822100310f4e78a886919ae0f4c6184591905a33cc2a2817d1dbe04ca08ac3630fd503ae30b867c81d303ac074802708ce0452021c6030416010c103458f8bb608fc6fa448d8a32046424645898a4e1a7c315861f0e261c0418585f308ee0b9a2b5c40b09ed003e007800b02a1157e1ae82150482079419d855f0176057c3a4455f86760d7410a80011abe16422a4c2db0259142608c858c8943198c34f84a08503144c14089ac89d70d7418b826d0bd90a0631e8369050106ae1b481aa873b0c841ce44b9869615aa00dc5370035124608c8b24882f057420b4485878a2b5a1e5c3cb09090afe18882be835f06bc2a44305865e131a145c313060905c61458171025d088e1958222891f057c30e43bb835e1a121cec2d50f590e6e19c880a86db0cd42dd42c786ca19da156c3210559004600886e4852f0cec28442818c6206aa106c33106b606b62e18d74835726d40d4c9a9029b094c4d0412d91961552011c57f0fed0066429858f0b1206ac0d681af03520064011832f045e000409686330fd619841b6814d01e2067e1ce8c6b046a325a0a6c32f035a06a411780f9120e2332096c1ad035e0d6c18e40238032214c436863310b2094444840198032214c0d581ad035221b4197828115d9006642981ad0352075441f81ab064a0064011834500be06b40d781a9067618f411780a90002098418e8365129d008e24781ad035e06a419d863d045e230c054851b000225542b9401985a606a40d681d5091e0da40d58019004606bc096839b029a36da096c2d3035e0ccc106812d033d0a561b2831c850303c411741d58672) (q (ReplayFast.packedGroup 6 0x26ec0a5896c8e6709344e8472f84a22942396c9db04a228c2394c323152d1b061288a4e8c8f09444bf416d8656055c12f816c8ae3068c1f941cf8aa219242b8404d823a02ca024c1cf009a0124059403f807e1b02167c513059d182e323860a872b16943044097812e0e54201472786aa357a38fcf2315591c6e289851115d50fb61f583ed12391bde10586f704090ffe1ff84070b6701142d94711837a0e3c68447058b6208ba1e7c3db079e306a37fc0db0dc90b3e22b82ce8047008c67542998d420a643718d828dfb0d1c1a08a8289eb13d424a46f78b56182208ac21502290a5610a82948dd30d143c646e58a72234224bc6e5092e27f2372c49714160b6c4f443df868e1fdc1ef8802892f193424b46df8c7618a417345fd9e2e0f2c37b8caa880b283416a89fa8083356c02084048bef17dc2fe82e68d9f14442898a2a820b041405946c1808202ca35fc00d026202ca15bc321056d1ac62888513150917be35785ef04891a9e12c8066802f005c00581308d23015432a803c8d17033c30d45919d6a28120b7c1e10b2104160ad821502de04143f5401d803a04147414685851229020dac1e7036919a622d839109be1002307ca4505b627ca2e5c24f1391042608482408b6b019c36286c1070d16be31c80548b17015453e457784d6009a2bac6391b0215b474e45718f9e183a0a2c6390a461fbc12d86c514f9000e0a2875b000515b6360825a8a7b0cf420787b30261147628a851314d5146631c862705cd0aee4018321057513be5558ab90d722aea160c2c10d1219a2257c32902d5122e244848a80a70e5402944ad8c061c0a004c54104ad000e0018008893f000c39b448b800615da244c0030e69118e001872e888b118c22244838bce1ba2239c51f08b611162728af688570ba43a543e1857211ca1dbce311e990de62e8867c86eb150c1ba43778c062a640ec82e9040e010c31581ce83db0c8c3e387cb0f3e1e4c0f643758c92036c6be8cf70c1d0dce10a87c300da1904067860e8213042403c415185f60b3203cc07902a10c562eb8df485fb1eec3fc42878896193c49e41e388a6063e322893c82370d4c385815919e620b42e5879e81df1a8454040e384ca0b841f84077914a054a003c2eb0b35001628d835304c203bc48a400380061474002889880070edc29a80070006063c1db851502ae0de41ba83771c72360474e8bd10bae01da002c007000a046c1db828705fa1abc0f180e312660f8449a41e3876e24941f0892681c7063c19282fd0d5e001407183b70e5a0b5418a83e1123e078c27d895683c700141db82fd0d5e063c19280e30e5a0b5418a83e10a320edc17e86af062a0f840f1800506e618f44a243e1899611121b9c58b076d0c560f186d9076e248418a84fb0a5625742c5894885fb3a7400142878852000a002c3b7110e14cc25080050b16224a002c0e30006046c3d98429000a361418f8923125e0adc48d40e38f561d7c0c783b705fa1ebc3d380e309920a1a17ec7af0f4e0edc0c784ef050f02e44434003800621220f1c535076d046e00181931091001e2da88a080070edc001800709dd038e34f8527031e0edc28a87b306120c7c0b4810f095e12b42d785010e4a1c9c30b80548007000c003c48b02ee22640c7816303c61ffc0ce4003831e0edc28a80e305fa14e42aa87f90ebe05a437887f70fba122c2da857506f215c41ba83e10d0a0a1c35f881d0eae206c00187391101000e0c783b70a2a15d41b9800700060de42b6811b0d2212221f0c18f076e14541ba848312be171429e8bd117da0f84215448b831e0edc28a86d9093e122c07181e309d22fb224fc177031e0edc28a816303c61474071849f0339147628e83b6893f149c1b98aa11776127c5f645b5831e0edc28a837906ee1c2c0ab85371c7213bc34587ff0b691a2e0c783b70a2a0de41bb8f2d0ff2226453a88868b6b21bc1db8537031e14541bc83771e5a1fe42ab870b02ae38e426487ab10620c941a3894d06d61c6c35782d30dbe19c444c88930e0a1c1c34985f3070d0ec6198847080ef34cc1d88077007509b636385b50a0209b43538dba84db09b4456448392a6120c49044fb8b8a0cdc35084fb09f218ac30f852900aa0c4434587210d4f19541c34483876e063c39c81190ec21f64241467b8436119a33bc2df0b3518665518df48b8f09b412d44778a4e1c4c18586370c4a096430e847704b514fe19281410a7e12722dec3610d961ca22b9c51b01620d142b9431b8e4e1bd4184831b0c321432137c33904dd063e1db8841031e16f4277404f809e0a3405945bd9e2616f22c5c37306ee144c22b858b02a513f61c8845d09fa10ba2dec18f11321476269888689df220426588868917122c4af84d912a5122e26984cb12b5120e1b983790a22122a027c04f1dc1063e0c7888688370d0409643b783c62232071c37906ee056429c8e3881bf038c06f8026831f078c446884108361444440818f1e2622620c7c1e3111a106c28888810a2621ec31b837306ea05846c286250d322184173818f109213bc45083b70d76219c30e85d9199a127c65843b783c622341bc8375050e1f943cd85c710ce1b3430e85d919a1063e36c85c111420edc0c7886e8837078c446837506f2106c35782871a421fec474441b88361474450441b83c62234299870b0836) (ReplayFast.packedGroup 6 0x12c290852306761ecc54c813d00e2139402d8099023501c619d87b300e1060e4b98a13023227aa038c07108aa32e41c289dd04a2284a09ec66501ee03f42328565023617e40388a8d0bba1784383819f05a6060a038ca0f04a22762025c5210fde148c19d87b31532189c38985ad042a012c0fc80710b5a13942fb805b0b9a0ffc07a85e1048901c610a852306761ecc389868d044203d407c855f045e04f439883fb070a01c450989f105aa280a110c33b0f66148c389868d044208b437c83d3135508b64d583a10ba60f4a110c5f903ba0f4c10582e9027907e619d85210e261a342b2846501fa03dc2af813d151a06fe2ec8dd5048904f64ff8a0f143e25d431089ec80530cfc014405b8812174c20040298052016c09e81950d12275c4f289e713a61e2c4ef418393ae25b44f389d313ba146c284415193ae12b44f2413d86761484313871306fa04f4170811a827b046c0de81e11dce081c07c85d11c3a342208dc6911345016e19d8521000208541ae8cff0abe0b0c3f580e101ca03c428c826b045e079c0138183048606fc28781508053065419d85210e2600a4344805b041e046a076c0ff001603b208dc9d7131225b44f289e713aa0c94010811b0f51016e4eb86fd0cf500a619d8231042a00a424b82f500b604f4232844d1941016e17a84970676189c64c80710aca119407e805b0b7211c409781f880e33264110829301e203e411686be80b70bd424b856508ca03f407d8ca3182e30f4038805b13da28a45078a2713fe1ae41ce4029842a0cec29086270e2616b46c2837d00961a9c10a822100520fec20c80f101f208b435f88e503ba3b9a35fcca118ba305c640845500ae1e2220ccd0911ca0a4a1fdccb90ce219cc66085cf197d0a4e64c8c3d08323282014c2150aca119407e80f701f608bc684829303f224ac546802907f507e664c8ca3182e07e463646a7842a0be41478d0903ba03c407c8a9d04890cfe0cc833b0a421c4c34682970df60dc419f8a990f661a244eb896d13aa274c31089dc867f148414b833b0e26158c19f83130df60dc4344867a8d2309444d4468984a20dd44c7467b8d1a275c4b689e513aa0c9401082d90f5609843c880a9045e06c413e89d31a12268a328c19712f9180e0ca8eeb130d17ee6be89e28b4f094c4e2452984a2276a256c2db13a5122e0cc897e8673056c19c829488eb06544cd40a38c5618cc297861f067a056c1b0846706be028a21dc5fb05de070c21d40159d3a005436944678c3e1dbc21ec5790caa18721d3c3a5074e122a131c6c704c611d42ed826502ba0d84549403d84b600f200acd810ca2028474e836702ba1a24319831d043e029400a40a38c3a19542478471070e357c05186bf043d09262e887c481d70acc198861f1e1216d432c806709f20bdc09a85f50f860afa01ac60305d219f4075862b03fe1c0c349803504910fb619b86a105c60994315861f0b4607fc25640ef89c61fca028c8070ffe2a7c35082ed01de1e7402886030e12139c1f68b0a86bf187c31586a6865f169c12c426786ce042401d407986ce057410a826701ce33fc01d807904810b7e31780468583196409d4015802a00ea032c32d029e019413282df0ef2183210bc52f154216b4348843083bf0ccc35086390c4e14a20e2c44b0dfd04a610a832f06b6196431186f50e4610f41608294824309941b082e10389037e094812108ce037c01d41c5838a0df436681e11ab9071e06182e1037a34240c48217023a023c0ef8ee682cf09941af815d0fd6085c19983e5038d010e177816680330ba40ec8043003201b433d874a8bdf1a842d144bd83b217bc409429b83ca023c1024167837a1c440b3829a838f0b8c35081c70dc607fc2338e5e86031c2c20586451a1e3b3421f84bd06021e3a3fec09101fd1fd626485888fe71624315861f03fd0fbe32283ee8fdb25ac01089be8fcf25cc0f789c08fcb094c4c34729949e27343948a088fc3094c4b947df9432293c504802112fd1f4e4e7814b13011f3e16983e9137d1f2e12983df141117c64e6814b12fd0b262a787c703390afe32b85f082f7076478582c9026e05ec15f41d5842a07523e3c4310cae17cc0f387c5848a1f0e07b867c824b049408f87c181c20394013475983b23734036410585d2076404c87588193032408245778a5e2a8c3b74105867a0d740ad80c319fe0412064c35d02b608542af87eb0192038407285768f770e1476d466382b60cf41ae8265063a086c6f681e703ca0df4026811d0c56198a3dcc1e506f51ed6067855e8eb70b8c72342798eb6299205dc2670c72000413c82b9017603942f647178a6e068c38b47ad8ffe242a227c64f089e07ea1acc5351a460d623d0c64513c51e7619886a10c6612c417683110b45135e2a784d68f37298c0a58ac48f270d444c447878a6a0d6229fca59144e136450f4525869614fa27ec52509f918162d886048aa714cc2a946918b061a42077c2ed01dd168626585a08343175c0d046fd868a1bf23bec21500d903461ae80d08aa714442a945cd8c2e173224ec34509391dee31989d08eef04e43fb47738a2a0c94096476f866e0df4389476d889628423b2c983029627423adc14b158d049e0618126850f144c1434757849a261a3a4c25113351bfe1a786fe8e8b09443a1c24d13991cde12689c48e6b))) (q (q (ReplayFast.packedGroup 6 0x1d7439f8cf3105a02bc50380eb0fe2097c526870b0a8a1b6c35c8307019e1ab438e40d581aa26640c9802c81ab272c4f08211005a28bc0148159069e035407189f5065a0bb40cb85e9094e25f45038a4d02960cac38585450eba33cc416879f0dba1b6c15482390e39038e1a782110ffe02bc51c8a0701c62934385816d0ca1038e3ff8a39042e290440f897c81ab292c01680d513ea361451c85e90112281a06ac0af140e0ac452040af86621de44d9402d805218cc016403d8c5e0ccc15c81fd027500b60578a07007a00b450b8a2f0052272c06a80a1149a038c4fa870b081e36144be8a3902ae052c3b3854100d611bc52040e384be0284526870b06460d040c6897d02ae052c3ae882d0f3e083c1bf85eb148103564e580af005a28bc4cc80d5149a038c4fa840f039a25f2071c0af140e097c50b82d51396266406a8a4d0e1605641a0803d005a28bc01481ed01c625f20f6c999039b052c3ae8cf3072e1b72071c43102c23c4c2f986570d1a28e433e81cd03da145c22387bb1445035601e802d0b6a00a2057c03d005a00a40578019136502be014802d007a3bd45268999015e1f444d940af9396266401e802d145e00a477a8a4d0f8e25f40a5875d19e61b7436d8137019e10ac4d9403d93c200a450b8633049a272a016c029145e18cc50b89cb005a00f40508a4d068e292c0c6897d1482052c2cc8eca807b292c4cc803d00d3281c0fc8a40807b2664016835f149a00f44fa80e3136500f650b8a4b0f162902016c02d0c66272a001c51b06860b6c3c587bd04c216343d480af015a33cc4168002805b285c12689e0805300a4517802d007a1ffc51c806913c20d5c0cb8193100e12c44be8999140e27d440f8a4080d3064c5248375133100f60168193005200b4517899900d225f45258a4906ea27841ab80d5139600f45268cf1086e033c3868dac807b290401e8a0703f30ac425c89f51b0a28e201ec305042a0cc42af80e5016e03c415a87270e0a00f2044c4b9148101a60cb802d8052285c5178a4903f20cec0168069031a25f428d840b089a088452683470111088674e8d810aea1b146fa41d582121faa034ca171332067429780c306ea27840a2821501922934503870f10721ec44d982b71a5900b60fc8029142e28bc524802d031a25f4192840b089a01a452683470a82191412889b30a16095c4f080cf0efa0eba034c02903f200b40c6897d02ba285c525833b1d3a360414b85d70a4e28e403489f505b61c6412e82951be901a66c08e9d02ba18e41c18314805b00a45248a1703f228bc4cc819d0a5e09bc0b080c306ea278410a80c903aa0e6c01684dd067227d4526832100d107e60148191942e292412989ca81131c3c32282511062142c4f0875f019e04ec1b189151a2602a404440698a8619143e886c904ad00a60cd802900d228c450c8191044e12ac50481f90be21d7467981950442266a0fcc9cd067a1bec0fc4227939a293c0fc8a310df60d941868337067a3a6c4fb85f10d5e0b6c3ae8cf30f2e11d41a2854302fe26d4067806d048228240e8825f055d064603489cd143228c45288191033217c43ae81f919e606544cd86dd0db604dc06789b5044210ac50442218476290a0c8c069143229441a389cd1462293c0c8897f049a050c4f182db05b226d44fb8a09032a038c4cd419180d2286452889cd032207e612689e2832301a450c8a4f0322266c0fc8cf3105a1b7436d8eff026604dc06786410d5e1ae45048775136907e652787a90e521ef44fb810181c626d2034c0690202275c0b9c24f1381040608085a6827b27744e989d5103e277a080c06904a626ec1ba8195130d01a60348a11138206644b980d58a36052c05887630f9a107a034c5a7032a06640348a9904a625ac4c389bd134203544e884ab137e272416a852481ab2a644de8195130e035411382b705a626fc1f483f10eba0c2c39c87b3138d01a60cc80690b4e06543f28253139e25ac4e889a101aa1fb43de80e3137903563d487ab105a1d7c0a5860280d3169c1b28e9b0d5e3c1432086fb067a0cdc186831f00d206543f24069889a01a417d81731942119407e85650c22305c6518ca707b626aa034c44d04a626f44b5806905b6273a034c51b0a86102c1a2823104c20dac05780ad0f521eac67987950ebe05fc21f8169019e04440368069073a26fa014c13d005226d2001c6dd0db604cc08080d50d72000a09ec13d0a4200a450c81f9153218e476e869f13ee148c3468a3b0c4e17e424587390c421d8450487d903fe0ba438384c9091a11bc52141f9946206644f18475149e07e40188a5083f325fc28d8a1906761484389868d06e2282416c82971336158c189897f0cce0c943af8791122a02a4684822f13ee06c413e4029827a00a42948a10833f00c44eb413d827a26d409e8029135904f619d85210c4e1c4c2d6868d032a066437d813d143229444bf899b0a8a067c54c87b313ee28ec39c86210eba282467981ff06ba0ba40bd419f949e1f44504859f0fbd04f60ca819906761bec0148a11146a25dc4c98541064a1f44322825714020b6416a8a33153227ba08dccb519a60f4461640ed943601c612889e480970eb40df402983320cfc025802880b7244446485e28097148419d87b30e2616b40ca804b00b60e642d9828d073e119400680ec80b7) (ReplayFast.packedGroup 6 0x1f21b5c54f1b0a13a41448cd486ab1af408987e300e50cfe361874686730d9c0ef432b8d1a154a18fc25313a10c1627d86330e66279a173c2e705e30bc41e7811a85e30f241ea83d7183d0bb661689030786308a173ca5d18550b6604a8091004d0afe19d81bd05d60dbc54083130d36342428c80f9090e3b9a061c19d018614bc0b08d0907350ad62eb82e683fb13fc28281fd0de90abe74e86270b5d0226001863d0111005603483371b02195400a4249826a177c122406780ce0b1c12442a98cb204d403385d10bbe1f12149c35d0f66187c31584eb061a07fc34a85ec828b187c21e814481130224318800281130224524428d82321a3c3a0849083230ba414d40898112064c0c8421389c613f2044c089139502be176835504ca084a044c999015e0224503847d148109f604c845d01fd02260448a4c84270cc404685ee815f06440448213149a1d444d94089933202bc13e8d850006281c51c852b0b8a0224525427d815e16740c840af9396000c05789f51332084c5208a0704420ac452540af84fa02bc496427d8322065c198877914b509ae1c48dba84c311dc31286370d32096c30e425d81ce0764036881301d2091e10e8d16814b00ec31280a484731354241422d8f7e16f2113c2171d39088e312825884430d9431b822108c20c2c33086931add08862c1865d0b15085e312863704b1084e12789e0842313e40c541fd8a1e1c920e6c35d0eb101262d88048826b187c0338f0909f204d20a2c61f05e218ac0e6838680d3119c0348dbc8107118c04140f186ca051427c8f030e4a196c2d740b7842a0d9419d855f01e2039405b87051abe146412d81e70c4507de16d88ce8373103432182130371073612c8e34834f11bc267822a834b06940d3879e83930d4c3c9419f92ce05044b841818d7a282a0bfc6b9140905ce0b98743143105ce128817282df0cdc2b141438a76102c2248b1c805b275435e89de8007000c0cd802c8273273c35b89c881ab260435b897a8053067c50e4003805218cc001406b84b203ca001c02d0052000c03580d5142206544c98469153206644f78977145a04e451584e1039a16240fb8a0082732a644f7881f14020ddc4d640d5942219d451a8a33032a264c2348521145a1adc3c581c9028627ba035c06b138219d450e8195131e15140ac870b08d203540cc8973029628543ae876719e608ec4fe81cd0756284a06ac521032a263c33a8a1d08d2286c0cc897302961d743b08cf3105a1f6436d80cf030227ac50a854506a61adc15884910e3a27f4509864106ba0914123861f03ce04e2025c04b102901ae06a819912d606544c3846902de2a644de89c900d6271c27081cd0b1207dc4df406b8cea27440ca89870a8a0564385846f0e721d9c035416f8a4206544c3867513a211a44e789c90d6e1e2c0e489bd0287033c0c040d5833205bc0ca846901aa050c4b3899702961d744c2882d06ee11fc2f5898c82870d1c38584690a8a050c0a5875d0ece33cc416817f02b226c40fe823b039a269a0fec9b1075626ba0e6c4e101de10720bfc5210db6033c28d854502b21c2c234847f057e19041c3871d0d261abc38985c308da15aa0a1c97b08fa25c41bb896881ab05bc0ca80d5133a1f4c3ae8cf30dba1b6c0678521026e06544ce89b70286282c0a08a4482870afc1ae81d91e2201b43298317061a04d416840d5868e065406a896702961d744168ecb132d0356290846901aa0cdc0c08713019e1aa434d86db03fa0e1c3b5867d0bea1d7c0a5896881ab0d1c0ca817f0296050c3ae82db01a905fe4b7878b12f505be33a898302961d746798195133e0d1423485210a8605fc067818113f605bc5298a47047628341bb89b883030cdc38986a90d3607f41c3867d0baa09120b7c14b0eba33cc0ca8675133e0d142a1817f019e1d843ec89b9148e0afc248823b147e2834788806d0ca604e6186847081c71ef44ce40d585a6125c1f4898a806b15a44e34003805a065401680290006038c0cc80d502da2a6423481390e6a277c3ae8cf30476275401a89a282732a6409c89eb027b09344de4139839a2a642348139006a09342dd89d113921af43254139849a2682071ca990a4212ac0cc84a1088a03540b680e3027a25b2071c13901c625cc50989fd103e285209cc9e913da27cc20580db08920602071c24d0b7625ac4e3881f1391000e01680290006035650889c5049a276a001c0d5000614840cc816d01c60cdc389869b070e04e44eb89bb13ce1cd44b683450eba02c400281430b7620bc169816e827304e40e64151849a25aa09cc24d00622742001c0d5033205b4138800302a208444e08973143a052c09c875c84230b6c0fcc24d139d000e00189d7137615cc4b64003800607364e081ed12e5000e126873310a2273c001896a81ab03540e641ed829615fc3ae41cd8c3e148423480e30ede19541bc83e281c727ac4de824d13a5035606a80e302db263c4c3824d1311038e0718a1b01d7273c12689e481c716ec1588a15139209344ef40d581e601a636586cd070d00b60148633005a035407189f5153e292c0c985e900d22662071c02d0326035401680290662131c4e5899901c61edc2da8a07149a1fc412f870b032e1ffc51c82d3044625f2071c99901aa00b401489cb145e292c0ac832704e20d5c0cb897d0296)) (q (ReplayFast.packedGroup 6 0xd8c70780e90482344c68885d9051502c66348ccd0866335202bc18d04e201440738057145a147450a8a4308ae094c4e4855f027601e45028641096e291a02bc33704e2014407381770a9e14ac6c287130d0a13a43128c6906fa02c466a80fb00ad0116022842e838f177c07441bf88a6294202bc45d09da31a4621809d00ad02c621a843319be1764666405798d216e411880fd08ba10940df8c35151a333402b87551b0d02be14484f10a261c6c0458a0080a302c42a781c700a2003401c81ed0162071c3cc8b09081e1ffc3d68207101a02ba103c2330b42132c3fb8207105a266c213899e838f02c42f481c6846b155453a8e3102a628ca0e3c1ed007200340e386d1029e153c6c284e9051208cc63f8ce10b4213043fb8ccd105a34bc64a862d046e28343f48a0a84670ce44ca4207869e14cc2aa88dd0fee05044168a09084e28320e3c00d016200e41ad8207038e065c22081c70a9e361431884e90512242c64a8233046a3d344c24207816207b401c800d029e153c6c2819709d20a2463f819f01721fdc679820704760c6415f89a6840f266c1278987057e26120e2c24f130d02c60f680390162081c0e283831b0a13ec31983ed06720c143bb85a0870700e410380b1001a085a0e2c03903da02c4103800d042e07146c2828906860e0c51e8a530a22124a1c1c3830a2614443188a2a87070d0c090824d0ef50716006803903da02c41038d85042e0a242a784e90c6201a40a78c7f0282280c50085110389085e1268633130d081e01c800d131e02c40f6834f0393072431983ed09f627f423e8a1c8393286c0e48d851425072628884b9024227f40348a1c8163085c0f68039001a153c058819c824f263c11d89fc8163049c058834f039228ec28884cb040d072609380b104a2153c50c80cd03910dde51d837184a6271a1b4ca0108fa28d219cca0308fa28fa18cc141137e093c50442df91ba050450489fd04a626fa10bc173007107b616f86330072003410b82df0c6228b44cb89c9032e07b44bd42df8072003416f899706320dd452143198c7a28b2175c5cb14850b7e0068039042e265c16f851505d6093c52142eb80462b3216fc19714de093c52f42639e3a052a0e3c32d038d085e01c800d042e265c10fc5130389085e5168631042d086631e8756842f290c10b8038827304e4538421784a22852103c0db1e9907262bf87f708a61562058c749131d01962f283a6800b02c400240398072274a028cb0900a100e60328039001a26243cc89e713be11f42f489d480cb00342a7819d081e00e6006803913ca065c4b6851500ca279c0e4812113bd019600680391312065c4b685150b3a01944ea89db0896277c0a087688347068c53c41658a2a0552032c9e5067225b40068039040e275431e8d8500ca0592103c515001a262429c85550fee33cc11d89de82cb085c0b241c785d6129a01cc00d0072275c0e389df131227944ed8207068a144c46e81210282279c03489d4838f18c401cc54f043e275c4ef898913b6081c2898039028208644ea89a3038e067210fc63d13ae08664f182531375081e19c89e4814b1a34404400d801a02940c989d6814b064c052800d13d5059e3fc85a0814b0294006816683bf25ac127897e82cf059c10383330736077a103c193073605ca0b3c193040e0b7c50c81670d21081e0c989c1049e286402384291d3a10ec4d4416784c6059a0f9c5f11461077e1b3815d1b023a7441185d704320f820dec4d31435059e0f981bd05de081c2b78d808243134c1b840a5801a02940c9818d12e5029628a800d0a9e14d40528193143a0fcc41b87a7161228446c2844b019a1542021c40b0085029629a8193143a0fcc41b87a71b0a22ac2aa40439e5a12d421f402d822627f200ac4cb147d003600a800d13a500560068015001a093431989bc802b09444fb400d802a00b40b3800d02c6057419c89df13b602e43fb87f9100620b43af87b100361cd401089e7066627541b3826507ca04844d1400d831a25b40ef833900861fe4401875f0f62339c010810f001a18f4295839b066e152c0ae89d5045a23b40528319028e11ea006c33706ce0574355863d0c4a275413288ed1dca0a7410f82e1001a181219cc4d313bd077e1bb89de805b00541b489e5005a059e0c6896c805b276c4ef8533005a279c1b3839b13c601dc0ef89ba805b277c2998515068e0ce44f1845700ee01ec4dd816700590ce64ef81631b0a0ce405c87f90ebe18cc39a4369802a2c244f2433993ba132c4ef40438a2a2b2200ac0150085073e2298513039d0c562298a6c8273134c4bd40ed8296272206ac2511485005600a80d51d3a0c546c0401581aa1b6400a40d58db203546c280ed05120634397890b14d2094435b8a4281db035431e874481ab18cc07683850c6203b41c184d301aa144c39b40d58db229a40c680d481db1b6409c80ed0e6504e636c824d114d03b628a824d027229a2021c04306d20e6c1ce833901da293a1cec39b066e36042df8618873713ec00a4399949e094c4e7439792fe0a1e129896a80870e5c3978397050e06343238251149e094428a81670d4228245218113106226d43af8042872f18cc143c73303f22c24126828713890e160c6898287070a1c5164379849a271414389d086ef134c05c87f7105a006c4f343718d6e) (ReplayFast.packedGroup 6 0x2654237840b17d22fb471c4005817a001c367800b04e201440268a9f000a267c50e8a4701ca0d1446e814107da2832002c04d081e002c00380bd0d9e013403e827100a22a7c2a780cd07da037405780e112f627240028a0480fb103c05e800b14aa15543fc875f0fee20b413880510096011423e835311ba04cc09b86af0eb625c4057814b0341013605e800b14aa001c367827100a20a2407480d10aaa1fdc679804d133e291c1a2882711ba08ec067813702922832026c007017a09c4028800b051203a4068804d14aa1b3c1a380ed01fa198c3ed807d1e9a1e0c46e40fd815e144c2aa807d0fee06044168591148903b64ce89970d620482074c289032e013605e800b14aa001c042804d0aaa1fe43af804b008a17a40688345021604843b28a3481cb005452340e1899608ca06ec9950996265a068c00b131e28540e48353143902f63188006816b264c4b3899b00ee261a058c233036602761a981c2800f001c207809c815f0da4516409d84e201440058007153e38b202bca130a220552015c5330469001e005802b000e015c2a7819d04e20144132835d066e056c6f6857680af002c01580071b0a0a2401e806f015e015a037c98f00b71f944cd405785be013e1a2834b13f900460088a42800f00ac13880511b0a001c1448197010a0704564404d810a29542aa87f70ff233cc416875f008a012c0c08369047604cc3cd404b945a03b44bd40459326259c0a58986805736141388051014e002c2a780450cee06740b18335018a2c4c08e81e501ca10542a7805709da14fc6218c69192a0274026861119ba358c025878101621d3c07e80b5005630d2026c1e501ca091406882e1011e175c37b40458512153c274800b029e09c402880a7008a067419a8b13023a0394062805700b60be4037861106ca18dc027804c80b7039402d406f85f2153c02b84ed0c22328c66e88fb135e14440e3866f11122abc1298a9080af11743fe404584e201442a7800709d20a2402b806f0c22012c66e8ccd0a560834281804513560f1c61a406f801609c4028814f06ae0cb41b7852b0e26083431b869b050a0a44147850104b60434037818700a5015e1388051000e1b440c4805709dd014e05382d908ba03fc0728053004d029e10d80e1082202f4053407f88ba35fa037c0e501d1016e025807e809f12cc0628123029e037403780ff08ba013c02d89aa809b056c19b8365040e1bbc18e869b0436096c02680e50489071e55f871f1579070e1a58a0c8317117404a84a3080503a675c824503d20a2a007c215001d01fe04781db00fd021628a851312ed01e639587f880b7244402d88c9090a2b6a005cd85001500f65218a150023094c4e4400b84e20144005836302ba00441bf8657066e0ae41c3401184e2014401e801105de039c1b18317061a103c14c82110b8900f613880510022002c01e830d062e039c1b1840f0d420fb42e2862b0315002e138805100160d8c10a80e7027601e4007c70d0481002e138805101ce002c1bf83630482176c0ae8337063a08dc30d865e801709c4028821d03da00442a7800b05de003c1c781c30c7d003e17780e7010a1a8c34b828b03ba17e415e829f01d2026436b84e70e0d002e138805101ce004415f826905c6002c0c6803b001e360c182400b802209a40f682bf04e201440c682e3038e15e468880e903e2002c37983058f4a23620e3c21d0c7d062e27c81c7031509a613482bf8d42004215ec6c51d390a7e0ee85f904150a761e08cca84d30c5c18685a284cf132c1bb4243848a09042e7828a83db2c2400841cb922226aa022c0fd01f2011477141c7801e360c0e5829c808b030407e8044834326fc08989d0805b00b450e40fb8996134450f40578da206040c440119b0a004201ec36302ba085401e401184e201440738057002202840c680fb03420214299815d0512242c2aa8cff0383051c3fc41a18da206046c281898a9e13a41448ce0830336ac0c08a5281f718c40084085810a03ea0a4c0fb1371051e3af806282171f4c51940dd8b920c5c10d836d0715018e4b489ad02962682008c27100a2039c0c6827100a2004402b8063007607b407d86d11b0a153c274828901b903ee170874a80c7361403140df8b4e2842039ce3104a6229a031c27100a20d8c02b8011000e021408481370512018c20b8e9d03821abc3fb87f90fba1d7c03980df03e60dc450940df866e16fa042c1d900da0524170814704360624013406384e20144042854f09d20a240318c68810b015c144854f09d209c4085805080230634138805101ce021401d8e9d03260af413880511b02196c11b865d082e0d8c69f8241061a086c06f80110c19037e07d80df065d03ee14f838d0da50216138805101ce021206ecc7f199a1304670408580ae09c4028854f1b0a13a41448c690216018e6c282890a9e13a40bb823103da1804666836b00c603ec07e846b188630d41d9809d005602143a980dc8217361419b83630a561c4c31281ed0d360df466682430216062c63f84c119c206840e3410b82ba042a121c421016108de18b826504cd07062d080b9062a15620c4c1c10dc20622103c31704d2096c1214109862e042202bc19304e2014402b8207145a028450a8a4708962914289834701ce01ec49e86b90c82281478889b0840f18c402b41ed81ce)))) (q (q (q (ReplayFast.packedGroup 6 0x4c2026c0591326265c29980451336054c3fc87f70f2a20b422b851306010116032805913260064026819702520d64022404d8032065c02c899f00b2259c00c8997066218cc022875d0ebe20b43fc8113017226343db804c80cb00640cb80591312265c29989930a2600144c588450032259c036899b059e115c0a9899f0fee1fe43fd879503721d7c39d82b30e7229cc25782d3132a044408b80ad0ffe149c026899d15421a3420586490dce1bac21f86b300c901b602c89930f0e1fe43af8633008901660c98019800a006402c8993132e263c4c5853300da262406c899b02a6200c3d882b7131a03243f240d980b201b44c489930a26263c4cb801901b2267c002898b064216d4051899d131a0d040e340d980b201b44c480051316263c4cb801901da1e2c4c687c7133901b602c898f0e92016410b898e80b3063400c401b80b2291a00cc54f033a0214002815d0032006c1b180e700da27ac4fb89ef08ae094c4de813b0c82075449e803b13f501b6073836300da284450a8a1912e614cc0a980770fee27042af8115105a042401d802c80db036400880d902a201b406f8a3080db152c1cb81570a66039c0ae808502d2054c03b87f70ff2200c3af87b10e720adc4e389bf0a4e10a44e7878d0606018c036821b043a102c2098cfb0f4505a604281f30ebe1eac3fc82b7005610a4504415181b20e5c07381510b4e28c20a8c533010a0544015815314a207cc076875d141220b425e89b482a31fdc3fc882d0ebe052c4e88147034212f44d040d981ce0d8c0ae800f03aa00ea007c13b06c6039c007401b8032089400d80d9028727044eb824f1431036600d82630086006c29981730067276c4f180771375006e042801b02a2284450a8a1912e6115c29981570652155c3fc875f02d605a401980ad0222001450c8533055e286c22b85570fee1e5c3ca89d710d6073c324840b019e03640a1843f0076020c2448a0f135204dc3c28099031e0d243268cf8831f26a41d282af037a14cc2a589fd03ae08b428c86cd03c230545808e3a82a3021429a81ed0aae1fe43af80430e72054406ac0d513bd05461578151064207dc360415193ba149c14b40438c8e25b200dc0430036028650889d7059e286202cc9df14860b3c5164043846e279a00dc08503da006c1248a42803709440c789e680330214002854f008600644f5896f13de27cc0a889bd02961d743af80a1105a1fe44fd894d0036016405c86af13f21fd44f84151800a04ec160864113f6112c49e4019814218cc0f780e70031051e4e489d10f16273a00cc147046a112c51a878b01da09a450080191359051e0a38535010a155c3fc88030ebe1ec40258739056e01f40a8814b024628d20a8c9d1138e1e2c14989ce828f25dc4bd898302a21e1c07686410ff225c4788814682a302144c1822b1279010e1128633008605440f7c7e71421054605d8d810c820214190815103de08d40fb82690c56011a0f7c3430a6a155c3fb87f9100609343ca875f0f6227144e481430e720adc3c689c3138e16ec07781f88177276c4b681ef1375010e119804306f21db2021c535010a155c3fc875f00960de450880bb008625ca119c53513ae25b44dd89e70466048a134c44b146509964ef89d713ce1e2c4f2426385d6277a124c9e314a2021429a81ed1462010c4bf423989a626020e7c1bd039d08de3978a1c83ab08542af81d4846b112c51642338896276a115c44b12ed010e327857100860fca112c051001a262a021c831106a1cf40214131816e0d9419d821502621c4c14a82c30c720eec163862283ef0d0c0e341b795a6008c57440d78a720d140fb40d38872035c06987a3093e12fc33f81b68423033c16a88ce840f13cc103420d86520a32103c5430ac107f626482f083db1804001415f8d9e000a098c30f03f904560ae811480a309c40284041808204c200ec15f0039076e18d87208347115c0d1411d89b611642998825023904661948118834714e426981a28233144408c80798a7201e42aa41c98a72144c131412d8a6e04b20e3c53309a615220e1c70b02b2168423787f708161e8a0e0c33d0c4a11c2096c3470259017e77f864100bd06263ae875f03122882091c51502ae155c3fc88030ebe1ec46738123122902ee05d835915cd06ce1a8844e831333cc41683dc827f035c09f849a830f1d740bfccf3105a12ec36e40bd85aa02f2061c8d5061a030a0a4c36105a104d605484ae82470c9c3858347044a2b0a074c6b701d1047616b86bb0471010e299804282171f5c59140fd8e721d7c3fc84d909ea08aa076c11319da0ada074c4530c8a1c5a070c1bd142903762298a1881a305041aa408b89a6022a012c345064614e42aa812d01a200943fb40d1864614e43e58554819b0d4c09040c38cb2092453e408b8696050404584f111b902f60a0849c817709e45734069948a05fc523400b828211f43b4845714a10016034800504e2014410a800b0a9e030a034c00504e201442cd83570666085405d4067933a1aec4c6404d933a134c4cb4007948e2cbc50640059b0a001c1388051000a16d4003800500d20134003800504e2014419a8659026a1614033404d8016001c05e8005009a14d436782890aaa1fe43af87f719e6012c11d806900fb28044b8814b137d013629a86cf0512153c2748993132e) (ReplayFast.packedGroup 6 0x2c021851503c6278c31e8742805b006c01989731432145405c860b0fee275c416802d04ba26a2019c0ed068e0c84385801b0066039c02281570a2a02e400987db0ff21e9c320875f06fe29cc1078273060d01164bf897104a6157c4b54033868e010c28a80b90fb61fdc16587a0803f006c005863d0032007c50e825314a1007e00d800b0c7a0064019801f037900ce00d800b0c7a006400f89731432286c28a80e8803f14cc00f878b0246114c527402b89fa0e4410080c1020e12a2014c029131d007e4c1878b1301006e318800a8033051c4e0400b803e006429c83310066065c002801b0f66002c5168a4313e625ec51b82fd02a5002e00d801f0016065c04280330662006429c802b01e21edc0f6804b0aad00ae00f833100361ecc0028197003200ac02280b480971fdc3fc8cf30ebe08ec03e404580da087c01c896d103e2752015c01b100e007a00dc005003e002c0cb8033003214e400d8a2d148629144f9897b01fa01dc51b89c90a4e04c410f89de8037006c002801f0016065c0428033003200ac3fb87f919e61d7c11d807d13d228044b88a0b01fa280c29381310159006e00f800b032e00cc00c8539003628b4521897b00ee272405b837513bd006e00f8197010a00cc00c802b0096006c022802313b5012e019801f0016065c042802b0ff21d7c1988779016e018a022c0190066007c0cb83310ef20214015801b06ea268a00dc7f719e617ea005c033003e006400d87ff100e065c0af80af0016291c521816512f5002e002817701620ce4005819f099604644f4401b803600cc00c8539008a28b45238a43148a144c1a9815308ae1fdc03d8cf3105a1ae42c98a0503b226c2022c0330032012c04e80af0a26002c022404b803e00640258059146a006429c803314a2054c3fb879500360dcc4dc404b803e028c00d8019003e00cc01587f707ce016200dc033003e006400d804b0ffe057c03880af0672019400584cb141a182c5044071803e00cc00d88070097012c00f801900e2028e0cb8084809700cc00c821f009501660cb805880cb279c4ea80d113b9012e28989e713ca068c4f14033803e0cc402582a9003e012c0cb801900ca00cc00280a30c66128405d821f016b27bc5008977103e28aa051c6330176087c500808b1465019600f804b032e021400c8539100e051414485550fee33cc3198d7d0175012e00f80190a72065c319808500ca291c0c4804a80cb0214198817700b21edc3ff80af01620ce40a0819f099607244df4059810a01c402c8a531302273c03287d280e328d40668a3280b3134c53a87f7105a29e44c181c913a1011650681211415007e00c853902ee011400f8a11142a01c450c81530fee33cc093805913ae02dc4e0807712e609ac0028045003e28444f580190a7201c450c8177142a054c3fb8cf3024e01644eb80b7138201dc4b987f90de21f242898a1b1352076420f80a90166043c5918a13024a0e241224071803e01644eb8a15008a00641af85b513fa022c50d4059803e284410f8018803f007c00c8345000a14e403889ef13e6144c02c89f708ae054c12986e50fee26f40678cf30abe08ec4f4405980e2007c0028045003218cc02c8323137901c600f8019000a011429c832100b201c45168a31017a280405b80de80e300640228005003e0c8402c85390146290c22b8153057601c2051c019008a001400f832100b214e405e81ed00e3144c00c8045000a007c1908059068a14e43728557019e1fdc4018cf30f62156c475813705a601c4504849704a603c44df4071816e1d2c0d54059868a14e41af85b5092e030c06788ce803f006400f803393be087c516401f800a011400c8071003e00cc4fb804d84a626f2019c72d0a720c8405e83450a26071c02c803300860e246dd85ba806714e410f8032803f01c4002804d003205dc02280a30a720c8400f80bd1401028e2a780a30339007e00c8539064202f40388345008a144c0e3801e815b087c4ea401f81d609b400f4071803200140388039043e27ba038c6330e5a0c843198019068a144c0e38e2f0a5e09bc08780591e2607b4036832b02c101b610f89dc80b301c45274045803214e4002804500b228d45238a1d13f6144c1a28321017a28340368a5108ae094c37287b513a101b600c8539148e00144fd8321017a283451a8513068a071c529863313a2291c51a80190f8e260c0e484d101ca03bc514405980320164508851300da02860aa8a1880db016400c83531422144c50a8121143611f44fe80450c661f1c03640598032011402c80af014228c406f80c9010a0552050c059000a27bc516878b14660064057804502ee0b2202fc47d02fe04b401287ce80b30114002805f00b227ca02fc019064201643c387f707be26c4416805f1409016600c844b0a260d4c385853902b2155c03d840b0fee1e8c67984bf0ab5011600c8045146a087c4f34045808a028439680190062144c00c815513c5011600c80290032011401889de808b0064022803113b5011602280190a72144c056824d0c6601640a38f130386271a056c513008a006429c803904ca3c4c0e189dc80db25cc4e0814b00cb061c0e44059800a013609e8038808b38bc00cc005003201644c98997131614cc03280451336054c3fc875f009a267c0cb8967016a1ce407889950a4e)) (q (ReplayFast.packedGroup 6 0x6c010801c8067005c0194039802e065c019ca1d00362944005863d063d008e0cb8a14803300640058197000a18f44f589bd04a618c44fb4019867a003400b800b014e065c589863d031a29540118019006618c4092837b038228541cc8321001a07a416d868304ad00ce00586310046005c005818d14aa18f40cb827102c23c842bd865f003a0e641a3878d0f5e1e9c24a80331ae228ea00ec98f00ae286200cc02300160cf4589810f031a18f40cb852f02b6005c2a7801b003215340b0868d094a007401c84990a1a108401f8063143500fe269878b01ba335201cca130f1628f2011c017001606340cb8a53133e287437487af0f4e18c40df8ec3148d0036011800d13bd008e0108022801b00340c980228067002c223845d00b10036011800d007200cc01f800b0c7a09443188742807f0d4413889730c9e0fcc005851503f61f6c41881b3088e13243af8a0f14e612bc0878581030500e600b800b0046064c0258a1c805b00b439c4033831a008e01189890066008c1a8800b007e259c28a864f03f6114c01c403f8016065c10c898e807318c44cd4033807e008e01c8023001600cc4b6851502aa18c44f140338016065c4eb86310066278a01cc0230071010600b8a46804700c4020801b0045012e31e87328047145400b802314a101060188041008b005c4c140418062006c0cb8041002e2ba432481b708a6081a020c0170e5d00fe00b899e8073279c00bc01b000a005a015c21506ca039c120803b058a3a7200bc01713ee00ac005863d002e0132015c03913d6005e00d8017005608840054017802e008406a8044802f012c00d802b1e26005c00580450056088406a401780a20084299800b0a5a0314022833d0e2602cc346810f002e00fc00ec511003900fe1908995017a280a00ec5a108de132c2ca401784e2002c06280b3002e00ac19e84610b0608841b0803f1b76007426480fb1c4615bc02040458056002c01c863104420112031c253149d00ae015800b0c62293c01c8a1b04a618f44e7402d8ebe059a015c02b00c6002c0c68631005a019c3d787a71486114c4bd85350771019e0c6802d001618c415b878d0686019c1298a4280cf28144e480b713bd018e015818d007200b450a40598a7e1562015c02b00ce01440058631002100ae033801b00a2016c033805909a6006c29982db00160d143b9802a80b3006c033800b067a2c4c028805900b60cf400586371626006c29982db06421ba406b849d01161ea43d780cf026e33cc3d38ec308a635f450489e3014e088c3dc806280b314cc087805900360dda033c039142a00e42a7819d0072263c04589fd00362864028853900160cf4589810f00b2284c03384531d85019e19e8b13023e18dc065810f04e201241b089c1131e1fdc3fc8cf30f2205cc4eb80a70446049401381e500c604dc712817d05fe019c169829b1351019e193827f0d1a26a471a82430411018e12585c702910166288810b0929014631e800a809738b401cc00b0072064c1988221009600144c589f913e6022c4f487791349012e0058331007208840cb8193009626044b3897b011625c43bc8968809701440058625035a14c401c8221056600140c98515009629144cb80fd19d628dc3fb8261076233cc50282f70cba07741a5808080971454028800b0a562a84346803905660b4c110819300b233ac3fb87f90ff633cc3af873b095e02a402582a10476019c4ce84d30dcd012e028803900160884159819700c628f402582e51405018e005852b15421a340d6850300720acc169822104c201fc50581bb07ee27fa028c00b007208840cb8193003625fc4cd8a4f148601940458261141100e600d80630072002c028863d00ed018e036801b0016065c31e806280db064c03687ff0a2a006c1ad800b011a14ac550868d136201644ca8a3b00462772036c06d09ee002a036c00b0c7a145400d807b00da272412789de80db006c28a800b00f618f403681c5131101b6005863d0a2a0cc400d807113ca022c4d1877900d901ee4f18071133501de4de824f13ed01c61a7802301b60eda036c9d5049e26fa032ca4f034e28ea031c1df12d901662658174809725a40d389ae808b18f40a1403f8b820cf45898f13002e36d431281610b5a0154349863d0a5e0d846dd848f0ade128c221853d1ab60b3401f818b05d2130c0e540438d8a165a010c18d002a00144b78015000a00840c989ea8043005400680050016145400d89f719d6078c40189fb0f6208844fc802113d202dc0264015831a0054016c01b001600b4110862504ed00b600584f7003600b426481bd09a60a240dd8e311302117428a8ceb0ff21d7c6738679095d00b600584f704e2006c01689731432286c28a80b901fa1fe43fd8a130ebe1cec2578a730152043c113849713fa047435d8a0f0dce11741c880a4805b006c005802b0172200c3d882b7005a010c073803b06ce057412981d5044e26fa021c00b04a200ce129863d137500b615b801b0016089c504402b92fe007e129863d12d500560c68193003e09c4005852b005a28744c180330992134400a802b145100ce005801b0172200c3d882b7141a18f44e8824d13ce09744dc402d801614ac138802d09921344019890d141e00ae34f802a806703b400d803301ce011428a81e3141209744da40338036) (ReplayFast.packedGroup 6 0x1444d3802b0d220b4c4eb89df0a4a25b2028c0771411011e684805100bd010e06d89a2801f00740ca800306ce003c00d8047008615f41c0401d803a00ec4e8401d800600743188a50803b00741298a1c803b066c00e407d8fca263a00fc63700c61ecc270869f02060cfc312830b003e07fc0da403f800a000c31e803f136a26840cd8253135101ee23786a480df150c037846f0282015c262817880f3338c66d866d19c901de5218dd90282015c6254069830201a2039c681056901c61d980868033114400c406f899a0062036c3bd0031016e2f3801880b3016402d400d8baa0032010c0210edd0106020800480cf05bc002406395320012015c063005631341518c5a80570a940154063854e315a02fc093011e009a02dcca50ce23272003c0070812006202cc6730cde327a02bc3a300310096203802480a304bc0864025804a0062025c403009600660288a0f03360062028c00300a218f44e1405184a600fc512404d84061d3412a403f8c62000a01dc63d000500ce0ca8004805b32843398ca680570aac6244025809a015c02880591849008e1208247048900862908004803f18dc330400f801e064c012400f806600b400f866b001d007e073802b0066007c01f802c803f00ac00f803300460084073803b026e0d8c15681d1005a0854095403384a6008a015c023005600ca011c193004500c652889e30062266a02cc057077e30ca02bc04d00a20f541de8c2680a30f641eb829c809b0bb448183db078a3312005c45f0015012e02585fd0796027a025c5fd00960f341da8c268097307c1e08cae8093205475e85d907c50116001803d8a3e00f2020c5210b0d00960118251004900fe01d836702ba042467e403d88be159a01ccd8513ed00ce129802c800b0014044402d800a272a012c00513c1008e0028a16804300144fa401f800a281a00ec0051499006e0028a488033001451140179b661f02001c005000500460088012802b0014239800280270d9474d40118ada3c12006c5ab0901002e28f8af2800f0b9c0fe800702360f3465d400787b2245a002c0050036001c0c9800c800f002c00389f713160594008400d800e00440068515003a27aa008c007003225ba006c01713f5002e00b89fb000f003400883570662002c29580070ffe0234403836f0e260b4c346801912d226bc40089a6800f002c00380110c6200540098017148e38c428a819302aa265a009c4d30042004c71881651339005600c8007047204e2009c01709a6294a008c033000e004c005863d003e008c01286310d3e0044010805b0a2a05fc00a804a804b007c005863d000e18c40394023803e002c31e80070c62099c008401f802600cc003890d01c21a7c50a800b0a2a001c01084d1131e283c0bf8213002b1d7409a4013801618f400c863112fe25cc00c8286800f007c28a80150a6e15543fc875f0e721fdc416832902ae1c2c0038013001600340118631004a0d3412f87db0f3e1904107837f132a1ffc022402583262632011c01f0a2a005429b855510061ec43fb882d0026008c08982b71429008e005863d13fa26fc12986311411007e00380190072007c4b940158026001c01283290a2a005c506899f032614d450e84050835001e00380150a72056428a8329023201e42aa8117022201043fb4015800e004c005800d0c7a00644b8896b064e007c4b9802d06ae144413d89790ffe2602003c0130a72005c0128515000e1552009c0230a6e00fc0ab8515065215543fb87f90ebe1ce4539811702220104005863d002618c4403806f002a00f2009c00b004614dc01f81570a2a0ca42aa87f70ff21d7c39c8a73022e0444020882d002618c40c98045933a266c4cb86b71a1d004e0118537007e055c28a83290aaa1fdc3fc875f0e7229cc08b81110082200c3d88045002a28543078012808b038c4c74041905a33cc38583530db61b7477f8133034a034a01cc019007100fe011801912f60064006802112ce007c4b9875112d1007e00c801b12fe007c00540398326259a011c041004a008c005800d0c7a0ca428a835d054208c400b8533003602e4528889d13a200843fb87f9133e33cc3af8079095e094c08b8111015628743ff81bf027e118c3c089b90106074c17281d902f620a412280f701ea304a011c023008100b600c800d12e225cc791833113021dfc4b44023802e008a012c0190089008e0168a3e803b078c4fb4019801618c431e818d0046016c0058631003a290c0118253007e002c00c8025018a02cc00680a706f6008c002863d009200e429b89bd00a20c8416a86ec807f002c318801d007e290a012c023001618f431880250a220dda012c03900460d1c006800b0c7a00643188537000a031401f89f7139a0c8401284d7136a041413e8211141100fe01c81e30047008c00ec01b0042002c0cb863d00de002c0628039001a18f400e80190d3e065c00d8005009211f405380b306f6013401f8057141206444da4057801618f41298051801a26fc0c88280809b27f40c889a8807f006c002800d0142012c012804d007d012e00d800b0992134402584fd144900fe006803f017d012e00584c909a213f412989c2803b00e4005863d0036065c00e851106ee284a00ec01b000a003400e83770996012c012804d864226f2025c00d0b4200fe02f87f6803b))) (q (q (ReplayFast.packedGroup 5 0xd407c842d080100d6002845f008e03fa017c0050016000c01e8005005e033c0198547003a191430a8984805f00140068003002a03d402480cf001600cc303802f0a8e0074322861519be26544ce84cf132d00be002800b0089005600a85d31c22383c122400d8cd6003400a802f0e2a0132006c00d002a19ac322802f800a0074007854700850036002800b0006117c53d8cdf19b201b4667400b800a0054001845f00160034782801d0c8a006466c400d800a0fd41f584e507fa002c3358003002a117c20a8f05003a00d4006803f0c8a33046678c8b00ba1b546cf802e807f30e43388c30806b0014782801d0c8a001412280cf00363c1400e80330c2a004e01d807c801700143358003002a00cc22f85cf00160e542d483fd09be01341b2865b007e03fc6c68199047a08fc2d28e2b0026096c0358073035e053c18e804f036208a4020805104a6006c24b8973131e285450d8035041a284a028c9c9138e25ac4e781a71379013e102817108f2014a01fc0050006031c00a866b0b9e00cc005804d0cb60e5400980050d5e006c26f84c9005609642ff81a880170014005804c802b15bc00280150cd600a438a8547001e00fa00ac0050006147c01480150a8e0f8c03085d10da61a1c0ed404386ca010a026c5cf1a8900a6002819b032a01341288028809b00140cd89d704a600ec4dd40498cd20012023c45b0a3e0fe41fe856701f2140c695403f808616941b28613007e1c82021c5a503e900fe2e783a90c1100e6187830d0612082413a820a805f00bc038403595be12e45704031833225aa00fc325064625aa00dc19b00090046008899b1486007c00e800f149e006c50484b9056200e451d401b8006006c01a863d139a28641b086b500ce25fc4fb824d00ca09844f1401f9486266c00d80030e2a010c527803108fa282422f819912fe018c4fb803f006a28641a2801b00060ba400f804d162e28ea021c715133600d450c878b13ee00c423e8101141100d60cd801a8023065400d400f803a003c002800b8006002c01a863b002100d6001845f0016004c35780030cea151c255851f15ee026c2648035033600ae0158a1513fa263c3ea8a12806b28244cd8a430faa28ea015c7e5009e094c4e48035137d002e005802b0956066c2dd85470006117c04d819b08e6010c50a89d71426036c03740438006147c22f8af70992151c04d84730086277c4ee805700f5010e06d824d139201bc4e3402b8016066c0b6400b8a8e000c0cc845f0136066c255814f08e618d406386290c7601541f18e9b06220c24189822f0b6e002c2838411009237d42b785db009603d402389850086) (ReplayFast.packedGroup 4 0x5e002819b1352094c01d89a0802b00140cd8015135200142ae800308be002c272819b002a009c03080f30bae1b2c36f814c802b00142ae84e5033600040058003013208242d88015000a018430b806a802b082c10482f500720a3c5714001800a005c00a801b09ca002c001845f0cd606540008025003a00a40ec835d03ce35140168cff00fa00843458cf0805b061417d8058804b001400a80030036005c2ae866b00c203cc2ed86171bea09640ec863b0351005e00280151c1e006c26f84e50992002c001845f004a06540138099012e0014001845f1c1e002c025801b004e147c335842d0846000407f858f00ea00bc69e8017005900be00285df03ba0f8c014402d800a006c0018d3d0dbe00ac7828068804f239417c802c804b15740024015800a002c001845f032a005404a8099012200940cd803503d607c405385df004e29f40178501029e01e403487070e020bcc1488285021900d60028025002a024404c8035005238dc2a38900806b0014012801501ea066c04c835d1a6e06a2012c0050016000c22f85db0506000c1c98443000a000c22f851f0cd60092017c045000900960028af71a250056002800b0006117c7078024801b049c50a400b800a0054006800b000619ac34e854700990056002800d0016000c22f8015005e)) (q (ReplayFast.packedGroup 3 0x4004805b0076273a004c0050016000c22f8cd6800f00140cd8005000e00ec00481990fc100260028031000f00140cd80330026007401480330076058c0d483530cd6001c1f78ecd19e204dc41b80cf0ee200341ae81cd03b2008a003c01f0a8a19141f78cf104a6095c09b80cf05a61d2c4df847d1391000601d8005033606a40028003002a002c22f8099000e000410582d30d3a151c00e8005032a066c0cc800308be10b407f80cf19e2263c4b38645064a002200ac005032a066c000800b0992139426f8015002e0264104820b00360b8416e80690055006e002819b003a0654001845f006e03fc0678cf10025) (ReplayFast.packedGroup 1 0xc3188011000a000400387150336003c004800b00b6094c50d400b800a000c000800b08be006466b4009800200640038715001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27541 : (runProg 6 (evenMask 217) (s27541,get4 s27541 0) p27541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h39 h64 h72 h76 h80 h88 h103 h107 h118 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,(R (R Z4993 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1866,(R (R Z6710 u64 64) u128 128),Z1866,Z1866⟩,Z2671⟩,⟨⟨Z141,(R (R Z4095 u12 12) u76 76),Z141,Z141⟩,⟨Z1333,Z5225,Z1333,Z1333⟩,⟨Z2150,(R (R Z7521 u64 64) u128 128),Z2150,Z2150⟩,(R u113 Z2921 113)⟩,⟨⟨(R u1 Z408 1),Z4382,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),Z5979,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2318 109),(R Z3099 u128 128)⟩,⟨⟨Z750,(R (R Z4918 u12 12) u76 76),Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6390,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2510 113),Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,(R (R (R Z5015 u12 12) u76 76) u107 107),Z1095,Z1095⟩,⟨(R u118 Z1953 118),(R (R Z6847 u64 64) u128 128),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u118 Z2763 118)⟩,⟨⟨(R u1 Z201 1),(R (R Z4119 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1360,(R Z5335 u20 20),Z1360,Z1360⟩,⟨Z2177,(R (R Z7711 u64 64) u128 128),Z2177,Z2177⟩,(R u126 Z2985 126)⟩,⟨⟨Z495,(R Z4447 u107 107),Z495,Z495⟩,⟨(R u29 Z1501 29),Z6066,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u126 (R u109 Z2358 109) 126),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4937 u12 12) u20 20) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z6518,Z1765,Z1765⟩,(R u49 Z2531 49),Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4051 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5042 u12 12) u76 76) u107 107),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1999 39),(R (R Z7015 u64 64) u128 128),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2787⟩,⟨⟨(R u72 Z286 72),Z4212,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1401,Z5418,Z1401,Z1401⟩,⟨Z2209,(R (R Z7765 u64 64) u128 128),Z2209,Z2209⟩,Z3026⟩,⟨⟨Z531,Z4564,Z531,Z531⟩,⟨(R u29 Z1554 29),Z6142,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3339⟩,⟨⟨Z923,(R (R Z4955 u12 12) u76 76),Z923,Z923⟩,⟨Z1825,Z6571,Z1825,Z1825⟩,(R u49 Z2579 49),Z3647⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4071 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1260 29),Z5105,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u72 Z2072 72),(R (R Z7136 u64 64) u128 128),(R u72 Z2072 72),(R u72 Z2072 72)⟩,Z2835⟩,⟨⟨(R u72 Z329 72),Z4326,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1441,Z5601,Z1441,Z1441⟩,⟨Z2280,(R (R Z7832 u64 64) u128 128),Z2280,Z2280⟩,Z3066⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4684 u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z6238,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u80 Z2474 80),Z3454⟩,⟨⟨Z971,(R (R Z4974 u12 12) u76 76),Z971,Z971⟩,⟨Z1846,Z6630,Z1846,Z1846⟩,(R u113 Z2617 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1038 u88 88),(R (R Z4998 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1870,Z6756,Z1870,Z1870⟩,Z2675⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4100 u12 12) u76 76) u107 107),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1344,(R Z5313 u20 20),Z1344,Z1344⟩,⟨Z2157,(R (R Z7551 u64 64) u128 128),Z2157,Z2157⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z446 65),Z4386,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),Z6002,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2324 109),(R Z3104 u128 128)⟩,⟨⟨(R u80 Z760 80),(R (R Z4923 u12 12) u76 76),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1730,Z6410,Z1730,Z1730⟩,(R u113 Z2514 113),Z3546⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u118 Z1128 118),(R (R Z5020 u12 12) u76 76),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1966 118),(R (R Z6855 u64 64) u128 128),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u118 Z2770 118)⟩,⟨⟨Z247,Z4132,Z247,Z247⟩,⟨Z1376,(R Z5343 u20 20),Z1376,Z1376⟩,⟨Z2183,(R (R Z7732 u64 64) u128 128),Z2183,Z2183⟩,(R u126 Z2990 126)⟩,⟨⟨Z505,(R Z4492 u107 107),Z505,Z505⟩,⟨(R u29 Z1506 29),Z6086,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2362 109),(R Z3263 u125 125)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4941 u12 12) u20 20) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,Z6534,Z1789,Z1789⟩,(R u113 Z2551 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4055 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),(R (R Z5047 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2031 39),Z7057,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u39 Z2797 39)⟩,⟨⟨Z290,(R Z4254 u20 20),Z290,Z290⟩,⟨Z1408,Z5464,Z1408,Z1408⟩,⟨Z2242,(R (R Z7775 u64 64) u128 128),Z2242,Z2242⟩,Z3034⟩,⟨⟨Z555,(R Z4599 u107 107),Z555,Z555⟩,⟨(R u29 Z1564 29),Z6162,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2412 109),Z3355⟩,⟨⟨Z931,(R (R (R Z4960 u12 12) u76 76) u107 107),Z931,Z931⟩,⟨Z1829,Z6590,Z1829,Z1829⟩,(R u49 Z2589 49),Z3672⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4076 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),Z5158,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2076 72),(R (R Z7157 u64 64) u128 128),(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R Z2839 u103 103)⟩,⟨⟨Z340,Z4334,Z340,Z340⟩,⟨Z1448,Z5749,Z1448,Z1448⟩,(R (R Z2291 u76 76) u107 107),(R Z3077 u64 64)⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4905 u12 12) u20 20) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,Z6262,Z1606,Z1606⟩,(R u49 Z2490 49),Z3460⟩,⟨⟨Z981,(R (R Z4979 u12 12) u76 76),Z981,Z981⟩,⟨Z1850,(R (R Z6649 u64 64) u128 128),Z1850,Z1850⟩,(R Z2650 u20 20),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z6809,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2679⟩,⟨⟨(R u72 Z174 72),(R (R Z4106 u12 12) u76 76),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1349,(R Z5326 u20 20),Z1349,Z1349⟩,⟨Z2162,Z7599,Z2162,Z2162⟩,(R Z2968 u62 62)⟩,⟨⟨Z465,Z4404,Z465,Z465⟩,⟨(R u93 Z1489 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2330 45),(R u126 (R u118 Z3202 118) 126)⟩,⟨⟨(R u80 Z807 80),(R (R Z4927 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1749,Z6426,Z1749,Z1749⟩,(R u113 Z2518 113),Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R (R Z5025 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u39 Z1983 39),(R (R Z6862 u64 64) u128 128),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u126 (R u118 Z2774 118) 126)⟩,⟨⟨Z267,Z4152,Z267,Z267⟩,⟨Z1383,(R Z5373 u20 20),Z1383,Z1383⟩,⟨Z2187,(R (R Z7740 u64 64) u128 128),Z2187,Z2187⟩,Z3000⟩,⟨⟨(R Z509 u76 76),Z4520,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6102,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2382,Z3320⟩,⟨⟨Z883,(R (R (R (R Z4946 u12 12) u20 20) u76 76) u107 107),Z883,Z883⟩,⟨(R (R Z1817 u103 103) u107 107),Z6554,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u118 (R u113 Z2555 113) 118),Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4061 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1210 24),(R (R Z5053 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u39 Z2036 39),Z7096,(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2815⟩,⟨⟨Z314,(R Z4265 u20 20),Z314,Z314⟩,⟨Z1412,Z5512,Z1412,Z1412⟩,⟨Z2247,(R (R Z7796 u64 64) u128 128),Z2247,Z2247⟩,(R Z3048 u107 107)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4620,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u29 Z1568 29),Z6190,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2456 u64 64),Z3375⟩,⟨⟨Z936,(R (R Z4965 u12 12) u76 76),Z936,Z936⟩,⟨Z1833,(R (R Z6599 u64 64) u128 128),Z1833,Z1833⟩,(R u113 Z2603 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4080 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,(R Z5180 u107 107),Z1307,Z1307⟩,⟨(R u45 Z2089 45),Z7249,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u24 Z2850 24)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4344,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1457,Z5899,Z1457,Z1457⟩,(R u45 Z2298 45),Z3082⟩,⟨⟨(R u80 Z709 80),(R (R Z4909 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1659,(R (R Z6290 u64 64) u128 128),Z1659,Z1659⟩,(R u49 Z2497 49),Z3465⟩,⟨⟨Z986,(R (R Z4984 u12 12) u76 76),Z986,Z986⟩,⟨Z1856,Z6662,Z1856,Z1856⟩,(R Z2654 u20 20),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,Z6839,Z1937,Z1937⟩,(R u118 (R u113 Z2713 113) 118)⟩,⟨⟨(R u72 Z186 72),(R (R Z4111 u12 12) u76 76),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1356,(R Z5330 u20 20),Z1356,Z1356⟩,⟨Z2172,(R (R Z7696 u64 64) u128 128),Z2172,Z2172⟩,(R u126 Z2978 126)⟩,⟨⟨Z478,Z4420,Z478,Z478⟩,⟨(R u93 Z1494 93),Z6046,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2336 45),(R Z3234 u64 64)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4932 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1759,(R (R Z6446 u64 64) u128 128),Z1759,Z1759⟩,(R u49 Z2524 49),Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1158 24),(R (R Z5037 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u39 Z1993 39),(R (R Z6880 u64 64) u128 128),(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u126 (R u118 Z2778 118) 126)⟩,⟨⟨(R Z273 u8 8),Z4188,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1394,(R (R Z5405 u20 20) u107 107),Z1394,Z1394⟩,⟨Z2198,(R (R Z7747 u64 64) u128 128),Z2198,Z2198⟩,Z3006⟩,⟨⟨Z524,Z4538,Z524,Z524⟩,⟨(R u93 Z1534 93),Z6126,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2386 45),Z3328⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4951 u12 12) u20 20) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1821,(R (R Z6566 u64 64) u128 128),Z1821,Z1821⟩,Z2575,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4066 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z5079 u20 20),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2047,(R (R Z7106 u64 64) u128 128),Z2047,Z2047⟩,Z2822⟩,⟨⟨(R u39 Z319 39),Z4313,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1420,Z5547,Z1420,Z1420⟩,⟨Z2254,(R (R Z7814 u64 64) u128 128),Z2254,Z2254⟩,Z3052⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4660,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),Z6210,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2460 u16 16) u64 64),Z3422⟩,⟨⟨Z967,(R (R Z4969 u12 12) u76 76),Z967,Z967⟩,⟨Z1837,Z6618,Z1837,Z1837⟩,(R u113 Z2613 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4086 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,(R Z5197 u20 20),Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z7268,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u118 Z2869 118)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4368,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1464 u76 76),Z5954,(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R u109 Z2313 109),Z3092⟩,⟨⟨(R Z745 u16 16),(R (R Z4914 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6366,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2506 113),Z3491⟩,⟨⟨Z1019,(R (R Z4988 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1860,Z6694,Z1860,Z1860⟩,Z2663,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1030,(R (R Z4995 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1867,Z6740,Z1867,Z1867⟩,Z2672⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z4096 u12 12) u76 76),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1335,Z5257,Z1335,Z1335⟩,⟨Z2151,(R (R Z7530 u64 64) u128 128),Z2151,Z2151⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z434 65),Z4383,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1476 29),Z5990,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u109 Z2319 109),(R Z3100 u128 128)⟩,⟨⟨(R u80 Z755 80),(R (R Z4920 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1712,Z6394,Z1712,Z1712⟩,(R u113 Z2511 113),Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1096 24),(R (R Z5016 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u118 Z1956 118),Z6848,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u118 Z2764 118)⟩,⟨⟨(R u65 Z226 65),(R (R Z4120 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1368,(R Z5336 u20 20),Z1368,Z1368⟩,⟨Z2178,(R (R Z7717 u64 64) u128 128),Z2178,Z2178⟩,Z2987⟩,⟨⟨Z502,Z4479,Z502,Z502⟩,⟨(R u29 Z1502 29),Z6070,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2359 109),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4938 u12 12) u20 20) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u39 Z1770 39),Z6522,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2532 49),Z3595⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4052 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5043 u12 12) u76 76) u107 107),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2001 39),(R (R Z7021 u64 64) u128 128),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2791⟩,⟨⟨(R u72 Z287 72),Z4218,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1404,Z5421,Z1404,Z1404⟩,⟨Z2210,Z7769,Z2210,Z2210⟩,Z3029⟩,⟨⟨(R Z533 u12 12),(R Z4568 u107 107),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1555 29),Z6146,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3351⟩,⟨⟨Z924,(R (R Z4956 u12 12) u76 76),Z924,Z924⟩,⟨Z1826,Z6574,Z1826,Z1826⟩,(R u49 Z2586 49),Z3649⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4072 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1278,Z5137,Z1278,Z1278⟩,⟨Z2073,Z7137,Z2073,Z2073⟩,(R Z2836 u103 103)⟩,⟨⟨(R u72 Z331 72),Z4328,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1443,Z5608,Z1443,Z1443⟩,⟨Z2282,(R (R Z7842 u64 64) u128 128),Z2282,Z2282⟩,Z3067⟩,⟨⟨Z671,(R Z4692 u107 107),Z671,Z671⟩,⟨(R u93 Z1593 93),Z6242,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u80 Z2476 80),Z3455⟩,⟨⟨Z972,(R (R Z4975 u12 12) u76 76),Z972,Z972⟩,⟨Z1847,Z6638,Z1847,Z1847⟩,Z2628,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),(R (R Z4999 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6766,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2676⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z4102 u12 12) u76 76),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1345,(R Z5317 u20 20),Z1345,Z1345⟩,⟨Z2158,(R (R Z7563 u64 64) u128 128),Z2158,Z2158⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z447 65),Z4387,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),Z6006,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2326 109),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z776,(R (R Z4924 u12 12) u76 76),Z776,Z776⟩,⟨Z1734,Z6414,Z1734,Z1734⟩,(R u113 Z2515 113),Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 Z1139 118),(R (R Z5022 u12 12) u76 76),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1967 118),Z6856,(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u126 (R u118 Z2771 118) 126)⟩,⟨⟨Z255,Z4134,Z255,Z255⟩,⟨Z1380,(R (R Z5357 u20 20) u107 107),Z1380,Z1380⟩,⟨Z2184,Z7733,Z2184,Z2184⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z506 u76 76),Z4504,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1508 29),Z6090,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u126 (R u109 Z2363 109) 126),Z3317⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4942 u12 12) u20 20) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1812 u103 103) u107 107),Z6538,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,(R u113 Z2552 113),Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4056 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,(R (R Z5048 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u39 Z2032 39),Z7059,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u39 Z2801 39)⟩,⟨⟨Z291,(R Z4256 u20 20),Z291,Z291⟩,⟨Z1409,Z5466,Z1409,Z1409⟩,⟨Z2243,Z7776,Z2243,Z2243⟩,Z3038⟩,⟨⟨(R Z559 u76 76),Z4608,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z6166 u64 64) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2424 109),Z3357⟩,⟨⟨Z932,(R (R Z4961 u12 12) u76 76),Z932,Z932⟩,⟨Z1830,Z6594,Z1830,Z1830⟩,(R u49 Z2590 49),Z3674⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4077 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),(R Z5159 u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2077 u103 103),(R (R Z7169 u64 64) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2840⟩,⟨⟨Z343,Z4336,Z343,Z343⟩,⟨Z1450,Z5799,Z1450,Z1450⟩,(R (R Z2293 u76 76) u107 107),(R Z3078 u64 64)⟩,⟨⟨(R Z695 u16 16),(R (R Z4906 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6270,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2492 49),Z3462⟩,⟨⟨Z983,(R (R Z4980 u12 12) u76 76),Z983,Z983⟩,⟨Z1852,(R (R Z6650 u64 64) u128 128),Z1852,Z1852⟩,(R Z2651 u20 20),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1057 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1920 u103 103),Z6810,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2680⟩,⟨⟨(R u72 Z179 72),(R (R Z4107 u12 12) u76 76),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1353,(R Z5327 u20 20),Z1353,Z1353⟩,⟨Z2165,Z7608,Z2165,Z2165⟩,(R u126 Z2973 126)⟩,⟨⟨Z466,Z4406,Z466,Z466⟩,⟨(R u93 Z1490 93),Z6030,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2331 45),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4928 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1750,Z6434,Z1750,Z1750⟩,(R u113 Z2519 113),Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1153 24),(R (R Z5026 u12 12) u76 76),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u39 Z1984 39),Z6863,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u126 (R u118 Z2775 118) 126)⟩,⟨⟨(R Z268 u8 8),Z4156,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1388,(R Z5378 u20 20),Z1388,Z1388⟩,⟨Z2188,Z7741,Z2188,Z2188⟩,Z3002⟩,⟨⟨Z510,Z4527,Z510,Z510⟩,⟨(R u93 Z1531 93),Z6106,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2383 45),Z3323⟩,⟨⟨Z900,(R (R (R Z4947 u12 12) u20 20) u76 76),Z900,Z900⟩,⟨Z1818,Z6558,Z1818,Z1818⟩,(R u113 Z2556 113),Z3620⟩⟩,⟨⟨⟨Z87,(R (R Z4062 u12 12) u76 76),Z87,Z87⟩,⟨(R u24 Z1216 24),(R (R Z5055 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u39 Z2038 39),Z7099,(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2817⟩,⟨⟨(R u39 Z315 39),(R Z4276 u20 20),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1413,Z5541,Z1413,Z1413⟩,⟨Z2248,Z7797,Z2248,Z2248⟩,(R Z3049 u107 107)⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R Z4651 u107 107),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u29 Z1569 29),Z6194,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2457 u16 16),Z3382⟩,⟨⟨(R Z957 u20 20),(R (R Z4966 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1834,Z6602,Z1834,Z1834⟩,(R u113 Z2604 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4082 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1310,(R Z5193 u20 20),Z1310,Z1310⟩,⟨(R u45 Z2090 45),Z7257,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u24 Z2859 24)⟩,⟨⟨(R u72 Z383 72),Z4350,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1460 u76 76),Z5903,(R Z1460 u76 76),(R Z1460 u76 76)⟩,(R u45 Z2299 45),Z3086⟩,⟨⟨(R u80 Z710 80),(R (R Z4910 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6350,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2498 49),Z3467⟩,⟨⟨Z988,(R (R (R Z4985 u12 12) u76 76) u107 107),Z988,Z988⟩,⟨Z1857,Z6666,Z1857,Z1857⟩,Z2659,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3843,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1945 u54 54),Z6840,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u118 (R u113 Z2714 113) 118)⟩,⟨⟨(R Z191 u76 76),(R (R Z4112 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1357,(R Z5331 u20 20),Z1357,Z1357⟩,⟨Z2174,(R (R Z7704 u64 64) u128 128),Z2174,Z2174⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z483 u12 12),Z4435,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1496 93),Z6050,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2338 45),(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4933 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1761,Z6494,Z1761,Z1761⟩,(R u49 Z2525 49),Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3898 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,(R (R Z5038 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u39 Z1995 39),Z6951,(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u118 Z2779 118)⟩,⟨⟨(R u72 Z276 72),Z4200,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1395,(R (R Z5407 u20 20) u107 107),Z1395,Z1395⟩,⟨Z2199,Z7748,Z2199,Z2199⟩,Z3009⟩,⟨⟨Z525,Z4550,Z525,Z525⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6130,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u45 (R u39 Z2393 39) 45),Z3333⟩,⟨⟨(R Z907 u20 20),(R (R Z4952 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1822,(R (R Z6567 u64 64) u128 128),Z1822,Z1822⟩,(R u49 Z2576 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4067 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R Z5083 u20 20),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2067,Z7126,Z2067,Z2067⟩,Z2828⟩,⟨⟨(R u39 Z320 39),Z4314,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1426,Z5550,Z1426,Z1426⟩,⟨Z2259,(R (R Z7817 u64 64) u128 128),Z2259,Z2259⟩,Z3054⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4663,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),Z6218,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2461 u16 16) u64 64),Z3427⟩,⟨⟨Z968,(R (R Z4970 u12 12) u76 76),Z968,Z968⟩,⟨Z1838,Z6622,Z1838,Z1838⟩,(R u113 Z2614 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4087 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,(R Z5198 u20 20),Z1328,Z1328⟩,⟨(R Z2133 u107 107),Z7323,(R Z2133 u107 107),(R Z2133 u107 107)⟩,(R u118 Z2878 118)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4372,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1465 u76 76),Z5962,(R Z1465 u76 76),(R Z1465 u76 76)⟩,(R u109 Z2314 109),Z3093⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4915 u12 12) u76 76) u107 107),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6374,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2507 113),Z3495⟩,⟨⟨Z1023,(R (R Z4990 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1861,(R (R Z6698 u64 64) u128 128),Z1861,Z1861⟩,Z2665,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1036 u88 88),(R (R (R Z4996 u12 12) u76 76) u107 107),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1868,Z6754,Z1868,Z1868⟩,Z2673⟩,⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R Z4098 u12 12) u76 76) u107 107),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1337,Z5278,Z1337,Z1337⟩,⟨Z2154,(R (R Z7538 u64 64) u128 128),Z2154,Z2154⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z440 65),Z4384,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),Z5994,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2321 109),(R Z3101 u128 128)⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4921 u12 12) u20 20) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1723,(R (R Z6398 u64 64) u128 128),Z1723,Z1723⟩,(R u113 Z2512 113),Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1098 24),(R (R Z5017 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u118 Z1962 118),Z6849,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u126 (R u118 Z2768 118) 126)⟩,⟨⟨(R u65 Z232 65),(R Z4128 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R Z5339 u20 20),Z1369,Z1369⟩,⟨Z2179,Z7719,Z2179,Z2179⟩,Z2988⟩,⟨⟨Z503,Z4487,Z503,Z503⟩,⟨(R u29 Z1503 29),Z6074,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2360 109),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4939 u12 12) u20 20) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u39 Z1782 39),Z6526,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u118 (R u113 Z2549 113) 118),Z3596⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4053 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5044 u12 12) u76 76) u107 107),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2003 39),Z7045,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u39 Z2795 39)⟩,⟨⟨(R u72 Z288 72),Z4220,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1406,Z5453,Z1406,Z1406⟩,⟨Z2211,Z7770,Z2211,Z2211⟩,Z3030⟩,⟨⟨(R Z536 u12 12),Z4595,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1556 29),Z6154,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u45 Z2398 45),Z3352⟩,⟨⟨Z926,(R (R Z4957 u12 12) u76 76),Z926,Z926⟩,⟨Z1827,Z6578,Z1827,Z1827⟩,(R u49 Z2587 49),Z3660⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4074 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),Z5147,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2074 72),Z7148,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R Z2837 u103 103)⟩,⟨⟨(R u72 Z332 72),Z4330,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1444,Z5701,Z1444,Z1444⟩,⟨Z2285,(R (R Z7851 u64 64) u128 128),Z2285,Z2285⟩,Z3072⟩,⟨⟨Z688,Z4728,Z688,Z688⟩,⟨(R u93 Z1594 93),Z6254,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u80 Z2479 80),Z3456⟩,⟨⟨Z979,(R (R Z4976 u12 12) u76 76),Z979,Z979⟩,⟨Z1848,Z6642,Z1848,Z1848⟩,Z2639,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),(R (R Z5001 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1879 45),Z6770,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2677⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z4103 u12 12) u76 76),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1347,(R Z5318 u20 20),Z1347,Z1347⟩,⟨Z2159,(R (R Z7596 u64 64) u128 128),Z2159,Z2159⟩,Z2946⟩,⟨⟨Z455,Z4388,Z455,Z455⟩,⟨(R u93 Z1486 93),Z6014,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R u109 Z2328 109) u125 125),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4925 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1735,Z6418,Z1735,Z1735⟩,(R u113 Z2516 113),Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 Z1140 118),(R (R (R Z5023 u12 12) u76 76) u107 107),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1969 118),Z6857,(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u118 Z2772 118)⟩,⟨⟨Z256,Z4136,Z256,Z256⟩,⟨Z1381,(R Z5359 u20 20),Z1381,Z1381⟩,⟨Z2185,Z7734,Z2185,Z2185⟩,Z2996⟩,⟨⟨(R Z507 u76 76),Z4512,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1527 93),Z6094,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2364 109),Z3318⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4943 u12 12) u20 20) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6542,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u118 (R u113 Z2553 113) 118),Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4058 u12 12) u20 20) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1203 24),(R (R Z5050 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z2033 39),Z7066,(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2802⟩,⟨⟨Z298,(R Z4258 u20 20),Z298,Z298⟩,⟨Z1410,(R Z5495 u107 107),Z1410,Z1410⟩,⟨Z2244,(R (R Z7781 u64 64) u128 128),Z2244,Z2244⟩,Z3043⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4612,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u29 Z1566 29),Z6178,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2433 u103 103) u107 107),Z3359⟩,⟨⟨Z933,(R (R Z4962 u12 12) u76 76),Z933,Z933⟩,⟨Z1831,(R (R Z6597 u64 64) u128 128),Z1831,Z1831⟩,(R u49 Z2591 49),Z3675⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4078 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1293 93),Z5174,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R (R Z7247 u64 64) u128 128),Z2083,Z2083⟩,Z2846⟩,⟨⟨(R Z352 u103 103),Z4342,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1452,Z5879,Z1452,Z1452⟩,(R Z2294 u76 76),Z3080⟩,⟨⟨Z696,(R (R Z4907 u12 12) u76 76),Z696,Z696⟩,⟨(R u80 Z1638 80),Z6278,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2493 49),Z3463⟩,⟨⟨Z984,(R (R Z4981 u12 12) u76 76),Z984,Z984⟩,⟨Z1853,(R (R Z6651 u64 64) u128 128),Z1853,Z1853⟩,(R Z2652 u20 20),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5006 u12 12) u76 76) u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z6816,Z1924,Z1924⟩,(R Z2705 u54 54)⟩,⟨⟨(R u72 Z180 72),(R (R Z4108 u12 12) u76 76),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1354,(R Z5328 u20 20),Z1354,Z1354⟩,⟨Z2166,(R (R Z7617 u64 64) u128 128),Z2166,Z2166⟩,Z2975⟩,⟨⟨Z469,Z4408,Z469,Z469⟩,⟨(R u93 Z1491 93),Z6034,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2333 45),Z3211⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4930 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1751,Z6438,Z1751,Z1751⟩,(R u113 Z2521 113),Z3570⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1154 24),(R (R Z5028 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z1987 39),(R (R Z6868 u64 64) u128 128),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u118 Z2776 118)⟩,⟨⟨(R Z269 u8 8),Z4164,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1390,(R Z5383 u20 20),Z1390,Z1390⟩,⟨Z2191,Z7742,Z2191,Z2191⟩,Z3004⟩,⟨⟨(R Z511 u76 76),(R Z4531 u107 107),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1532 93),Z6114,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3325⟩,⟨⟨Z901,(R (R (R Z4948 u12 12) u20 20) u76 76),Z901,Z901⟩,⟨Z1819,Z6562,Z1819,Z1819⟩,(R u113 Z2557 113),Z3633⟩⟩,⟨⟨⟨Z88,(R (R Z4063 u12 12) u76 76),Z88,Z88⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R Z5074 u20 20),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2042,Z7103,Z2042,Z2042⟩,Z2818⟩,⟨⟨Z317,(R Z4280 u20 20),Z317,Z317⟩,⟨Z1414,Z5542,Z1414,Z1414⟩,⟨Z2250,(R (R Z7802 u64 64) u128 128),Z2250,Z2250⟩,(R Z3050 u107 107)⟩,⟨⟨Z618,(R Z4652 u107 107),Z618,Z618⟩,⟨(R u93 Z1580 93),Z6198,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2458 u16 16) u64 64),Z3385⟩,⟨⟨(R Z959 u20 20),(R (R Z4967 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1835,Z6606,Z1835,Z1835⟩,(R u113 Z2605 113),Z3706⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4083 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,(R Z5194 u20 20),Z1321,Z1321⟩,⟨Z2107,Z7258,Z2107,Z2107⟩,(R (R Z2861 u54 54) u64 64)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4354,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1462 u76 76),Z5939,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u45 Z2302 45),Z3087⟩,⟨⟨Z722,(R (R Z4911 u12 12) u76 76),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6358,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2502 49),Z3488⟩,⟨⟨Z1017,(R (R Z4986 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1858,(R (R Z6670 u64 64) u128 128),Z1858,Z1858⟩,Z2661,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3852,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,Z6841,Z1946,Z1946⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4117 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,(R Z5333 u20 20),Z1358,Z1358⟩,⟨Z2175,Z7706,Z2175,Z2175⟩,Z2982⟩,⟨⟨Z491,Z4436,Z491,Z491⟩,⟨(R (R u93 Z1499 93) u125 125),Z6058,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u109 Z2356 109),Z3237⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4934 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1762,Z6498,Z1762,Z1762⟩,(R u49 Z2526 49),Z3585⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3899 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1190,(R (R Z5039 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u39 Z1996 39),(R (R Z6991 u64 64) u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u126 (R u118 Z2780 118) 126)⟩,⟨⟨(R u72 Z277 72),Z4206,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1396,(R Z5412 u20 20),Z1396,Z1396⟩,⟨Z2203,(R (R Z7753 u64 64) u128 128),Z2203,Z2203⟩,Z3018⟩,⟨⟨Z528,Z4553,Z528,Z528⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6134,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u45 Z2394 45),Z3335⟩,⟨⟨Z920,(R (R Z4953 u12 12) u76 76),Z920,Z920⟩,⟨Z1823,Z6569,Z1823,Z1823⟩,(R u49 Z2577 49),Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4068 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,Z5092,Z1254,Z1254⟩,⟨(R u72 Z2069 72),(R (R Z7127 u64 64) u128 128),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z2831⟩,⟨⟨(R Z321 u8 8),Z4315,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5555,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R Z2266 u12 12),(R (R Z7822 u64 64) u128 128),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3060⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4679 u107 107),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),Z6222,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u80 Z2468 80),Z3451⟩,⟨⟨Z969,(R (R Z4972 u12 12) u76 76),Z969,Z969⟩,⟨Z1839,(R (R Z6626 u64 64) u128 128),Z1839,Z1839⟩,(R u113 Z2615 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4088 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,(R Z5204 u20 20),Z1329,Z1329⟩,⟨Z2136,Z7351,Z2136,Z2136⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4378,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1472 29),Z5974,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 Z2315 109),Z3094⟩,⟨⟨(R Z747 u16 16),(R (R Z4916 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6378,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2508 113),Z3496⟩,⟨⟨Z1024,(R (R Z4991 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1864,Z6702,Z1864,Z1864⟩,Z2668,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3773,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1037 u88 88),(R (R Z4997 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1869,Z6755,Z1869,Z1869⟩,Z2674⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z4099 u12 12) u76 76) u107 107),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1343,(R Z5302 u107 107),Z1343,Z1343⟩,⟨Z2156,(R (R Z7545 u64 64) u128 128),Z2156,Z2156⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z441 65),Z4385,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),Z5998,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2322 109),(R Z3103 u128 128)⟩,⟨⟨(R u80 Z759 80),(R (R Z4922 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1729,Z6406,Z1729,Z1729⟩,(R u113 Z2513 113),Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1107 24),(R (R Z5018 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1963,Z6850,Z1963,Z1963⟩,(R u126 (R u118 Z2769 118) 126)⟩,⟨⟨Z244,Z4130,Z244,Z244⟩,⟨Z1370,(R Z5342 u20 20),Z1370,Z1370⟩,⟨Z2182,(R (R Z7722 u64 64) u128 128),Z2182,Z2182⟩,(R u126 Z2989 126)⟩,⟨⟨Z504,(R Z4491 u107 107),Z504,Z504⟩,⟨(R u29 Z1505 29),Z6078,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u126 (R u109 Z2361 109) 126),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4940 u12 12) u20 20) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u39 Z1783 39),(R (R Z6530 u64 64) u128 128),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u113 Z2550 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4054 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5046 u12 12) u76 76) u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,Z7055,Z2030,Z2030⟩,Z2796⟩,⟨⟨(R u72 Z289 72),Z4252,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1407,Z5463,Z1407,Z1407⟩,⟨Z2212,Z7772,Z2212,Z2212⟩,Z3032⟩,⟨⟨Z550,Z4596,Z550,Z550⟩,⟨(R u29 Z1557 29),Z6158,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 Z2411 109),Z3353⟩,⟨⟨Z927,(R (R Z4959 u12 12) u76 76),Z927,Z927⟩,⟨Z1828,Z6586,Z1828,Z1828⟩,(R u49 Z2588 49),Z3671⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4075 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),Z5148,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2075 72),(R (R Z7151 u64 64) u128 128),(R u72 Z2075 72),(R u72 Z2075 72)⟩,(R Z2838 u103 103)⟩,⟨⟨(R u72 Z334 72),Z4332,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1446,Z5724,Z1446,Z1446⟩,(R (R Z2290 u76 76) u107 107),(R Z3075 u64 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4904 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1595 93),Z6258,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2482 u128 128),Z3458⟩,⟨⟨Z980,(R (R Z4978 u12 12) u76 76),Z980,Z980⟩,⟨Z1849,Z6646,Z1849,Z1849⟩,Z2645,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,(R (R Z5002 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R (R Z6805 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2678⟩,⟨⟨(R u72 Z173 72),(R (R Z4104 u12 12) u76 76),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1348,(R Z5323 u20 20),Z1348,Z1348⟩,⟨Z2161,Z7597,Z2161,Z2161⟩,Z2962⟩,⟨⟨Z459,Z4402,Z459,Z459⟩,⟨(R u93 Z1487 93),Z6018,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2329,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u80 Z806 80),(R (R Z4926 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1736,Z6422,Z1736,Z1736⟩,(R u113 Z2517 113),Z3553⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1142 u88 88),(R (R Z5024 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1972,Z6859,Z1972,Z1972⟩,(R u118 Z2773 118)⟩,⟨⟨Z265,Z4148,Z265,Z265⟩,⟨Z1382,(R Z5372 u20 20),Z1382,Z1382⟩,⟨Z2186,Z7735,Z2186,Z2186⟩,Z2999⟩,⟨⟨(R Z508 u76 76),Z4519,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1528 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u126 (R u109 Z2365 109) 126),Z3319⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4945 u12 12) u20 20) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),Z6546,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u118 (R u113 Z2554 113) 118),Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4060 u12 12) u20 20) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1205 24),(R (R Z5051 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u39 Z2035 39),Z7091,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u39 Z2807 39)⟩,⟨⟨Z300,(R Z4260 u20 20),Z300,Z300⟩,⟨Z1411,Z5511,Z1411,Z1411⟩,⟨Z2245,(R (R Z7793 u64 64) u128 128),Z2245,Z2245⟩,(R Z3046 u107 107)⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z4618,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u29 Z1567 29),Z6182,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2435,Z3373⟩,⟨⟨Z934,(R (R Z4963 u12 12) u76 76),Z934,Z934⟩,⟨Z1832,(R (R Z6598 u64 64) u128 128),Z1832,Z1832⟩,(R u113 Z2602 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4079 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,(R Z5179 u107 107),Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z7248,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u24 Z2847 24)⟩,⟨⟨(R u72 Z380 72),Z4343,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1454,Z5883,Z1454,Z1454⟩,(R u45 Z2297 45),Z3081⟩,⟨⟨(R u80 Z708 80),(R (R Z4908 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6286,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u49 Z2494 49),Z3464⟩,⟨⟨Z985,(R (R Z4982 u12 12) u76 76),Z985,Z985⟩,⟨Z1855,Z6658,Z1855,Z1855⟩,(R Z2653 u20 20),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,(R (R Z6838 u64 64) u128 128),Z1931,Z1931⟩,(R u118 (R u113 Z2708 113) 118)⟩,⟨⟨Z183,(R (R Z4110 u12 12) u76 76),Z183,Z183⟩,⟨Z1355,(R Z5329 u20 20),Z1355,Z1355⟩,⟨Z2170,(R (R Z7629 u64 64) u128 128),Z2170,Z2170⟩,Z2976⟩,⟨⟨Z476,Z4412,Z476,Z476⟩,⟨(R u93 Z1493 93),Z6038,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2334 45),(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R (R Z4931 u12 12) u76 76) u107 107),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1756,Z6442,Z1756,Z1756⟩,Z2522,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1155 24),(R (R (R Z5036 u12 12) u76 76) u107 107),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z1990 39),(R (R Z6873 u64 64) u128 128),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u126 (R u118 Z2777 118) 126)⟩,⟨⟨(R Z270 u8 8),Z4176,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1393,(R Z5385 u20 20),Z1393,Z1393⟩,⟨Z2197,Z7744,Z2197,Z2197⟩,Z3005⟩,⟨⟨Z512,(R Z4532 u107 107),Z512,Z512⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6118,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u45 Z2385 45),Z3327⟩,⟨⟨(R Z904 u20 20),(R (R (R Z4949 u12 12) u20 20) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1820,(R (R Z6565 u64 64) u128 128),Z1820,Z1820⟩,(R u113 Z2558 113),Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4064 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z5078 u20 20),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2044,Z7105,Z2044,Z2044⟩,Z2820⟩,⟨⟨(R u39 Z318 39),(R Z4296 u20 20),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1417,Z5546,Z1417,Z1417⟩,⟨Z2253,(R (R Z7807 u64 64) u128 128),Z2253,Z2253⟩,(R Z3051 u107 107)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4659,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),Z6202,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2459 u16 16) u64 64),Z3413⟩,⟨⟨(R Z960 u20 20),(R (R Z4968 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1836,Z6614,Z1836,Z1836⟩,(R u113 Z2612 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4084 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,(R Z5196 u20 20),Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z7265,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u118 Z2867 118)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4356,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R Z1463 u76 76),(R (R Z5951 u64 64) u128 128),(R Z1463 u76 76),(R Z1463 u76 76)⟩,(R u45 Z2312 45),Z3088⟩,⟨⟨Z724,(R (R Z4912 u12 12) u76 76),Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6362,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2505 49),Z3489⟩,⟨⟨Z1018,(R (R Z4987 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1859,Z6690,Z1859,Z1859⟩,Z2662,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1091,(R (R Z5014 u12 12) u76 76),Z1091,Z1091⟩,⟨(R Z1948 u54 54),Z6842,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u126 (R u118 Z2762 118) 126)⟩,⟨⟨(R u1 Z200 1),(R (R Z4118 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1359,(R (R Z5334 u20 20) u107 107),Z1359,Z1359⟩,⟨Z2176,Z7708,Z2176,Z2176⟩,(R u126 Z2984 126)⟩,⟨⟨Z492,Z4443,Z492,Z492⟩,⟨Z1500,Z6062,Z1500,Z1500⟩,(R u109 Z2357 109),Z3254⟩,⟨⟨Z830,(R (R Z4936 u12 12) u76 76),Z830,Z830⟩,⟨Z1763,Z6510,Z1763,Z1763⟩,(R u49 Z2530 49),Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4050 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,(R (R Z5041 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u39 Z1998 39),Z7009,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u118 Z2783 118)⟩,⟨⟨(R u72 Z285 72),Z4210,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1400,(R Z5414 u20 20),Z1400,Z1400⟩,⟨Z2205,(R (R Z7758 u64 64) u128 128),Z2205,Z2205⟩,Z3021⟩,⟨⟨Z530,Z4556,Z530,Z530⟩,⟨Z1553,Z6138,Z1553,Z1553⟩,(R u45 Z2395 45),Z3337⟩,⟨⟨Z921,(R (R Z4954 u12 12) u76 76),Z921,Z921⟩,⟨Z1824,Z6570,Z1824,Z1824⟩,(R u49 Z2578 49),Z3645⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4070 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),(R Z5096 u107 107),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2071 72),Z7129,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R Z2834 u103 103)⟩,⟨⟨(R u72 Z328 72),Z4318,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1440,Z5587,Z1440,Z1440⟩,⟨Z2279,(R (R Z7829 u64 64) u128 128),Z2279,Z2279⟩,Z3062⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4683 u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z6226,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u80 Z2470 80),Z3452⟩,⟨⟨Z970,(R (R (R Z4973 u12 12) u76 76) u107 107),Z970,Z970⟩,⟨Z1845,(R (R Z6627 u64 64) u128 128),Z1845,Z1845⟩,(R u113 Z2616 113),Z3718⟩⟩,⟨⟨⟨Z139,(R (R Z4094 u12 12) u76 76),Z139,Z139⟩,⟨Z1330,(R Z5205 u20 20),Z1330,Z1330⟩,⟨Z2145,(R (R Z7382 u64 64) u128 128),Z2145,Z2145⟩,(R u49 Z2907 49)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4381,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1473 29),Z5978,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2317 109),Z3098⟩,⟨⟨(R Z748 u16 16),(R (R Z4917 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6386,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2509 113),Z3498⟩,⟨⟨Z1025,(R (R Z4992 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1865,(R (R Z6706 u64 64) u128 128),Z1865,Z1865⟩,Z2670,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27541 ok27541)
