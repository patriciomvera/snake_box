import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35410 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 135249997512726) (lf 57349)) (node (lf 1269907) (lf 1008913530189774888) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 7379517376979811090472) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 16846340214) (lf 778333) (lf 778333))) (node (node (lf 13745036271621) (lf 3424585) (lf 129757942218856) (lf 13745036271621)) (node (lf 15503646887) (lf 918844288233209928) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 109963377180726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 891820488761327684) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980775231620) (lf 3441021) (lf 8707908146763358076998) (lf 7527046286980775231620)) (node (lf 1062952877763674276) (lf 7527046280379342618640) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 1130537656016338952) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 91268592222216) (lf 15638257833) (lf 15638257833))) (node (node (lf 86321931657349) (lf 1144003925751349272) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 7527046286976412385308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309199059) (lf 747682760227078164) (lf 16309199059) (lf 16309199059)) (node (lf 9372058511608756486326) (lf 9529851918) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335435) (lf 3309861) (lf 9076734915458884042774) (lf 1335435)) (node (lf 10551960965571011592206) (lf 11543273516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499741) (lf 9371864816135868874792) (lf 499741) (lf 499741)) (node (lf 1663131) (lf 828753601303609382) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499205) (lf 3359063) (lf 8560181053094384680996) (lf 110510650499205)) (node (lf 57727649128485) (lf 13690830915) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217821732469624815622) (lf 117660629778496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 1044943975603830854) (lf 7852597349) (lf 7852597349))) (node (node (lf 9346855575561) (lf 878296495001272336) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605737) (lf 7379400274593406222360) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510062301325) (lf 828747552983023628) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307497500845) (lf 891787497708060680) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 17044108140563) (lf 918841536836894748) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558581) (lf 7822320292945868685340) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804037) (lf 1130537656821645332) (lf 14832804037) (lf 14832804037)) (node (lf 2089087) (lf 7305586274501646270484) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 127554489745446) (lf 9463472261)) (node (lf 29140078370853) (lf 13087703092) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581247) (lf 112161729380396) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 1107976778201088038) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624254603) (lf 3195235) (lf 891820483057057840) (lf 13624254603)) (node (lf 128104447385737) (lf 1144031964036055126) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 123159664394326) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1098992668690514000) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697059469) (lf 1144003925214478352) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929043885775664726162) (lf 6715425574329711493144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449862215) (lf 1107970729880502284) (lf 7449862215) (lf 7449862215)) (node (lf 16443662547) (lf 9002902895471056437256) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 878301993499017246) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 9371756724247253647390) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038389123694614) (lf 1130531059885998102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195139) (lf 7305658332095684329492) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 108864805060676) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 900827140743299136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953567416) (lf 7896107282434980642868) (lf 12953567416) (lf 12953567416)) (node (lf 15101321375) (lf 138005084799024) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049483) (lf 3482023) (lf 9076734934150581715000) (lf 95118293049483)) (node (lf 26941055131685) (lf 7379382255796850196496) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 85221278351368) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1108016360619688046) (lf 15638257831) (lf 15638257831))) (node (node (lf 7748434236364146507923) (lf 864780748853870616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 112160387203096) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 1130512367651176462) (lf 44535388905489) (lf 44535388905489)) (node (lf 1103514964915290292) (lf 114358605185036) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261038683667202056) (lf 1144001175226966046) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 7084382990303170461848) (lf 117658348077086) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101255881) (lf 16845930564) (lf 15101255881) (lf 15101255881)) (node (lf 3244301) (lf 8707800032884510294036) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 7674674279463350894614) (lf 155659)) (node (lf 10478164998020038606860) (lf 1144006675268616232) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 8265006128515753967656) (lf 2056347) (lf 2056347)) (node (lf 12765570287955020955674) (lf 828752501791981604) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 40134926082057) (lf 3440973) (lf 135255768875116) (lf 40134926082057)) (node (lf 26940786663461) (lf 963880284506996808) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 116560447045686) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1044942876092203076) (lf 1990887) (lf 1990887))) (node (node (lf 1140973575) (lf 3383707) (lf 1140973575) (lf 1140973575)) (node (lf 1062952877763625100) (lf 7379517363785671557136) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 698139315498287116) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 108860778528776) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136316053) (lf 878288799225069596) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 7527082315773431414812) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 1130504671472320532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023657) (lf 127552879132686) (lf 2023657) (lf 2023657)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 101166076067876) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 878301994975412276) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 9371954888128416448552) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 891803996086911014) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187435657) (lf 3490135) (lf 936839987327270950) (lf 110511187435657)) (node (lf 31339370061833) (lf 1144026468625399884) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486466154191170060422) (lf 112163608428616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 1071965573368102982) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898505) (lf 900809545336029200) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369121227708629008) (lf 7379409281792660979736) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 130305886822541) (lf 891797947766325260) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833036972) (lf 7305739390291907379208) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 47832447000599) (lf 963877533110681628) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 116558702215196) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443416725) (lf 738675561106538518) (lf 16443416725) (lf 16443416725)) (node (lf 1148555360443678942) (lf 90169885884436) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000375941) (lf 3522869) (lf 13153894448) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 954863187500105782) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 139649520484396) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 107762541953072) (lf 6510338135) (lf 6510338135))) (node (node (lf 42332338626571) (lf 3211625) (lf 1062963868517138480) (lf 42332338626571)) (node (lf 1044928033423917192) (lf 15033720928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614661) (lf 2056219) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 1062977065811017832) (lf 7449944167) (lf 7449944167))) (node (node (lf 936828446616682632) (lf 878287699444989976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864341) (lf 98966247473176) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322848423588385046542) (lf 1130485979371716622) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16309182643) (lf 9002947931467330224136) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026202252887867526) (lf 900827138461597726) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 8264961087021922041886) (lf 12416639145) (lf 12416639145)) (node (lf 14967038151) (lf 1130537656955863062) (lf 14967038151) (lf 14967038151)) (node (lf 3350935) (lf 7305739396888977145876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 130855037943876) (lf 9597689991)) (node (lf 1368103) (lf 954868679756505152) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 116560312827956) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 891813891691561016) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787525) (lf 3309941) (lf 9002902928456405270596) (lf 112709673787525)) (node (lf 59926672416805) (lf 6641530507245635469328) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638077641) (lf 882790748243132424) (lf 15638077641) (lf 15638077641)) (node (lf 16577781959) (lf 6789032397843495747592) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004497941) (lf 900803493190197272) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 123155503644696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912724066449) (lf 1130531059349127182) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826975162423) (lf 6789140486433576091660) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 101715094462601) (lf 810740302842593320) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 7084324435803647606824) (lf 417835) (lf 417835)) (node (lf 1761433) (lf 13959913552) (lf 1761433) (lf 1761433)) (node (lf 3244303) (lf 9003083046053221351444) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 7674728322658879438870) (lf 1204357)) (node (lf 846763051944411276) (lf 900814494413422636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 7822320299542938452008) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 1044925283906158628) (lf 1810587) (lf 1810587))) (node (node (lf 79791760605869319544422404) (lf 3408207) (lf 6789149506826970382372) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 1144024264971190339) (lf 31339370061863) (lf 31339370061863)) (node (lf 7822338331541218279556) (lf 8265042170506912530496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1071964473856475204) (lf 1925315) (lf 1925315))) (node (node (lf 9731956875) (lf 734172510832263184) (lf 9731956875) (lf 9731956875)) (node (lf 16040583335) (lf 109960827043856) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939107644646129676) (lf 10403020812) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 134149546344456) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283269) (lf 810737553593761820) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 7527091322972686172188) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158293) (lf 1130512368053829652) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007225) (lf 6789140487533087719438) (lf 2007225) (lf 2007225)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 127554355527716) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 900818886352986164) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 98967589650476) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 1044926383417786406) (lf 761941) (lf 761941))) (node (node (lf 7379382255801213173892) (lf 3473755) (lf 8707800042780114944038) (lf 7379382255801213173892)) (node (lf 101716168335525) (lf 14227767363) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 139651399532616) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 1107994370387132486) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398541) (lf 954842291477438480) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466419) (lf 6715371531134182948888) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 1044920335097200652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735147) (lf 7674728314962298044424) (lf 8523735147) (lf 8523735147))) (node (node (lf 84023517546404981246148614) (lf 10469531676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638497305) (lf 139648446742556) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426781003847) (lf 137998776008726) (lf 65426781003847) (lf 65426781003847)) (node (lf 9408965512754617893054) (lf 107762072190996) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 15838576688) (lf 13221666949)) (node (lf 125905692598437) (lf 963877534855512118) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 8264961099116549947444) (lf 17114325151) (lf 17114325151)) (node (lf 778327) (lf 114359611818032) (lf 778327) (lf 778327))) (node (node (lf 42333143965709) (lf 3342697) (lf 7674728341350577111096) (lf 42333143965709)) (node (lf 1400875) (lf 17046683683) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 698136016694919176) (lf 14027399367) (lf 14027399367)) (node (lf 7449927751) (lf 1099005862830047336) (lf 7449927751) (lf 7449927751))) (node (node (lf 114358941221000) (lf 878294296514854936) (lf 114358941221000) (lf 114358941221000)) (node (lf 93091568025198314593337364) (lf 7822284261949826400280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879004368910) (lf 1130494775464869902) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7852679221) (lf 8707502790911056789516) (lf 7852679221) (lf 7852679221))) (node (node (lf 13745439023113) (lf 954849988058832926) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 105563719991326) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164759) (lf 16845684774) (lf 135804116164759) (lf 135804116164759)) (node (lf 3547567) (lf 8560172037099036901396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 129755660517446) (lf 10134610055)) (node (lf 10847144904496058220550) (lf 963877535526600768) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663171) (lf 139650057355316) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 1044936279022436408) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 95118293049477) (lf 3277175) (lf 9002947964452679057476) (lf 95118293049477)) (node (lf 90673421184014633310388236) (lf 7084261372214724771856) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8560226109437932765320) (lf 936833943771676680) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 57731139051561) (lf 7674512142180183867400) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 46732801187861) (lf 918841536568459288) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 86871887822876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912656949392) (lf 1098963530759962638) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577880247) (lf 7305739392490930634764) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416393365) (lf 878301994170105896) (lf 12416393365) (lf 12416393365)) (node (lf 1548459) (lf 94569274638376) (lf 1548459) (lf 1548459)) (node (lf 1745097) (lf 15838961772) (lf 1745097) (lf 1745097)) (node (lf 3522833) (lf 101165136543766) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 8560181045397803286550) (lf 1204359)) (node (lf 8117414155484147122316) (lf 918841537910636588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 9371846801737359360040) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 1098968479434702884) (lf 1826971) (lf 1826971))) (node (node (lf 110510650499207) (lf 3424597) (lf 7305739405685070168100) (lf 110510650499207)) (node (lf 57728185999399) (lf 954875284275494988) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 1107993270875504708) (lf 1597603) (lf 1597603))) (node (node (lf 10671480971) (lf 878288798419763216) (lf 10671480971) (lf 10671480971)) (node (lf 130853293572238) (lf 123154966773776) (lf 130853293572238) (lf 130853293572238)) (node (lf 130305886871693) (lf 747682759690207244) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742797) (lf 747672308155727880) (lf 7315742797) (lf 7315742797))) (node (node (lf 7822230218758660702340) (lf 878307490923020316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 7822284264148849655836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509879316) (lf 1130531059751780372) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056435) (lf 82473304375316) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 11140464678) (lf 4630618117)) (node (lf 1368227) (lf 963877534721294388) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 7527172396562072010796) (lf 4228309023) (lf 4228309023)) (node (lf 761885) (lf 1071947981182058534) (lf 761885) (lf 761885))) (node (node (lf 7379454317793767399556) (lf 3408225) (lf 936849882931986480) (lf 7379454317793767399556)) (node (lf 128105521160359) (lf 1144030866671910996) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259986953) (lf 139651667968076) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1062963871671484496) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389090457605750796) (lf 9663963152) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308936883) (lf 8264898033328603856920) (lf 16308936883) (lf 16308936883)) (node (lf 5436399631) (lf 1071941932861472780) (lf 5436399631) (lf 5436399631)) (node (lf 139654017663206) (lf 9076680864566774104072) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 100615985504407) (lf 774706001822973982) (lf 100615985504407) (lf 100615985504407)) (node (lf 11511056563710483300376) (lf 7527046288075924013086) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12618104422856248672326) (lf 891797948437413910) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 794689) (lf 129752305074196) (lf 794689) (lf 794689)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 114361557975096) (lf 1543577607)) (node (lf 99517413499013) (lf 12214362166) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 8265006135112823734324) (lf 106115624304824) (lf 106115624304824)) (node (lf 778271) (lf 129752774836272) (lf 778271) (lf 778271))) (node (node (lf 81000834017446539126980612) (lf 3309933) (lf 8560181064089500958776) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 5756068777307456864272) (lf 15772000427) (lf 15772000427)) (node (lf 13490512009) (lf 16845438984) (lf 13490512009) (lf 13490512009)) (node (lf 6912794663) (lf 1130534364192292972) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 878300893584719896) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 7896107267041817853976) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 1130504671069667342) (lf 5436448785) (lf 5436448785)) (node (lf 16443662517) (lf 9395634188) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330428896601853558792) (lf 1008893184392585246) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288604825) (lf 112160789856286) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101255893) (lf 12349300792) (lf 15101255893) (lf 15101255893)) (node (lf 3260681) (lf 8707754996888236507156) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 127557308317776) (lf 13355901063)) (node (lf 11342766215) (lf 12886237248) (lf 11342766215) (lf 11342766215)) (node (lf 46734143692805) (lf 8265006136212335362102) (lf 46734143692805) (lf 46734143692805)) (node (lf 942187) (lf 1130534360702631992) (lf 942187) (lf 942187))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 8560226107782356140102) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 7527028265980833103888) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 1062934733338279944) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 7305586267904576503816) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108257235091) (lf 963877532842246168) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 7527028272577902870556) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 1130485979774369812) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 8781713105571002810380) (lf 16577781943) (lf 16577781943))) (node (node (lf 237595) (lf 954870334661230632) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 7527082322370501181480) (lf 1564843) (lf 1564843)) (node (lf 15101141145) (lf 16375513115) (lf 15101141145) (lf 15101141145)) (node (lf 3326231) (lf 127553416003606) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 8707601875600417259542) (lf 286725)) (node (lf 1269899) (lf 11274616867) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 7527091329569755938856) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 747687708499165220) (lf 761939) (lf 761939))) (node (node (lf 22541666230281) (lf 3457353) (lf 130857453863016) (lf 22541666230281)) (node (lf 15503515783) (lf 954873083104755784) (lf 15503515783) (lf 15503515783)) (node (lf 97926681115941660810297348) (lf 7896125297933001785398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980976582788) (lf 3473789) (lf 9003056051943247773766) (lf 7527046286980976582788)) (node (lf 1062944631225090188) (lf 94567664025616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 1130538755527983112) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 9127198728) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339658901) (lf 1143997876692082712) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104703966975552176150) (lf 94568469331996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (node (lf 16577896681) (lf 107761669537806) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1597579) (lf 3326245) (lf 8707908120375079010326) (lf 1597579)) (node (lf 10551960982613777399830) (lf 13087637548) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 116559507521576) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 1130504672680280102) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92919001325701) (lf 3408215) (lf 8707908128071660404772) (lf 92919001325701)) (node (lf 31338833158153) (lf 13691805772) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575462789314) (lf 123158187999296) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258181) (lf 1130531063107223622) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854093) (lf 810737552788455440) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941055115281) (lf 7895909108658213191704) (lf 26941055115281) (lf 26941055115281)) (node (lf 130306155323533) (lf 1130504670935449612) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833233612) (lf 936823494652854280) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 30238247673875) (lf 954852741669879836) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772813353) (lf 109961632350236) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832803989) (lf 1130538756333289492) (lf 14832803989) (lf 14832803989)) (node (lf 8523800687) (lf 7674521155976508391444) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 129753513033766) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 864791194952532022) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 116559775957036) (lf 12953575583) (lf 12953575583)) (node (lf 14832803997) (lf 1130538757541249062) (lf 14832803997) (lf 14832803997))) (node (node (lf 13624270987) (lf 3309923) (lf 936856480001851440) (lf 13624270987)) (node (lf 128105521160329) (lf 1144031961552699459) (lf 128105521160329) (lf 128105521160329)) (node (lf 12101424440460528091144) (lf 139652339056726) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15369543845) (lf 1130537660848177232) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697059465) (lf 1143993478645571600) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 7084360455804573614104) (lf 1482805) (lf 1482805)) (node (lf 6375923727) (lf 1130538755796418572) (lf 6375923727) (lf 6375923727)) (node (lf 16443662515) (lf 9076689871766028861448) (lf 16443662515) (lf 16443662515))) (node (node (lf 6715326495144419672198) (lf 864777994370547742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719529) (lf 7084369466302363254814) (lf 106115288719529) (lf 106115288719529)) (node (lf 14430134471) (lf 1130533258909286422) (lf 14430134471) (lf 14430134471)) (node (lf 3219847) (lf 9002758786880050085908) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 114362363281476) (lf 2617434119)) (node (lf 8412490009117514285188) (lf 918839882200670272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953551032) (lf 109963242962996) (lf 12953551032) (lf 12953551032)) (node (lf 17114587351) (lf 138005219033136) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479093899) (lf 3178869) (lf 7674737355146901635140) (lf 112710479093899)) (node (lf 26941055131661) (lf 83572547584016) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012101) (lf 137997836484616) (lf 15638012101) (lf 15638012101)) (node (lf 16577847527) (lf 1130538762373087342) (lf 16577847527) (lf 16577847527))) (node (node (lf 1220629) (lf 864774695835664408) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 116558433779736) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395921) (lf 936833944174329870) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 127552744914956) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 1144021518340046878) (lf 84122774184073) (lf 84122774184073)) (node (lf 499755) (lf 9371909846634584522782) (lf 499755) (lf 499755)) (node (lf 1843415) (lf 13288128539) (lf 1843415) (lf 1843415)) (node (lf 3293453) (lf 9002947938064399990804) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 8707691947592964833302) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 810742501865848876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 105564391079976) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 882795697320525860) (lf 1827037) (lf 1827037))) (node (node (lf 79790579942186610048679940) (lf 3457357) (lf 135255903092846) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 13422362659) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 117659958689846) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 1130531062973005892) (lf 1892547) (lf 1892547))) (node (node (lf 2080514063) (lf 3506559) (lf 2080514063) (lf 2080514063)) (node (lf 11476983951) (lf 100065222246416) (lf 11476983951) (lf 11476983951)) (node (lf 100344827939109294114947140) (lf 1130484879725854732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 114358336749576) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 756694358065217564) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 7896017197248293535772) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 882790749048438804) (lf 1744981) (lf 1744981)) (node (lf 2023609) (lf 129751902421006) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1089541) (lf 3260711) (lf 107763145932836) (lf 1089541)) (node (lf 999886538786652302) (lf 864790095440904244) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058205) (lf 139649252048936) (lf 12685058205) (lf 12685058205)) (node (lf 794717) (lf 1130512369261789222) (lf 794717) (lf 794717))) (node (node (lf 110512261177481) (lf 3359067) (lf 1044926379994775590) (lf 110512261177481)) (node (lf 57728186064937) (lf 963886881576763476) (lf 57728186064937) (lf 57728186064937)) (node (lf 1035945575395639430) (lf 116561655005256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1130534361642156102) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398543) (lf 900827137522073616) (lf 44533509398543) (lf 44533509398543)) (node (lf 1369129474381414416) (lf 8264852997332330070040) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130306960629901) (lf 1130512367516958732) (lf 130306960629901) (lf 130306960629901)) (node (lf 1067481769849749676) (lf 7674674271766769500168) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650327059) (lf 1008892084880957468) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772715033) (lf 8265105201110486532124) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 747682760361295894) (lf 134704470204565) (lf 134704470204565)) (node (lf 1148555360443678910) (lf 91269397528596) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 13288128560) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 954863182198366262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 7084369478396991160372) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 138001863180336) (lf 794719) (lf 794719))) (node (node (lf 24740957888523) (lf 3228009) (lf 1107999865461932080) (lf 24740957888523)) (node (lf 8560118005452542083208) (lf 15033172035) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512069) (lf 138005084799003) (lf 13490512069) (lf 13490512069)) (node (lf 7986815079) (lf 1130533264412213352) (lf 7986815079) (lf 7986815079))) (node (node (lf 936828446616682632) (lf 711652308504789016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987297813) (lf 7084369463003828371480) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920481182422974478) (lf 10403037198) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 9224480056519836713138) (lf 9076734907762302648328) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551489900678) (lf 918823944785068062) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639129) (lf 100066161770526) (lf 12416639129) (lf 12416639129)) (node (lf 16577650887) (lf 1130538756467507222) (lf 16577650887) (lf 16577650887)) (node (lf 3449251) (lf 7674674278363839266836) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 135253084520516) (lf 10134560903)) (node (lf 30239321546759) (lf 954870336271843392) (lf 30239321546759) (lf 30239321546759)) (node (lf 680003) (lf 8265105214304626065460) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 1130512370469748792) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95118293082253) (lf 3342709) (lf 9076689904751377694788) (lf 95118293082253)) (node (lf 59926672416781) (lf 7379400270195359711248) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399305) (lf 1130511267736879112) (lf 14027399305) (lf 14027399305)) (node (lf 16577781927) (lf 78074452492296) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190542357) (lf 900827138058944536) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 139648178307096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556881) (lf 1130533258372415502) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826975031351) (lf 7674584201973245181964) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10268893321) (lf 878300894658461736) (lf 10268893321) (lf 10268893321)) (node (lf 11584834534455200006170) (lf 7379472340983537303592) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101239497) (lf 16846028880) (lf 15101239497) (lf 15101239497)) (node (lf 3408145) (lf 9076897043945958047764) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 8560172038198548529174) (lf 1335429)) (node (lf 990878240020267148) (lf 900827139401121836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 7896107275837910876200) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 1062939682415673380) (lf 1827027) (lf 1827027))) (node (node (lf 79791760605869320014209030) (lf 3457359) (lf 8560036937906308562980) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 1144024269602144328) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 109964048269376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1130534361507938372) (lf 1925283) (lf 1925283))) (node (node (lf 87420906365063) (lf 702640711203520528) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040386703) (lf 112159850332176) (lf 16040386703) (lf 16040386703)) (node (lf 114912724082885) (lf 16845471756) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 135249057988616) (lf 16040943819) (lf 16040943819))) (node (node (lf 6641530511650192507012) (lf 878300893853155356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 7896026204447548293148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 936833944576983060) (lf 64327135043605) (lf 64327135043605)) (node (lf 1908921) (lf 936826793187737614) (lf 1908921) (lf 1908921)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 129753378816036) (lf 4630585349)) (node (lf 303139) (lf 918833290969448500) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 100067101294636) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 1130531060959739942) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379454313395251101828) (lf 3539291) (lf 8707908129171172032550) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 14228676692) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 116561923440716) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 1130538759688732742) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398537) (lf 963859940119330832) (lf 44533509398537) (lf 44533509398537)) (node (lf 3691421747) (lf 7084306412609045069848) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 1130531059214909452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648386740300103782) (lf 8560172030501967134728) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 87421443301523) (lf 13087506460) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953443865) (lf 6346436652957855711262) (lf 35737953443865) (lf 35737953443865)) (node (lf 47834326425623) (lf 1130504671606538262) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040481) (lf 108861583835156) (lf 1040481) (lf 1040481)))) (node (node (node (lf 13221798021) (lf 3211577) (lf 16509747248) (lf 13221798021)) (node (lf 99517145063557) (lf 1008906378532118582) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 8523604055) (lf 138002668585008) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217707533) (lf 3178861) (lf 8560172056890246201400) (lf 42334217707533)) (node (lf 3020251147) (lf 17046986878) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035271) (lf 1130481580922486792) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 1130537662458789992) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 774708756306296856) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 8265006119719660945432) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 85221681004558) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 81373255860236) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 963859941058854942) (lf 31337759301653) (lf 31337759301653)) (node (lf 101716973658265) (lf 7896107270340352737310) (lf 101716973658265) (lf 101716973658265)) (node (lf 122609976533143) (lf 1269808) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 9076680871163843870740) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 130855172161606) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 1008911880586788928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877))) (node (node (lf 112710479093893) (lf 3342711) (lf 9076734940747651481668) (lf 112710479093893)) (node (lf 90673421238057828838834188) (lf 86871082516496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1130517864806744072) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 8559955857719852957704) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980840614172431630340) (lf 954852741401444376) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 9371657643955939688476) (lf 1499191) (lf 1499191)) (node (lf 123159329734800) (lf 1107970730014720014) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114783975) (lf 8707691942095406694412) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393353) (lf 900827139132686376) (lf 12416393353) (lf 12416393353)) (node (lf 1548443) (lf 6715425583125804515368) (lf 1548443) (lf 1548443)) (node (lf 14295834777) (lf 16846258284) (lf 14295834777) (lf 14295834777)) (node (lf 3195157) (lf 107762206408726) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 8560226081394077073430) (lf 1335431)) (node (lf 1302559) (lf 954857689941966892) (lf 1302559) (lf 1302559)) (node (lf 499765) (lf 7822338313941447966760) (lf 499765) (lf 499765)) (node (lf 2056403) (lf 1107975678689460260) (lf 2056403) (lf 2056403))) (node (node (lf 92919001325703) (lf 3473749) (lf 8560118002699601379364) (lf 92919001325703)) (node (lf 57727112241161) (lf 963882476215304259) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839069255) (lf 8265096213702441074752) (lf 5839069255) (lf 5839069255)) (node (lf 8929278100447367282850) (lf 1130538759554515012) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671480967) (lf 878294295977984016) (lf 10671480967) (lf 10671480967)) (node (lf 130854635782286) (lf 139647641436176) (lf 130854635782286) (lf 130854635782286)) (node (lf 121510062301381) (lf 1130494775330652172) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 7231871349203642138632) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230220957683957892) (lf 900805692213452828) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 8265006121918684200988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 1130533258775068692) (lf 14295916741) (lf 14295916741)) (node (lf 2056427) (lf 6124994653782087483412) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 101166210285606) (lf 2483200005)) (node (lf 1400995) (lf 1008905279020367907) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 109962706092076) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 1130534359494672422) (lf 15101305045) (lf 15101305045))) (node (node (lf 1006739467) (lf 3440993) (lf 1044936275599491120) (lf 1006739467)) (node (lf 128104447402121) (lf 14362632278) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 117661971955796) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1130533262801600592) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605750792) (lf 10939924496) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12282388627) (lf 92369177608216) (lf 12282388627) (lf 12282388627)) (node (lf 7449747471) (lf 1130534357749841932) (lf 7449747471) (lf 7449747471)) (node (lf 1990771) (lf 7674737322161552801800) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834823) (lf 810734798842003486) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 94568603549726) (lf 106115288719541) (lf 106115288719541)) (node (lf 12617996332616565440534) (lf 1130512368188047382) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 211114689036352) (lf 134150351650836) (lf 211114689036352) (lf 211114689036352)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 127555697705016) (lf 2617319431)) (node (lf 125906229502117) (lf 13087719478) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304824) (lf 105565196386356) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523603999) (lf 138004547862576) (lf 8523603999) (lf 8523603999))) (node (node (lf 86321394720907) (lf 3342701) (lf 8707755016679445807160) (lf 86321394720907)) (node (lf 1400971) (lf 6198790635077291409424) (lf 1400971) (lf 1400971)) (node (lf 128106595147913) (lf 738675560167014408) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 1130537662727225452) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161191059) (lf 819744752580083736) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573477) (lf 8265042148516679974936) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223433) (lf 882790748645785614) (lf 6510223433) (lf 6510223433)) (node (lf 16443547861) (lf 101164465455116) (lf 16443547861) (lf 16443547861))) (node (node (lf 1261021641035644936) (lf 10603749406) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526441) (lf 9371864810638310735902) (lf 12953526441) (lf 12953526441)) (node (lf 14430150857) (lf 16845832248) (lf 14430150857) (lf 14430150857)) (node (lf 3293449) (lf 8781541973183208931348) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 129756331606096) (lf 13356032135)) (node (lf 15503532199) (lf 12885450816) (lf 15503532199) (lf 15503532199)) (node (lf 55531042086981) (lf 105565330604086) (lf 55531042086981) (lf 55531042086981)) (node (lf 106994141370981130044981282) (lf 1098979474550980664) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 8707800060372300988486) (lf 7526974222789667537028)) (node (lf 130304812884133) (lf 92368640737296) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 1130533257969762312) (lf 15772246155) (lf 15772246155)) (node (lf 1621353597059530792) (lf 7674521149379438624776) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 99516339626131) (lf 10939990040) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 7822176177757792567324) (lf 65424633159703) (lf 65424633159703)) (node (lf 7718232147) (lf 10403086356) (lf 7718232147) (lf 7718232147)) (node (lf 16577650871) (lf 5534689832924518449166) (lf 16577650871) (lf 16577650871))) (node (node (lf 253979) (lf 963862690173468712) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 7822230227550390878248) (lf 1564827) (lf 1564827)) (node (lf 1843353) (lf 16846323828) (lf 1843353) (lf 1843353)) (node (lf 3408153) (lf 129752439291926) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90119) (lf 3440925) (lf 7231952421693516349462) (lf 90119)) (node (lf 1286173) (lf 11275624488) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 8264961092519480180776) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 90170355744804) (lf 761883) (lf 761883))) (node (node (lf 40133852274697) (lf 3375437) (lf 135255500439656) (lf 40133852274697)) (node (lf 8486322021408760414342) (lf 954873085252239432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 112162400469046) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 936856485035114564) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3506557) (lf 8707908152260916215888) (lf 1171471)) (node (lf 1062952877763674252) (lf 7527082309176361648144) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 698136016963354636) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 101164197019656) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108525703317) (lf 1144021517937393688) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 7084360458003596869660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309215443) (lf 85222083657748) (lf 16309215443) (lf 16309215443)) (node (lf 2023669) (lf 108861181181966) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1335443) (lf 3162407) (lf 91270471270436) (lf 1335443)) (node (lf 10551960982613777399822) (lf 1144008874291871788) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 117659019165736) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 882796796832153638) (lf 1810525) (lf 1810525))) (node (node (lf 110512261111941) (lf 3424599) (lf 828753594659766310) (lf 110512261111941)) (node (lf 57728185999397) (lf 1144026466477916236) (lf 57728185999397) (lf 57728185999397)) (node (lf 963880284776317062) (lf 139650862661696) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258149) (lf 1062958374113345606) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898509) (lf 819744752043212816) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605713) (lf 85772107743256) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629957) (lf 882790748511567884) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833233580) (lf 1044909887320358920) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 30238650343447) (lf 954870333855924252) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 112160655638556) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443416773) (lf 10403102742) (lf 16443416773) (lf 16443416773)) (node (lf 14093884494345342271550) (lf 8707538824106122330132) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 135251071254566) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 878307492667850806) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114341567) (lf 117659287601196) (lf 17114341567) (lf 17114341567)) (node (lf 14832738461) (lf 101165472088112) (lf 14832738461) (lf 14832738461))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 936857579513495600) (lf 7453250302387237781643)) (node (lf 828755251310133384) (lf 1144031966183538774) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12101532526851584983048) (lf 139653010145376) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9003074085041038983332) (lf 1107999867945271376) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697043081) (lf 734172511369134104) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 7379508360984463310872) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 698139315632504846) (lf 7449665551) (lf 7449665551)) (node (lf 16577880275) (lf 8560226073697495678984) (lf 16577880275) (lf 16577880275))) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 7379517371482252951582) (lf 106115288719513) (lf 106115288719513)) (node (lf 16577650899) (lf 1071941933532561430) (lf 16577650899) (lf 16577650899)) (node (lf 3293443) (lf 882786895388868628) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 127556503011396) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 918841539252813888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 565315) (lf 112162266251316) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 882806692436803640) (lf 14967038111) (lf 14967038111))) (node (node (lf 86321394720901) (lf 3195253) (lf 8560181070686570725444) (lf 86321394720901)) (node (lf 59926672416811) (lf 6198808649475800924176) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490495625) (lf 828747552714588168) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 1130538762775740532) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944596496403) (lf 878307490654584856) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322458773) (lf 8265105198911463276568) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 1130517865209397262) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975260759) (lf 129751768203276) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 101715094462613) (lf 774711505823563816) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 123155906297886) (lf 516147) (lf 516147)) (node (lf 15101255833) (lf 13288824902) (lf 15101255833) (lf 15101255833)) (node (lf 3162383) (lf 9076734914359372414996) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 9002839852772854530070) (lf 1106053)) (node (lf 103914386137229) (lf 864785690951942188) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 9371810772940340330536) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 891802896575283236) (lf 1810635) (lf 1810635))) (node (node (lf 79791760533807327459983364) (lf 3539277) (lf 135256305746036) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 13422362691) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 123157516910646) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 1062957274601717828) (lf 1892515) (lf 1892515))) (node (node (lf 9961376916589078724614) (lf 3211649) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040419495) (lf 105562780467216) (lf 16040419495) (lf 16040419495)) (node (lf 100344237589254090412032012) (lf 698140415009931276) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 127552476479496) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108525670533) (lf 878294296783290396) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 98966515908636) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158341) (lf 1130511268542185492) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007273) (lf 130851414065166) (lf 2007273) (lf 2007273)))) (node (node (node (lf 872488965) (lf 3309863) (lf 108862657576996) (lf 872488965)) (node (lf 999903581552459926) (lf 864790088998453300) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12684992669) (lf 7527082324569524437036) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 936839992360697894) (lf 6510321693) (lf 6510321693))) (node (node (lf 110512261243017) (lf 3391835) (lf 7231952430489609371686) (lf 110512261243017)) (node (lf 57727649128457) (lf 1008922871206674499) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 117661166649416) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 1098987171132375110) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175837705) (lf 918841536031588368) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369129474381381648) (lf 86871619387416) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8707854109071898132676) (lf 936833944040112140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307430383788) (lf 8560117987306438590472) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 47830836371475) (lf 10469269532) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542185) (lf 117658213859356) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002017000365523092) (lf 1130494776001740822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443547838) (lf 9932505108) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13959299120) (lf 13221601413)) (node (lf 99517413531813) (lf 954870335600754742) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564831) (lf 7527091336166825705524) (lf 1564831) (lf 1564831)) (node (lf 8523620447) (lf 108862053597232) (lf 8523620447) (lf 8523620447))) (node (node (lf 42333143932939) (lf 3260777) (lf 1062977062656868400) (lf 42333143932939)) (node (lf 1044936279962468488) (lf 15033983072) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147973) (lf 698134917183275016) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 1071984265065775208) (lf 7047274567) (lf 7047274567))) (node (node (lf 114358941237388) (lf 878288798956634136) (lf 114358941237388) (lf 114358941237388)) (node (lf 93089501971846011145191444) (lf 8264961083723387158552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920488879407054862) (lf 738675560569667598) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551422750854) (lf 918821190502998046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703145) (lf 7527136360068471586846) (lf 106115288703145) (lf 106115288703145)) (node (lf 14430036119) (lf 11007123492) (lf 14430036119) (lf 14430036119)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 114362497499206) (lf 11208302727)) (node (lf 10846928731713944436742) (lf 963875884313002048) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1614019) (lf 117659824472116) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 936849887965347896) (lf 15101321425) (lf 15101321425))) (node (node (lf 112710479126669) (lf 3162487) (lf 8560226106682844512324) (lf 112710479126669)) (node (lf 59926403915789) (lf 85771570872336) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 891797947497889800) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801155093) (lf 918823944382414872) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 6715326497336932417564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085524113) (lf 1071941932995690510) (lf 123709085524113) (lf 123709085524113)) (node (lf 13798700558169410289718) (lf 828739301008605196) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101715094446217) (lf 819747494782369827) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 7527046293573482151976) (lf 1564861) (lf 1564861)) (node (lf 1843413) (lf 15570526312) (lf 1843413) (lf 1843413)) (node (lf 3440913) (lf 90170020102166) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 8707745990788493377558) (lf 1597573)) (node (lf 990895282651873428) (lf 918828887084204067) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 532541) (lf 8265042157312772997160) (lf 532541) (lf 532541)) (node (lf 1827019) (lf 1130533259848810532) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869320014209028) (lf 3375445) (lf 828752495148138532) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 954875282128011340) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 7896125303430559924288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1098986071620747332) (lf 1990851) (lf 1990851))) (node (node (lf 9731956871) (lf 734173610343907344) (lf 9731956871) (lf 9731956871)) (node (lf 104465014505614) (lf 116557896908816) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912724082829) (lf 738675560435449868) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 738665108900970504) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822122132367603810436) (lf 878301993364799516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 100066027552796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262509879364) (lf 1130517865612050452) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135256306679992) (lf 7674737325460087685134) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1409392645) (lf 3522861) (lf 134151425392676) (lf 1409392645)) (node (lf 319523) (lf 954862087988478004) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 7379562415175108132908) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 1062940781927301158) (lf 761933) (lf 761933))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 882806686598234160) (lf 7379454317793297612932)) (node (lf 128104447402149) (lf 1144030864524427348) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 117661435084876) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 1044949473161969744) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035244958226898321416) (lf 963849490866397200) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12282405043) (lf 7379454317788934766616) (lf 12282405043) (lf 12282405043)) (node (lf 5436432455) (lf 1062934733606715404) (lf 5436432455) (lf 5436432455)) (node (lf 17114718443) (lf 8707745983091911983112) (lf 17114718443) (lf 17114718443))) (node (node (lf 100615582834835) (lf 1144000075715338268) (lf 100615582834835) (lf 100615582834835)) (node (lf 11511025036863824265240) (lf 7379454321087469649950) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232641372183) (lf 882790749182656534) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040449) (lf 114359142055956) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1105927) (lf 3277113) (lf 107764488110136) (lf 1105927)) (node (lf 125906229469349) (lf 1008913531129298998) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362543153) (lf 9371765743541136310324) (lf 4362543153) (lf 4362543153)) (node (lf 6376054815) (lf 127553751547952) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217805837) (lf 3195245) (lf 9076680890955053170744) (lf 42334217805837)) (node (lf 1417387) (lf 17046683715) (lf 1417387) (lf 1417387)) (node (lf 114912455614601) (lf 1130485978969063432) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 1130538761970434152) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 810737553325326360) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 105563317338136) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 137998239137806) (lf 5436448841) (lf 5436448841)) (node (lf 13724904574675183108148) (lf 7674512144379207122956) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301641) (lf 963857187447791646) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622761) (lf 109961766567966) (lf 12416622761) (lf 12416622761)) (node (lf 135804116066455) (lf 2056240) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 7674737328758622568468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 134153707094086) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 1008911876090257472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 1130533261190987832) (lf 942183) (lf 942183))) (node (node (lf 112711552835717) (lf 3449251) (lf 8707908145663846449220) (lf 112711552835717)) (node (lf 90673421238059478307602444) (lf 6346436645261274316816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 630859) (lf 1044920334828765192) (lf 630859) (lf 630859)) (node (lf 1621353597059760168) (lf 82472499068936) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 86321931657363) (lf 954870333587488792) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 6641584557038233780252) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329702032) (lf 1130538755930636302) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114783959) (lf 8707800028486463782924) (lf 17114783959) (lf 17114783959))) (node (node (lf 828746454143238280) (lf 918841537642201128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056381) (lf 7084360464600666636328) (lf 2056381) (lf 2056381)) (node (lf 1745049) (lf 15973179502) (lf 1745049) (lf 1745049)) (node (lf 3277077) (lf 108861718052886) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 8707800033984021921814) (lf 1597575)) (node (lf 34636696838159) (lf 1008900880973979692) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094009373) (lf 8265060171711282511912) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 91269867372582) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432581) (lf 3490133) (lf 8707691955289546227748) (lf 84122371432581)) (node (lf 31339370061861) (lf 963882483530252364) (lf 31339370061861) (lf 31339370061861)) (node (lf 6912925767) (lf 116561118134336) (lf 6912925767) (lf 6912925767)) (node (lf 1876069) (lf 936857584546742342) (lf 1876069) (lf 1876069))) (node (node (lf 711647915559436422) (lf 774708755769425936) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130854635749518) (lf 6346382606463792283672) (lf 130854635749518) (lf 130854635749518)) (node (lf 130306155323589) (lf 85221546786828) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 828737101985349640) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822230220957885309060) (lf 900827138327379996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 105563585773596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443416787) (lf 1071941933398343700) (lf 16443416787) (lf 16443416787)) (node (lf 958573) (lf 675621311187435540) (lf 958573) (lf 958573)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 107763280150566) (lf 4630683653)) (node (lf 1466531) (lf 1008905279020490804) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 7822338316140471222316) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 1098969578946330662) (lf 15101305037) (lf 15101305037))) (node (node (lf 5033271307) (lf 3514795) (lf 1062950674377408560) (lf 5033271307)) (node (lf 101716168319113) (lf 14362001475) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 123159530176596) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1071971070926241872) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090457605734408) (lf 9664225296) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308953267) (lf 7527046284777389129752) (lf 16308953267) (lf 16308953267)) (node (lf 7449698375) (lf 1098963530625744908) (lf 7449698375) (lf 7449698375)) (node (lf 7986913395) (lf 8560181037701221892104) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488019) (lf 819744752982736926) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974313) (lf 7084360459103108497438) (lf 101717107974313) (lf 101717107974313)) (node (lf 12618104422856248672278) (lf 936833944711200790) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 135249863294996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 129754720993336) (lf 4764803079)) (node (lf 125906229436549) (lf 1144014371850010678) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304824) (lf 7527172400960118521908) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321431) (lf 130852286480432) (lf 15101321431) (lf 15101321431))) (node (node (lf 95117487743115) (lf 3162479) (lf 8560226100085774745656) (lf 95117487743115)) (node (lf 1925291) (lf 6346364587667236257808) (lf 1925291) (lf 1925291)) (node (lf 14027399365) (lf 747682759421771784) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 1099009161364930670) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 819738699561877528) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 109961363914776) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436416017) (lf 1130511268139532302) (lf 5436416017) (lf 5436416017)) (node (lf 16443547829) (lf 107761535320076) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261038683667218452) (lf 13087522846) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953526425) (lf 116558836432926) (lf 12953526425) (lf 12953526425)) (node (lf 1761493) (lf 13153894427) (lf 1761493) (lf 1761493)) (node (lf 3326217) (lf 9002902902068126203924) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 130855843250256) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 13087801408) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412128261) (lf 7527172402059630149686) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892581) (lf 1130537659237564472) (lf 1892581) (lf 1892581))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 9002947965552190685254) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 6641602564839673528336) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 1071941932593037320) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1621353596925313064) (lf 8559964864919107715080) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 117108525670547) (lf 10201096216) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 92369446043676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839151123) (lf 16845537300) (lf 5839151123) (lf 5839151123)) (node (lf 140204310421687) (lf 81373390077966) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286299) (lf 963877533915988008) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 7896017203845363302440) (lf 2056383) (lf 2056383)) (node (lf 1646745) (lf 16509747227) (lf 1646745) (lf 1646745)) (node (lf 3424537) (lf 130851950936086) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548871) (lf 3473693) (lf 7305739397988488773654) (lf 548871)) (node (lf 10478164998020038606868) (lf 13087604776) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 7379562412976084877352) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 137999715532836) (lf 680011) (lf 680011))) (node (node (lf 40134926016521) (lf 3391821) (lf 134156257230956) (lf 40134926016521)) (node (lf 1384489) (lf 963880277192015939) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 7896161326730020814902) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 1130517868833275972) (lf 1925351) (lf 1925351))) (node (node (lf 1140973579) (lf 3539325) (lf 9003056057440805912656) (lf 1140973579)) (node (lf 8707709974640019669132) (lf 98965710602256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 1130481581190922252) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638012073) (lf 107761266884616) (lf 15638012073) (lf 15638012073))) (node (node (lf 99516071190661) (lf 711654507528044572) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 7379508363183486566428) (lf 101717107957927) (lf 101717107957927)) (node (lf 16309182611) (lf 137998641790996) (lf 16309182611) (lf 16309182611)) (node (lf 16577896633) (lf 114358739402766) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1597587) (lf 3211559) (lf 11006246948) (lf 1597587)) (node (lf 86441664369572064459407374) (lf 819754092724666420) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 123156577386536) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 1130511269750145062) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001391241) (lf 3473751) (lf 882796790993518630) (lf 92919001391241)) (node (lf 57727112224777) (lf 1144026463994478659) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035937878814244998) (lf 7822338331533634011208) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693637) (lf 1130533262130511942) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854089) (lf 864770297789153296) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416572945) (lf 6641539518842936737816) (lf 35737416572945) (lf 35737416572945)) (node (lf 121509793800333) (lf 1130511268005314572) (lf 121509793800333) (lf 121509793800333)) (node (lf 1067481769849749676) (lf 7231952413996934955016) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830836387863) (lf 963856087936163868) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558569) (lf 7896161312436369653788) (lf 35737953558569) (lf 35737953558569)) (node (lf 14295802005) (lf 16845553686) (lf 14295802005) (lf 14295802005)) (node (lf 140204310388959) (lf 9002686729286012026900) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13221568645) (lf 3506485) (lf 12348489776) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 900819985864613942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564855) (lf 123156845821996) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 138001057775664) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 3178857) (lf 1044943972181000240) (lf 1155085)) (node (lf 1044936279962468516) (lf 15033172003) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101532530700077006856) (lf 137998641618964) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1892455) (lf 1130538760359821392) (lf 1892455) (lf 1892455))) (node (node (lf 79724123619464) (lf 702645109250031640) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864357) (lf 7896017195049270280216) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 698140415144149006) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577880243) (lf 8707800026287440527368) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551489900690) (lf 900806791725080606) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526455) (lf 7527091324072197799966) (lf 12953526455) (lf 12953526455)) (node (lf 14430134423) (lf 1130534358420930582) (lf 14430134423) (lf 14430134423)) (node (lf 3318163) (lf 7231952420594004721684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 129755526299716) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 954868685058244672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 7896161325630509187124) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 1130511270958104632) (lf 17114587295) (lf 17114587295))) (node (node (lf 95117487743109) (lf 3277173) (lf 8707755023276515573828) (lf 95117487743109)) (node (lf 26941055082509) (lf 6346382602065745772560) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 1130504670667014152) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 76974940848136) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465171) (lf 900809545872900120) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 117657945423896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 1044920335231418382) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826975260727) (lf 135249326424076) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10268893333) (lf 878296496611885096) (lf 10268893333) (lf 10268893333)) (node (lf 516139) (lf 139648580960286) (lf 516139) (lf 516139)) (node (lf 1761481) (lf 16845946950) (lf 1761481) (lf 1761481)) (node (lf 3211535) (lf 8707908119275567382548) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 7305793441184017317910) (lf 1138821)) (node (lf 121506572181645) (lf 878307491996762156) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575925) (lf 7527172394363048755240) (lf 4362575925) (lf 4362575925)) (node (lf 2056413) (lf 1130512369127571492) (lf 2056413) (lf 2056413))) (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 747687701318516772) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 13423370312) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 139650191573046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1130533261996294212) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 734170311808974864) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040419471) (lf 7527172381168909221904) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114947084) (lf 1130485979237498892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 129751499767816) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136348821) (lf 878296495806578716) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 7084369465202851627036) (lf 135801968418967) (lf 135801968418967)) (node (lf 46734814781461) (lf 891797948303196180) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443580601) (lf 135249460641806) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 114360215797796) (lf 1409359877)) (node (lf 999903581552459918) (lf 900818892459933748) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864795044384964764) (lf 7822230229749414133804) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6241820749) (lf 1130517866820010022) (lf 6241820749) (lf 6241820749))) (node (node (lf 6198790635083801870468) (lf 3440987) (lf 8560118003799113007142) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 14227767331) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 123158724870216) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 1130537660177088582) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361882121) (lf 954852740864573456) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132547092496) (lf 6641584554839210524696) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8117504253868195217548) (lf 1130517865075179532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 7305793433487435923464) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542169) (lf 123155772080156) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761367) (lf 85222217875478) (lf 1761367) (lf 1761367)) (node (lf 1148555359906676926) (lf 101165002326036) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 15570108464) (lf 11074183301)) (node (lf 95119098552453) (lf 963870381587324982) (lf 95119098552453) (lf 95119098552453)) (node (lf 2089151) (lf 7896026217641687826484) (lf 2089151) (lf 2089151)) (node (lf 6510338079) (lf 138001997414448) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957921293) (lf 3309929) (lf 7305793459875714990136) (lf 24740957921293)) (node (lf 1044936279962452104) (lf 1144037459110920259) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 110514274869385) (lf 1130480481410842632) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1130534363923857512) (lf 7047274535) (lf 7047274535))) (node (node (lf 114358941237384) (lf 756694357796782104) (lf 114358941237384) (lf 114358941237384)) (node (lf 93091568025198314593337380) (lf 100065759117336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879407022094) (lf 747682759824424974) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7852679253) (lf 78074720927756) (lf 7852679253) (lf 7852679253))) (node (node (lf 1253401) (lf 954852741804097566) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 8265006123018195828766) (lf 106115288703129) (lf 106115288703129)) (node (lf 16577650839) (lf 11141341222) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 7674728321559367811092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 127556637229126) (lf 13355786375)) (node (lf 10847144912192706764834) (lf 963875879145463872) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630403) (lf 123157382692916) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 1130517868027969592) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552868493) (lf 3252619) (lf 8707800059272789360708) (lf 112711552868493)) (node (lf 90671650296583557193433100) (lf 6346391609265000529936) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012041) (lf 1130512367248523272) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 7305577260705321746440) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465157) (lf 918817891968114712) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 7895918118056491204636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 1130534357884059662) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783987) (lf 936825693676109836) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268876937) (lf 819747502097350696) (lf 10268876937) (lf 10268876937)) (node (lf 1548467) (lf 7822194198753371848744) (lf 1548467) (lf 1548467)) (node (lf 15101239449) (lf 16846225512) (lf 15101239449) (lf 15101239449)) (node (lf 3457297) (lf 10066722838) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 7674737329858134196246) (lf 1138823)) (node (lf 990895282651873420) (lf 918828892922937388) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 109962437656616) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 1071946881670430756) (lf 2056415) (lf 2056415))) (node (node (lf 92918464454791) (lf 3391829) (lf 1044925280483147812) (lf 92918464454791)) (node (lf 31338833174537) (lf 954875276826345539) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 112163071557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819))) (node (node (lf 10671497359) (lf 711647910458277904) (lf 10671497359) (lf 10671497359)) (node (lf 130854635782310) (lf 117657408552976) (lf 130854635782310) (lf 130854635782310)) (node (lf 112713566560397) (lf 1130493675819008012) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 7305649318299359805448) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 864780749122306076) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 9371765730346996776988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544200348022960848916) (lf 1044920335634071572) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2089211) (lf 8707908115977032499214) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 135250937036836) (lf 2483134469)) (node (lf 1351843) (lf 963869282075697204) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 105564659515436) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 1130533259983028262) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454317793767399558) (lf 3375457) (lf 891813885987192880) (lf 7379454317793767399558)) (node (lf 101716168335497) (lf 1144030862041055299) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 123158993305676) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 1130531063778312272) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389073414974177288) (lf 1008885487811190800) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12148170899) (lf 7527028270378879615000) (lf 12148170899) (lf 12148170899)) (node (lf 7449747527) (lf 1130533258238197772) (lf 7449747527) (lf 7449747527)) (node (lf 17114718439) (lf 9002893888271801679880) (lf 17114718439) (lf 17114718439))) (node (node (lf 87421443301511) (lf 878294296917508126) (lf 87421443301511) (lf 87421443301511)) (node (lf 11511056563710617518104) (lf 7084324430306089467934) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 65426780905495) (lf 1130511268676403222) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523620417) (lf 127553281785876) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 108863999754296) (lf 1006706695)) (node (lf 125905424130181) (lf 12215148598) (lf 125905424130181) (lf 125905424130181)) (node (lf 11806208975238779568176) (lf 7822284277342989189172) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1040479) (lf 138004279394352) (lf 1040479) (lf 1040479))) (node (node (lf 80999653353768227677749252) (lf 3244397) (lf 7674737348549831868472) (lf 80999653353768227677749252)) (node (lf 11611234443) (lf 17047249022) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 10402988040) (lf 15638012103) (lf 15638012103)) (node (lf 7986798631) (lf 1071986464089030764) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 810731500307120152) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 7822320290746845429784) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 828747553117241358) (lf 6510223437) (lf 6510223437)) (node (lf 16443662549) (lf 90169349013516) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759285257) (lf 963877533244899358) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 7896125284738862252062) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 12348489755) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 8560181044298291658772) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 135253218738246) (lf 11208417415)) (node (lf 12282306727) (lf 1008913531800387648) (lf 12282306727) (lf 12282306727)) (node (lf 46734412161093) (lf 7822284278442500816950) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 1071957876786708536) (lf 843843) (lf 843843))) (node (node (lf 112711552966797) (lf 3187075) (lf 9003056050843736145988) (lf 112711552966797)) (node (lf 130303739125925) (lf 7379454313390888255504) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 1130531058946473992) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 7231799291609604079624) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516071190675) (lf 963853888912908312) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 7379454319987958022172) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 698140415546802196) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 8707908114877520871436) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 954855490918711336) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 7379508369780556333096) (lf 1564851) (lf 1564851)) (node (lf 1843401) (lf 16846274670) (lf 1843401) (lf 1843401)) (node (lf 3277079) (lf 114359276273686) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 9002947939163911618582) (lf 1204363)) (node (lf 10551816850382935736334) (lf 11544059948) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499757) (lf 112161460944936) (lf 499757) (lf 499757)) (node (lf 2056395) (lf 137999849750566) (lf 2056395) (lf 2056395))) (node (node (lf 92918464454789) (lf 3539285) (lf 9076626836764408348708) (lf 92918464454789)) (node (lf 26940786647049) (lf 1008918473160097859) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839052807) (lf 8265105220901695832128) (lf 5839052807) (lf 5839052807)) (node (lf 7315726437) (lf 1130517868967493702) (lf 7315726437) (lf 7315726437))) (node (node (lf 1187857) (lf 774698305241579536) (lf 1187857) (lf 1187857)) (node (lf 1071961176328683662) (lf 7084252369413516525592) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912724033677) (lf 137998104920076) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 882780298319101960) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 918820090991370268) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7527172387765978988572) (lf 1515577) (lf 1515577)) (node (lf 14295916693) (lf 1098963531162615828) (lf 14295916693) (lf 14295916693)) (node (lf 1711431637323710524) (lf 7231799298206673846292) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630814725) (lf 3326257) (lf 114360350015526) (lf 4630814725)) (node (lf 1351717) (lf 12080930868) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 7896125292435443646508) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 1130537658029604902) (lf 15101304989) (lf 15101304989))) (node (node (lf 9597722763) (lf 3162467) (lf 1098979471933243440) (lf 9597722763)) (node (lf 128105521160357) (lf 14362894422) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 139652204838996) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1130534362313244752) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 13087408144) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308920467) (lf 94568200896536) (lf 16308920467) (lf 16308920467)) (node (lf 5033746447) (lf 1130537656284774412) (lf 5033746447) (lf 5033746447)) (node (lf 16577896691) (lf 8707754990291166740488) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 819741998096760862) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 98966650126366) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104422856248573974) (lf 1044920335768289302) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3187075) (lf 6789140490831622602772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 135252279214136) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 1144014369366499382) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953567420) (lf 7822320306140008218676) (lf 12953567420) (lf 12953567420)) (node (lf 17114603743) (lf 138004682096688) (lf 17114603743) (lf 17114603743))) (node (node (lf 112709673787531) (lf 3285391) (lf 9002947957855609290808) (lf 112709673787531)) (node (lf 1417261) (lf 6641512492847125954576) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 1130494775062216712) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 1130537662861443182) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 878301993096364056) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 9371846792941266337816) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223377) (lf 891797947900542990) (lf 6510223377) (lf 6510223377)) (node (lf 16443416757) (lf 108861046964236) (lf 16443416757) (lf 16443416757))) (node (node (lf 1261038683667218440) (lf 1144003926154002462) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416524441) (lf 8265105202209998159902) (lf 12416524441) (lf 12416524441)) (node (lf 14430150809) (lf 13154607172) (lf 14430150809) (lf 14430150809)) (node (lf 3195149) (lf 8560226080294565445652) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3375433) (lf 135253889826896) (lf 1122313)) (node (lf 12282290311) (lf 1144019866924638272) (lf 12282290311) (lf 12282290311)) (node (lf 97926681115943860034904130) (lf 7896107283534492270646) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 1130538758749208632) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 9076734941847163109446) (lf 7527046286980976582794)) (node (lf 846771849111306380) (lf 7379472327789397770256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 1130534357481406472) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 90169080578056) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283283) (lf 13087473688) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 6641602571436743295004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430150867) (lf 738675560972320788) (lf 14430150867) (lf 14430150867)) (node (lf 140204310192311) (lf 90169483231246) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302683) (lf 1008898686447255592) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 7084369471799921393704) (lf 1466539) (lf 1466539)) (node (lf 1008923978503880856) (lf 16510050422) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3490073) (lf 134150485868566) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p35410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4922936c00d003a1afc2d28494a4d7169c0ca5269916a20b2933c87b24c7498c37952658c2a14b2931c8b5119d47be23784cf23dd498603d9186a4bf1cfc35f869aa4bb1afc2d291f0a24b11b4892525b86f64922468c85b11a21bd27b5c031005a3daa92cc6d50b6e128292bd23b00ba233c92ac0910fb722d43ed525383d601ac05a439b8dd201bc254439987320fdc1cd5251808204fc91351d984664762924c235249123be11a8377053209cc8fc86fa8fd3043441488ef0fd1493e2e684a8a49b004400681c2a49700340e252498d9e018c13944a388de128a923c23502aa074c1ba8273036220ac3fbc8df0fed491616184ef016d0dc603a84a686db0dc41f7836ca2e701ec8b952438b96128a614c7b90f6a30a20e5c60f0c16112c3d641c7839600640e351bb8eee46ea920ceed1e220d2c77f523f846e012c12f4b4b87620e8c1d68b4aa47b055c0c9472d803e038c89547298e5a19fc394483391c220ca41ac869106948ee36686f8a4731b0c1335237817e03e291ac447072548ce34b8028a463055c0e2522f90b62342916c6bb22c548ae2ac8cb6848f08cc01b82ed048d48a60ab8198a44f02fc07e5225a29e102c3a38340a27b07fc89e8622a4470f6c05c484d91ea2132910c46d0d7e125c32185ab221d085e0fe8216a43f0f6c22c521d817e03ea90dc20303fa03ea2c0c5810e95239647c88e4a43302fc08e521784760b5c014521586ee09ca909c44108b1484600d869aa41f119c03384a091cf207c46f88e6a41b0cd4205520b87e6101417f520980a20652903c2390dce1a6a902c273240722fc3e945c782be171c2c45201811e206e40d91ff91f21f528fec8cb107723bc41d51fb8dee09c48fcc8bf118d47de47b883690ef023c43b88f70fa547d600c91f3803e0472480c901113323d444c51f188da13948f7c047092947b634d87990e8a188a240c465090147ae40c91e991ee21da8f3d1e723d241041449030a3d30a8414a9024a3cf409c827828f2071479600280d8a3c70ddc60051e18466091a8edc79923b5477e23286a3097612028eec7e11039476e3a08622a3b30d14352803b049121461da882511ee21428ebd1d70262048c7c351d79e9e04ac7b051d582ae0652081c66708a21eba07fc0ff001e040a893c449224d1dfe3cb86630efe1eb28e9c1fb0872069411151d18f2e1dbc3d6422d83fe08b28e7c65f0f2e11143d751cd8b7a472e3e58810845f1844305822e88c7328c0cec7b51989065e0cb80110339118611b80450d820d8415e82648173118c1f68460816f02e400680b68f87014424847c180161f0c3e051c98e2613f28e3c0c10a2a03f28e2c7970ede1eb4309874a8ffb23d43fe51c38d6a123a8e0c6b7056a1c228dfc23907120ae414251bd8d4a091a8cdc46f233546ee22587aaa3731b2437d51b7867a102a8dac335072946ce028819890a7468c42947b18f2e1ec242ac8df10a940fe0968059236640fc7f751b3825a0174825503fa366016c02a812f207e129623784a4a36704b4097904d0dda01548d8c4d1232546be236823700a600a2292c6bb0a4a123a8d6c4cd233923a68d486f88fe723e43f948dd91ee23723e3c7c711d146ae6b78d6d0c4546a68d188c8a34f1b0c0298492a34b22d443951a391f2206a8d0c3a1165d12962e684d10949467e269919d8dbe464a8cdc5cd09a212a28ccc1571047013c1b281988f931f2441140c5840603128cbc0d101a62e0a8cac46f0949464e23784a6a3231b948c7c6ed062d461e2379186a30745946a9480da30620328c6c54923171f3440951898e1e1ce28c3c6ed094d202631f8808a30b10b410a488f911e460e48488b6a30306340be8028a2ff0b5418d42158c860852255c46f095545f623786ed095545c60fe9170a2f7109c22f457f8afe16b28bcc86f0fc323bc3f0516f83fa45ba8bbc909111d21c60b988710feb237c3fa48d791de235a424c63d0a5d1f463e88848a2eb23e443651738dda0a12003c00700021a9c38e848111ae23bc43748a1921222828afd15f1141224e40188b88f9b1f34449483191fe20c23e5c7cb114922a645488bd109d45c6322916f884e085a8b6c873116a208288ac645222945ae42288f510091eae3cb87aaa2d31be48b3c86d11f223228b2c1ff040604728b1c70f0e49458642288f51201457e4848840a2bb0b5418b515b85aa1c841288300a2b31a243478738a2af19f433f8738a2ab109422c5153879e445a8a8c0f3042d453e11d823d0815453616a8304a297209447b886aa2932c441928c3aa28f13e4311514580e20472894c4332251450e42f880391fe200a8a0c24d08520bfa89fc11b045d44f60af822c908723fc421492b88e211cc3114929925624a4014513b8af2166289cc5790b7944de1aa9132a26b0cd4899c2d50852102a898c1f90c72081a897c42b225b060c887512b842e084c2158198a2530ccc1c0512783fe06e411651258d7e1252891c819117f23dc41248678fa2219a3dfc7bf117e19ea890c1570051447e0ff822e91fb23fc47e511d90ba446e484880c902b22f440a511987de0e521e6c3cd222f108c22c511583fa03dc404c42d042d1f3e3e78808a22707e40678209222304e43f5c80311fe1faa10ac1fd030a0852887c1fd042944360fd864f086a088a885c4f70a59442638a84050c45) (ReplayFast.packedGroup 6 0x40ba849c427221d4246849909b21220a5484a531d8c8a084a653c593194d1bf67bf902f262e4bea37dc6fd0ce61bea98dc66104554c6646386f28b5716ac892531780de465298ac06f24094c4e15d86e10e114c463338230a61f13e40624e0f9c1a383c311530d8f8a20b2985c50509014c263588708a3f347e49815307a6061a8c01e88c922ea120a982c0610d9e09c2981c6a30ded4c0637284a8a5ff231c37a5269a4d249d288cd11908b54bf628291dea5f714e481652f78d76124a974cc8116ba0e9463152d98e0a1e243c6874b0d354b5e06d8028a59f1124963c661223d4ac631f842b042d4a9628280390d4645a48ef52a180d64a2e0f580b0a4c718fc1095093a4c6425c1489092a4c70a64155908ea4bf1a8c91d52598d3e1bd292bc6ed0951481636f84a8a37b24ac96748ef8d9e23ba8a8c4b924ad44fe14b9204a25707f48955113883a444a894c6cf25d1442634f92d892131b3c93146d78d9e1b5a47fc4e3256123e63cd910891ef11b497b48f580ee4b5a478c057258d238602d92a491bf11b492f48c580ce4a2a461c46724b122f603392a0916b08cc8de420783f2081a10fc1fb043d08960fd8224916719148a8424584660912125c2330495090e1198242849308cc124420983f20822105c1f9041511fe232847e890b1194242489d874244a2113c1fb044d088e0fd8222844307ec1104275846a09d2136c23504d9128623384a084df08d41374869889a44fa40bc869102d202e434880a8fe321a43f8485b917a22723ffc8bd0ffd20fe42d883e8fbb216c3ee47c5916a1f1243dc8b510f51f8e45a87e291172384445488391c2220a3f7c8e10fdd220647a8880908b23d4422485791fe215a3dec8ff0f79221e47f888690b3242442c484b9212212a458c8df11e11f7e47c87de801723dc005467b918a19ea457c8c30cf518264598608915b22bc30448ab9162182242cc8ab0c11215e456860887d721641f547bd90ae0faa005c7bd00151f163e2800aa52f07f494b52f98dca128a922c1f3248949d6033927486e311bc1b85239846e48e22c0c7990b01091e35482468b8f11cc2e351c988e247228ecc2a523b11f0e23687c2a2ab11048aa44a580f21292292c46d0a49470e23691c2a33701e48cd51c18dc24702404c1fd1011058610081608e971e643a547a98f2e1ea23d6c7970f591ebe3cb87ae89fb11c427e421183fa0842109c1fd042508660fe821884cf08dc1334265846e0992130c23704c1098e11b8262892311b4248449788da125a38ac79b0e2912a623784a8868308f41a0458988e6162212fc23704bd08ae0ff822a846307fc118422983fe08a2249c46d0925123e236848ea56b1ba495a51bf80ee46fa3bfc44b0efd040e3cb8102a34f11b48d352f78a3e124a97ac3ff07f20e52979c1b300510c26087802884e71b3c11a92d504e50c0e18183f106114bc637692ef89b2464a976c4cf23254bae00f80f8a5d30a548fd52e780de4b9637291928737136423785cb07354b8e38787228a4f1aec2935135888e44d2142c2b700da08e4373830d06220a12970c6e70e714b5e0ab92d6a5bf0d0c0cc52dd917219aa96dc06d056e4a02417c85b105d4b6615586f6a5270a6494952d7872207221c3c4f90a610a1614283870815498e14a86fa8ff31cf42db837b0ff147ee11a91fa91e7011c272925290e7498c4394851853221423fcc1b10eda23cc3fc46d785321b5c96ad1f90df11cb6322872ca50308e494048cd8e7a1db447888df119a1bd2921c6e924854b4e45c889791fe225a968c34302e545f603c917ca59f476c311815f0b114b3603d917c8907119424152cb846a09ca949c2350d9e4a4a964c121011d45ce11c917284e308d413848a58c12229447a88aea2e70e248b952c78d9e4a92962c6a325871b2437b52c1825a023a95fc6a124754a063759280a57b459c91d522f8fba48bc37b52bba45e1f7295cd20301154ade417867b10b62312927c079249d167e2cf8622a56b11bc03c85d50951491e0319246894f1b7c237806f094d0ede1548455076d4ace36d870891ab23e446a52b1808e1ad48f885f501694abe35585930ea91f9647b87e4a55b0bac3538509252120964128328a3ef08d48fb52ab83de010c05a52738d6a49ca475c82f0eaa216c47552a98cbe19c2953c2eb0a120362939c5a724e54a9611a829304e14a8e3588094a5430dd493a529f83de010c058529d88de1b7c26d84a6a53708e48b9529983c602d224ac46d09294a5e3218212a3ef09c41968825a3ee209294ac3f106294a4e1ba82728a4f11b402685268daf08d436b52918e161c72947c1550361493e36f846f09ae493a946c68b0d1a00a2945c46706f6496493a9269a4d221ea944c46f0d62013426685278a52124a28bc5270a2e188a943c70f0e724a163b7869a91e7216c47948c191f2230433d528384720a123e3c7c710e523b647b88eca42b08d402d86d78dae485204ac70f0e4d024e049800101294a061c58284a4ff11940198482a4fb0b7c393527388da49ca93dc803101d47fe16e840a90db47fc4365279846a1b5c1bd8272a4ef1b7c23784d7094d49ce0289272a4eb08d436c8272a37f1b848df527389c61252902c23503aa0dd49028092a4e301248ea526f918e1bda924c4510cce08b2468c8d1105d21461ba834910a2)) (q (ReplayFast.packedGroup 6 0x443a0b3c16704d7108c179420b913216520b3d4450ad615b4a2b8167041632146548c6519720ccc169890304d6210445085ed19662414486c5e31969241632b849b0ed615e42dc49038ea616462f68cb284d7105c1358351174a058c1ecc63f2125082e27a816728ae154c31a871b083e0f6463886570f762e340fc80d50a1e2214446888b10b2202c481820b0f3e16443e7c5ed18d10f6627a856d0aa61eec1ec84f501721f3c20f871b0c6a0354287888d1016082c0b483dd106b17b45b147cf8bda2ea23ddc42705e7110422f416782de111432f87ad0ec6473c37187a128ae15ac394944508a615b433485530eea128c2f682f309ea1eec6558c8915622abc5d48c6919761c6c16981670936436c1ed8c228f7713d431783d918c62e34636847703f21c6c32885791156142a1ecc62f082e1c6c3a9879f1206241444587cf0a160dfc23b8ba286ff105c31780d502e2082a179cc8519522e946328cb50666126c32882d319661d4c2bc826b22be16e2169c39f017109ae20e8351069e05a41208b61183e0f6405c416f888a45ea0b3c24107461c6c31a8417066603542878885111222344258845106a0d34179816f02ce0f9c16987bb06fe243413587c0a8af488ca2b545ba2ae4acaa2bc56d0ad63104a2280b928ae2eec22194598cc2045c88f5457888230c420d863518760f746198c3117e20e8c59f8089034a117c2138b8302d2081c0ecc7fb03b1515628794539116201aa28c0450169513e27e8622a89b03ac10b47fb90061feaa25c2ff05b30b6439152f780a24bdaa24c43f0776445aa23c04f04bd51161e380b8a88709dc18a54418d6e0982a1fc63f22dd50f631f8216a87701e48ca5345887e4d12a1cc6af272150de35b9435808a098aa19c29d27214c5626d9314876b4e941a383b4a863015c093808aa85f075c9c7881b01254d5e0ab81e700924d5aa16c049033607f41078622a857055c0f381c8a24301c489054298266024aa13c6d904e150969c8812d2401508e0ac8340a843099c07b8196904716a4411541f806204b490093e0a07f024481f8092a83b1b3c9a7541b811e1f6c467923aa833115405c8c06a82f197c3d6541580ea4b92a09c6db0d6e1c2263fc59318fd50460199150a81f1f6c4679394a81b1b3c37c540b80ae50263e988bf2699501e0258262a80b0dd4136540389961252a00c4c10df54ffe1a28242a78f1b0c9e353fd8b9a12aa9fdc7db011d4fe614f86ad0696022c40d8248a75b013c9d652df8d5e4b7a9fbc2b504c94fd60a780fe877311541dc53f38d86014c9b453f1a26a4a0a9f7c07707124a0a9f6c04f0d820d9413253eb914616e29f4c04d09214c8e2659322a7cf00cc9f2c08f0fb6233c98153e38d4a48ea2e9c5d309554f863529390a7bf1b0c0298496a7bb03048e453dba652024a9ecc08f26531f6c99453d78d9a12e401893d58d4a4f129e9c03301214f3603d93cca7a3188c9e7c15b0b114f3625585e7232523a635286c911d24e42961c6a525854f2e91792c9805a015c9645173856245ca9e4c5cd0996495a9e3c05309294f16917808ea78717242e186228feb1fd4124517d8b9a45f29e0c4c911ed4efe35193b2a77b169c3e153bb8d86137447b53b98d5e12048f084ff05be489a9dbc6b509be23da9dac05326d516ae02885aa91ef013447b53b38906120431785792763143c455c88b11554ebe1738328a6d70ad49b553ad857e1adc9d5c35f04c94ea603d91aca74b0d1c9d253a78d5e12029ccc6df27314e963568248a6171abc98553a389be1c229d0c4f70e29214e19a8396876b214c1da47f58fea05ca9cfc6d304e14e76047939ba40609c29ccc4d306e10be61ae82f8a72f01b405a5395896a1bda9c9c505181d45a68b48480a51701a409f928aa72300dc17391e0a71f00f41a28248a71b13bc02282c124a54e2e031837525954e262e69316a70f16649c2c89911594e0e02286c104c9207e40f88c8a7031b0c8f8537f866a111c1cb537d865247f68fe86faa6f719f48c95379885245329bbc2c1008a01b49b553758d6e098a9b9c6ed25d94dc643a87c9049147de03086cf23ed0be617c825ea6df1b3c9a8536d91d222d29b5c6e10d6e4da69418265226a098a9b3c6c304c94d960d0800aa6c71b0c1315361808a097a9afd1d926bb1a94474535ba346232437a481fa34609223fac7f5103d4d6602384e701654d5e2d48198a6ab060c9a9c42b0c8a443a9a8c03f0d4a1bdc4649175234612048f084ff05be49429a7c6a50df14b7e01f84830492162c96f51f98d9e47e29a6c6cf053609c29a5c6d900ce4d2645f8270a68f1a8c95e92fc8613055c18492309eff11241cb45a3919245d42ac91de8b3f168c2cf46fd8dfa3dfa9a2c3c508b14d0e27f8722a683215c45c51b382ae46ca99fc5f103294cf616e869aa6771a1c39153398886117a8bcc6a7017600e417580d922f2120284dc50323bd1bf637e909aa4cf1a7c933533787e2085a99ac69f0de54a4e0319292a667232437951f9a3f24c12998d17511921bea997c451265b199c88f46fd89b21bf2995c63d0a594ca646786faa64f1a8437c52fd80724bf263fc6ab09052f4e5e28bd3034a31fa5e2c1a9034e2f12992d16708fd4c8e2d38494976b2cd460981a717694c8615d80b4a63f011c35a8492a5f71854338509ba5f6) (ReplayFast.packedGroup 6 0x1746ce8ea91b8a075c8b98e769d1b0174256928f1dae3a34754528f895a3a346944ed785d60ca441c88d5255a3a04746c6ed06e1396601586210c32184430e8e131a2a385c0968e59065220e441e88d50fb64ab470580511afe3b2481f808b095a01747464ec9840207fc0e781d703a238246d4838903853a960eb81d51afe36a4028924f1c1612cc7064e8d86e2383a72cc6c70dda1b847068e1100ba1a7c25c93c49a6b01640e8928e99f3048c1944a198a122fb250bc5cb072d14061f98405060a08041fd82030a02285c11b823f235e248450c802919f253bc18b4cf988de10141fd8d351dae3a3475283170da200e414382b3056a33e4764812d096601749f24a178a020fcc202830504020fec1018a171c260c5c11c94fc9c27384ca768d349c270b9c1758e12942f14041f98405060a188410083fb0c22080c72c8d1d142e14cc23680291c6b08e418b450187e6101418286210402184410185011cb2347450c8e0505da285c298853308da00a411c868d1c3a4e8c1438e35048e39349a58818a74708e470e868d0d0a279414793a31ca9285e70282ed0402080c50b85070a123944724846d005208e43428e1d0926138426f8ce105920a344f24a199a3a39641f98405060a188410081fd0c22080c11b91af124200a42998e49050e11bc28486a70072393450c89a1019e24b4a7f8a81090202ac43a8ce10fba53daa7fc4b1096639541608ce09243080410195008a0314041f98405060a248431082010c22080ca7f82e905d6345411b91af005214cc3418263050e5424a7d8aa2aa130bac2378d29040608041748d15235e349468c950700ce1b64a798ccd006612cca825507880a0fec18a5505a2ca047c9ce5503a406023aa80c263046e1a0c01454ff87e6101418282010406287ca7eca230051285e1008203142e286401454fba9f6141c2818d24a9f734b42848e8499bb53ec144829f19b953ee701829319b553e6a7c82a1052a380aa7cce11051238c2a79c14322c9140610082031a6a140401482371c260b9c1f98405060a287a71ad193099e1334164450187e6101418289211c6a34d4397846d08de3a3475280390db2019c2808e1305ce1abc14491e11d734d2440c45019c6a11bc75280670db211b474680390d06098c14385011d920b0467c812d09664e72280c2871c6a11bc75280670db211b47468039080a07dc1fd84b10d463ae48d2887b0906120497e84a10c5e14042bc865110ae22442a694f1820a0c5275cc0670db220b413849218c4208043088203047200a4236846f0d0614cca798d351d1a3a9401c89211c26098c14382b3056a33e4764812d097e263e02e86cd27c924862368e8d00721a0c37381fd05ce28644c7850501a23ae44908ec929e20a1c14f870909da33e2a78c46d1d1a1abc173803908de3a944f382bb19f212cca784921924211bc752846d1d1a12c415088b51426279c41080ab0fb633e4a7bc05d011d53cea7994eea9eb0a849b654f385d2288aa78c05d284953be341846f08da53bc1758a22a9df08040fe8d251a5234543538263050e0ac415982b51a4233346988033097e017436686f71192233c8ba87db090602442c581cf03ae065468454ed85d23452a74c2390402080ca748287055a333402280290d06098aa74c203040246bc69286c9047253a4014846f0d0634a413184b10a8a0acc37b8d05199a233c019805d0fb6023ca75c11f22c953a61018201235e34940158045009e333468484bf260e1bdc2c988cf1a7a1f6c36094e703ae348415894e2a9cf080c0ff80932862047c08e8d04a9cb069c11053f38dda01ec9f954e386c20982a6cc0d50411514e2ab862901aa0824a2994d890c3213443054e18f361c4c31154df847608e418a54dd8c5a2412a60c3652981536e23684710a5953663149484a9af0c8c041813ca9ab112433281c10459534e31690eca9a311240dc8228a99f1524a66c7cd114d532e22481bf04510f8e191808702790bd6079821885e30bd41f182f0a1db107406782089e8b43b47a284b321f1532625784bd1e51531e31887530f3e240489d54c5812e053aa61c18306d953063608266a97f113c18ec7750cc61eb218cc31d07f20c6294bc185252d528e21594a2a8ab13d4a2a54bd8af22162a5dc277073152e631793b0a96f09dc97a8316a96b197ca59c44f0f5d52c631f912ea95f03b410954ad9116204aa55c44522a552a63a98350a94f0f74a4554a5908a0d3aa51c1830421528635e8262a93f11048a9437f883a0dfc3a9880b120e5222a4ec7450b11526e220949987a21172a4bc6bd04c152563bb87aca927109c8b0549188464d12a47c3e9069d523613b8316a917109c22e517181da45c2a44c71b0c6a1e7aa43c1630b2d521627a850ea9071974338548184fe48d2457c7c5115d51fe07380dd005151f619a836aa8f7185429854798a5e51de35d8494a8eb1f540465473870251c64268810a8df18fc8875465885a5192a36c58302c151ae14690aaa8d309fc08a8314a8cf202c44f54658c7e5132a31c0eb04220c1417f81810d7a0992a30c18306d5517e27a854ca8bb01cc014545987ba02e2a28c2bd28a1515e8c5854ca2c310fc1e3845ca2bf1134a2c50db8dd2128a0b3c167155f109417942278cb206bc24d918d044d24160b48206920745841a842d3831e))) (q (q (ReplayFast.packedGroup 6 0x34941f986110802187469e836f0b5a20f26cfc6a7054222d441091a3234a232484d8d2d09d64b946948839896248ea0b2c4ad0df5033637291b0817b3444003850100560fcc2028305025a02f4066883900ba05946ab8d67062638c414986d904e2541441384b323463a2412380531c21355e02e869f055a12e4a0d416580ba119c09682eb005602ec6ab8d9f1d12014c0288e111b2e08cc14f824710322074410800b0fc21f6c06b81650115367e09684b30b1d355e34f82ad09721b349e548398056355c09682eb1d420ab46cf8839065137161c48e689b3f1a7c31082010c32184430e820322ea468c1238e0f235e3a0428484bf0901355e17586210c221b948c984ad099214cc6ab8d9f0626367450ace891c4a0ab450a4d9f85d6356c6cec5091881355e096858f1d120ab499492c8819b02f409682eb0a02033428394fb1d6a014c156902f19bb4f845f4c81d143320ec19440cd8c421844298812d05d601fc1f98405060a033250ac05b0d9e541247cc4ad0982505475040cd82a22c0205ec12d05d6001c280802b07e61014182862103fa184420080bd047e08cc354829f2722206441087db0f1a286429888f908ce0174a12808b096612dc7428ec100a20dbc6c9834b16fe30b40668165001523e631086110a620a7c354939110421f6c40e87e1103208cc09682eb00fe00ac1f98405060a2fa425688f9011633740a594151429337601581fd16022b9c48f850729f60334028800b02ca364a47cc00500ae036428388f897d30a7c354939110421f6c40e87e1025a0baca1292c9000a036428394fb1ac63a742669414943302f414f86a9272220843ed80070a0200ac8cf8a19284a4b2402e805b1773357c1898e2894331e3414f86a9272220843ed812d0056285402e84b301161e7474a80511b3e1e4c0eb8e7a942b0fcc1758405060a0fec3c9845b065639a247ccd63282a3a72195c455186d02f6175850107e610141828201040602f419588f9235e013c12982bf0f1a1844310853303fa18742d68a15185a2e0461e875302e2367a50ac5091cca3a546c58349186123e603f88db8f260b1241fc4810e7721b4047432b817a0bac03f83f3080a0c141958cdd17e10cae175850107e6101418286210402184430e8203235e013c35b853306561ceca7185ad17e20a4c7128d811c7a14242c98c3c8e770bac7108e6505262862195c2eb07e60fec1cf82a908b611545f440bd85d60fcc202830506560aa45f88007056a0c4c195812d05d601fc280802b1a9a02f405d883f0faa1f7c06c85091c16137c39d483f80ae0aa4015808f1d4a50c239dc07f09fe051c2b8432b86560ad415c8e088657001c36d812d07e61014182820104060c4c941832b235e51048e083c1095a355c732858f8a1245e2195c7931c1102f61f98405060a18843088531029640bc2838b00800f1404009801507e6101418286210c320fec30884010c3a23e418b8007050e0cac14f82ad05521cec05e8e171d9a163c73b473b8802187468a8d311a42163e35b86e12502371205ec6110c42140430c861d11f210141fd8317000e0a1c195829f055a0aa42c78533063600ac009801507e60c14096873b1bda02f428494fb27323a0205ec2eb160202f43c98e64817b0bac0ff8bb903fa2e040fb86a7255a236446d87e3234a20fc05e84848e771cec74486a7255a142425988d391b24694240473b8da2119c175870b0dc236747048e650d6e1a9c95685090d36234c50a873b0f7d367637084010c3a46fc9408d9d0d6e371634d94e30e95367630c84990c3a175c7058da91c3614242db8c3e8b1f004c00a84010c3a014c708858f1c110cae0038287080a0fec18b86110c32188430e88f90a02004c00a84011b3a0cac23a8dc505420a7467a8ce50b1f1b8435a92810d361e3c3a5432b9b3a333417583f3080a0c1428083fb063637d4015862103ee07f4308820303fe14cc67486a7255a142446c88db17022ee43f191a5107e121408e80bd8c66041408f80d9065602f421a84130cb20894407880310ae163c1034d9d87e61014182850107f60c6c3108611008e01142998e13185e050ca7d8c40985f080c0ff840507f6047418d483d8b260d2c6174007880a0fec18d850107e60c1410181ff000e20f40158d9d1cb2333402380451a4a384c68a86a706524784746d1a3107139661758329107223548d192ad048e37166e28053008e336a6e2cce9008a382a6cec6210c2234e467e82eb008e14cc748850917da027c5804007880a0fec18b831b0a0200ac0038e131cb21aa48f0881d10760ca420283fb29d60c6a003c40507f60c5c18d850107e60c1431082010c22080c0ff91af0a66001c41ec11f0239001e0278203040246bc01581ff000e36746e28e8d05d60ca441c883d11aa1f6c956808b1b16073c0e881d71b6a399476bc38924993a3669284b3251d37161018201235e023c3ea87d722ea20ec19482eb1a4a34243538c7f1a7a53a43c68d309b3b34e474882eb0a122fb415a8ecd097e4df2003c203040246bc0028e8d1b3a024c3ea87d722ea1f7c41d80071a724a9c748400780b20174003832905d6349469486a70dda12048cd94fa9b3b016402e8203040246bc0ff81cf1b3a001c0e281c31b8a0e246c781d71cd1371602c85cd000f1c2c6868db505d614240034d9d80b2) (ReplayFast.packedGroup 6 0x11661f983fb08b133c620283fb19e20c6a76ecead1dba15146b84f6b8e52001a758cccd1a4239a47328e0900ba1abca124ccd853e0aa4704432b985e10141fd8317185e001c35887290e4a1a1c20283fb063633c438482b9199a374c15a8cdb05ce0caa67ed1dd01b133c62b4916499db10141fd8316865733941f983fb08b60caa674c031005a3452668c04f298130be4748ded0f12001c387861907f61eb45f4c6db0e71247e256823707e60fec200861d17d212cc75086db0e12470415f878925b238a4734839508b6247c7584be9895a08dc1f983fb0802187474486db0e12470415f878925b23894732839508b63a6448fc37708aa2912474c007080a08041f9820311d22fa448f8aef235e0bfc5cf4aef895a4b9457784bf09723b82577cced096233a248fc00717d21c3c47484ad1ba6101410083f30406317435d91af05fe247c6668cdb19e20b9c01b82a127c212d440e8ced0fc2505466880bd09fe1caa48fc3f3080a080c10088e918ba46bc17f8be9095a374c0ff82ad098212e4a848d2d1ed640bc74e823305ce4f84a0a9301103220840a58d630b9a1f6c48f8aef0176015c6de936528612fa64748201040630bc5f491af18bb317425f84c11d09317667884bb19d12fa661788e91ba631746668cdb19e20b9c15093e102622fa262ec2ad098254246968cdd205d30be47484ad1ba6001c62e8cfd097e12e46178d151a4a34a401886bb0a3a4bdc247898f1a121694a7b8d051a7a015c9fc81cf03a25432617cc2f231f0ab431086190c2218747078ea90d4a4f84364935a99fb31746e98ccd19fa336c36486a505424d6c9f04c5d91d212b4202820107f6080c8d78c5d19d212c46768dc5931e0c6a62ec203040246bc25684bf09723a04617d4fb131f10141fd918f06e123a66e982010406335c15688e9235e30bc016812d18ba263c6e2805d011e1f6c467927ca8834b149f3c5451ab549f66fa92c51bbd263e62e898f080a0fec268918f2325461e02b80592336351a6e2c12d005a080c10091af055a07fc7548e81258a1a8c46488cf22ea1f6c241903f011e162c0e7805b00b24e8c7148db91b1e070c0eb8dc498bb263c4748c5d19ae374c6178007040608048d78ee10d461c3c096802d0d7a0ab406694ff0d9e38a41898d5f25921f543eb91751076120419484ff24f93b860668e8098bb335c6e988e9185e04b401682ad00ba4f6243bc877279530be6e98007185e542a5cfc6bb29c523a64c78dd319ae0ab43778007173e00b40968c5d11d2134460b918705913176366805d27ae023c3ed88cf0dee4c0c34e86a11c16386426e851d0b4a123a5cfcdd3055a34543528031173e5404617c11f22ca53da5cfcdd3055a033469c8c2f0d92047c37b92bb29cd263e6e98cd7055a001ca84898f27ce542c68a86a50062539c3ed88cf0dee1b1c36594eb2881263e6e98cd7173e263c3108611040608045cf91af0a5e001c35e8cd71ba654241568c5d0e1e1c9c16f95110fae20ec1948dd298bb374c66b95091dc22e7e6e98cd72a12543c6e648e9855a188430c86110c3a383ca0f88e900b6015c5dc8ea8942b3a049eb8e0a931f00b4a8482ad0dde18841008611040646bc29784f1131e3a0474285370a723a446ad83131429263e0168b9f131e3a725cfc237005a08040fe820325fa141495288751502303c5cf86cd0fba00a4129903f009e31740b48d8e8197032c0054ee1aa1e11bc1568201040608dc8d78029009e3b847488d8b237200b446488cf22ea1f6c81f8501039e48cca894ee188de00b41568ee11192233c8ba87db2a2a4bf481f8501039e48cc6de4ee1a58a4c0c36386cb29d63b82a8ac201040608dc8d78029009e364c97e8d8aaa2708041018da91b7a46bc97e8db4aa2300b481f92c9011e073c02d8059246636ac1898d46aa1f0ab466ec2e719b9539ea73808f039e0164a86550b855a4f9c2378201040608dc35e91af00523494015804f1a12542ca738501039e54369198d0caa171f543ed9175119e31fc96293031a7a34e436586cf0e1e350468c873f240d4f9e10082031a525404366805d235e4f9c6925509826604b469655019a2a34a49ebc05d27ad53fe0169303119e1f6ca7ec08f00ba3792a7dc40507f60c6aa7bc127025a3412a77c15122c953b60339128a9d7172c25554e985424f82a71c51d012951061568d411c36507c474805b00ae3b8472083131ae5506ea0d86e70dc63902a0dcee10dd638e29e5c05d09414e8e10081fd009e0652953c70f240d4a3e1478e04a51b1aec73d5233840207fc2e681c4a3af1a8c3528e4900a638128cfc6cb0df145e612c82fe8d2b0804101869524653a9635d84dd1cf714742494e778a5e1c9a72cc20104064a32709ce4d0a6e39426cfc51d0e5136763c98e44987b206c0454b018f1a0daa003c0071ba520f609885051601001e0038df08a0301640e8808a817b02ec09180d8800f0fcc20283050a02001c05e8cd7107a011c6ef86110c42011c29982eb1b392e066f284b11bd9027604e8b3d813e2c040988de8813b384c02380450086367c0fe8b8117da53e4189809d167a05a40b58c2d0ebe30f204ec09d23ae2c02709c047008a010c3c68d9f83fa2e041f98611080218741b785ad185a05c461e483d805633340238045008634947098d151b3e34c43c68d091a2a)) (q (ReplayFast.packedGroup 6 0x2da050c92107e61014195883d008a0bfc05280a1013a374c4f38d111bbe0b9ca74881d107613ac5f58b8125ca263c67c8d4a93cf01146e64921865620f402280a51ba60a846e6483d814a374c10182010052281c341809d065613ac14a82a1055602d472c8dcd1b9e376413283bf250502ae5c08dde814b37b4050c09d0656001c20283f30d6213b438486871cb2011417f8724813b0cac00386210c2202ac11c8ae50a5e028404e80a503363ad2052c32b015608e4572809d1d0a34b405086e71ba6001c1008203014a0c4c9418d63024620f435e804504ca00a42378e9d0962248415583c11cd9248610081fd03fe26344db891b13e602a44a8892113f2176c0e289fd034e36f2490c58b02d64e8c6c9483d813a34b46e980ab014202941898d6302460cac11c8ae51d0a001c38786210c2214bc20283f303fa187417f8ed1205e0a844f38bed0086282c5f584770e4e2fbc35c85ac814b0cac055823915ca0274696800701421c3c31086110a5e374c202820107e6080c15b82b305fe3b4405280290d061c9a052d02f1cda0fcc0fe84010086027c6c98367167a0d145bf80d115f902763108611065602ac11c8ae50a5e374c202820107e607f420082031a2204c404e828705760adc15982ff124211bc0148043013e02940518367142220f425d8e771b162b9c56e816915f920f67448e1105ce20f2490c9211d123844750850500720b9c35791e1095e24b68b684809243188430c86110c3a2be449092fd254a21d436687c929d2383a490ce811c161b349ae94e8813b0cac055823915ca0274490892d15f312d425d8e80925b248405580a10e5e0cac11c8ae504d224b4740853926c924b61018201015608e457c80291ba602841898d1102621884308832b15ca14bc282814d12592be64908dd3013a001c05586210c220cac11c8ae50a5e02840cd83131a2204c420283f3008a0bfc57c92fd10ea1f24a748d4d0a723832490cdd3013a001c05586210c220cac11c8ae50a5e02840cd8d110262101410083f3040611bc014804505fe248457c92fd10ea1f24a748dcc95f301140fe8e772602282c5f54921897639dc9808bf0813b001c05586210c220cac11c8ae50a5e02840cd83131ba63444202820107e6080c7448505124211bc014804500860bfc7088d9705ce0272490cd670a723a820cdc70f0d621c8a050c32b015608e45728dd3040207f457c80a1050e0adc1598921161e34546988d391a4a348401f86a509764b1446491752346120c12491d90b160d0c684804303352c3e6e9832b015608e45728af901420a1c1598921161e2ddc9c98aea96ef18846e9832b0156184411c8ae50a5e2be405083f3080a0acc17f828712422c3c0038c3925e12c3e11c8201040611bc3768029014a464a490cd2d1d0a3af475a902f28721b24351935a814337a419580ab0472080410180a1008a00a42378b0e8143374c19580ab15f22484310861104722b942978007080a0fcc17f92f10056010c9d786ed16ee04c4746883d0142464a746ce891c164c0493e8e8d29d12dde6988d2509762dda9d7c6210c2214bc61c53019d120a847054c39a75e4c04282883d014230e425784bb1d414c069808e80a5e3080410180290d061a44393492185be24849788ed09243011449052f1a9824bc45754b7783fa34546988d391a121abc15086c9260e4b1446491a309b209240b88b76a98312649d7939385ce14dc70b4ed19a5a0b9c8174e77a9d6349257cc32b09de2be2587cde91bca2bfe29b8df495f302ac370832b05764c240034af582da531a48ec16b1af502ae6769507123a0cac0558de5099e5052055cdd3065637a4a7183f3080a0bfc48e94fb0c42184429794c11a22377c6f684bb01552bae31086190c22187469482e71c1d2b96100820308da011c014491d9cee0fcc20294e305fe37a41958dd3000e188430894f719da53ec48e852f015612d42578e88815753e409881fd0156282c508809f2726377a508cb0f15d6035457f4a0b814a02845728af901aa2bd2055d4f90262080410180ab00512476a7c81310402080c0238029141602ae5088dcd05ce279c055891c942328441738dcc94170fcc20084ad096a51dc70885a50b4e0b9c7688d9706de0d2c50554fb800e0fcc20294e305fe4f82a7bc4991a323454a7b8d3127c24ebaa7bc28929df1b6403384b5283a4d244634e7787e61014a7182ff000e1884308846d0d061a4473b54eb85ce382aa73c5391ab5538e6f48203040246bc31086110a5e08dc1958045005253046e98d110406080411b8045005246bc6ef81310a0a12bc4968a81015627d46e7829509de37b2a60c46f1bc9279e100820313ca279c01453ff85fe1c9a61ec7ad0e7130be61e93fe86570cac617840507f653bc18d4adb8bfa2b6a9d7d3af1a514f863589162a75f14dc69c53659d22356c1898e24a60314dc74852f78f26339295cc08f24064e7a93ed3af1c153dae02d92b9273d23a69278daa865723a41958dec9b3f08040fe804f06be07c40c94d4f855239c2678ce391c5215146a74c358d624cec3844459805a00cc692432b87e6101419582ff185e10141fd831709d24702195cc2f000e367c1958f6b19e21ac46e9840507f60c5c18d86e123824e643848ce9057211648ee8eb11b9a34441738455186947766ef84b31bc9) (q (ReplayFast.packedGroup 6 0x4540658ea11c5223e49a640cb800e01540508467019624a66988e31005a1b649ce40cb800e0154050807f03fa23e49a68e1d1a3236aca0f802d1c062bec49c8aed011e0b343e987d71b3e20ec6c0832902aa032a47cc00700aa028441687db011e00b468848c591f23ad425c8e9c835b34c46868d191a8212e4462400b9ae2002c0d68ea11abe393404e8d291be2150c96487d3117e4c1471487d710761af4003800d014227b246fc27915ed150e2608e9d095a12fc34a8e80835b37c40058d71000e015400680a1013a06b425c95070a8600b404787d30fae1f6c8f4883b119e2bac46f89291ada3a94a2048df80aa01dc6a388c31ae61b346f886bd003a0274397870f11be481c666939495d7001c03b8df10d7a0034050809d0a72151446f8daf13db09e4131891f85be0ca246fc0551be21af400d88c3123e27b4134941b013a37c47428ebd1d8a1c3c46f92bf1d8127b6134941b001a00746f88ea51d223a6438787390ede481a48fc09d24bd150e36684b9013a37c40fb8d05123e1f543e9917523d2128429f85430a7234b47528459277e34923f2c4ff04671a8c24041ad800e015400680a1013a37c472a8d31005a382404787d3117e06b46df80771c621b6447041ad9ace34c400380a1001635c403f819f00fa37c40068e090a8a3b3402a86bd035a0b7c13c8262835b37c438780bb005a027467a808e801735c40038055014202746f8840507f607fc9058ce91422023c3ea87d3234647a45758467062a09fc03b8279001639547088d311ace36fc119942505ce02ec3e08673176606b4250400b88ce02840038055013a33a404787d30fca47a436684a1173e353468a8da9017604340d681af13da002a5cfc0a1013a4f5a575cea11c9a2bac45a8e0c9423482c003800d14222e7c25c8e099b7a12dc75a4b9f9d4234a426084bf1d3a3a045cf918e9b7b12e42598ea51d11367620283149b2f13249464d859caa12fc7244d7187f6001c03a840500f60c526a7ce311c724b147124ce189921a52582cd631b7a34b4716891f005a02ec5824ccd8d421cfc6b8491fa592344234ac51d234d02766f88287013a39c434a8ce119b6001c03d8287013a39c467086bd19b6001c006826305be3334132835f0d2a01cc03b80550142353c1568d971a6236fc6b3802f03a202ec75086bd0a8a14e47668eb50e1e1c8c27f851d01b2247c3ef94749a9f02747388695050e338466d800700e61af4006826305be3334132835f00ee01540508a111c9a354c6c28d1d1b5e02ec2a2802f03a23974046870f19eb1f543ef934301b133866708e55054e3812670c2ad053e3842666cccd055e0ab47224ccd9a9e3952195c3c107ae071a04ecccd013a335c370879319c20cac70e4ce185260a5c7224ccd999a0a1c66d8007001a1ac4132879307e610043c6836b261217c42fe93a299b7012c7364ccd813a33346708cdb013a0a7497b4ccd99ea38143c98ccc99eb0a8c14f8d9c99cb339473b8e0899cb339473d8cf4904b014441247c78f8e4aba738c09d19ad382673882a71c1139de1578e769cf70a941578cda9cef33d41518e109cdb1af417e826293f324a44fc85451d7902767368287013a1b842779308813b373c04e8dd90522374a736c09d1bb237b41558dd2813b07cc04e4e598a46486a710d165027e001a04ec09d187b00340208006931f06541b749218402080c4c740a58402080c348869300510276490809d00da1e4c710409d9242029414380b5015e027409f8c3d09de388261ece59050e1014100861907f6080c11c928100520c6c3488c3c9c4353e472a928f1c39248614386bd04c60bf449040a5814a0514490c00700da1e4c49040a5850e02923fac6ad06961fd26c9c79306d52c160d587d284db0a4c0ea83752862480c1364afd95fa03545824d39809a147c90d4c39880a0fcc0fe820301f603fc025830097df051402080b297db0804101823900f600a25f5c6af007e2e0690091e096ff0abc0ea80928cef0a3404741ab846a1f9445f827104da043433b81ab00152dde2fc85e509452cf614684c10d9e4f52587ce5923252be632d822491f312dc47c4ae78d3e0a6c37b4a1398ba4f947424a119caa12e47264a0b925227e629d85391d5124a631086190c2218746b191ab0a6e357a490cdd31bda0a546e74825840207f493546958d2a38741568e308d2b0a4c14d8e54879b4aec884432b85523882127c825273d02ae17583288143001c6e98d11024604b46a5806919ad001e04e832b09d6001c195809d107a02841f98405079a0bfc1278e5904a208dc34a89210e3e1a6c23782c101562a3a1e6c0070656027441e80a11ba608041fd820313f208dc35e804505660b04133802908de24a41e680ab14c20c94509492988de20f41008203141602ac4944a0b880a0fec0a1831493f3001c195809d107a377c6e9832b013a001c41e80a1050e248468884ff007237341739439103a1f8405e89f8925b00fc357892d287127e6a798d4a9243001c1958921013a20f4050809f0ae1248610082031242263e3418685005124861018201124200a43488007131e1c9a4f3ce170a8a35324c7c0070656027441e80a1080a0fcc17f82b3080a0feca7983149243001c20283f3046e1a4c9ff483d8d76011c2708e7a8143027419580a129e60feca6f40a589d6) (ReplayFast.packedGroup 6 0xe44926492982da092247cce171c36386439fc70f0e7e1ae490348c583fe047c09981292432354a40dc787001a206c08f81330252460a40dc787001a06b4065809d1036023c049805b00b2073c9198daa9037002c3c3804b0092013400981ad019602743ed88cf1036231402d8b3c918b1f6c46787d522ea11bc04e8df11c4a353c6c0870f0dca31fc9818e3d0d961ae4720873f0d35206e7058e030d4650323c3c1ad019611bc005809d1be208041018bed103613fc29488f9118a24a404787d50fa645d445f8a1123be382c712823711e200a403a878692530804101805500b600a411b8e02918b002c0d6881b11f2032c2378bed013a24a446248f99be207f4101811f026603e447c916d142124a66f8852909fe02743ea87db22ea233c8ef941d1c49206e065846f17da06b4005809d03fa080c080921b05be047c40d88b510421f6c462c08f00b6373a40dd21b023e37c410181fd02020bf42378bed013a380c02d8928835b032c237800b00fe02746f881fd040600ac0198031005e06b45f681330f9214a408082df26f91f267058d8b0d7a336c17e826706be0b32065c00b1be2032c46287c9005600cc018802f103628562948dde903707f4101810105fa382c6bf86bb0b4e125a3e4c09d1be207f41018aeb1766206c08f80fb1cb203e45dc82df05fa21d43e4902e90372ecc575809d1be2206c02e808f0faa45d450a8bb989fe08cc49c4a15813a017404787d5234645d46f880c703fa080c08082df05fa22d450a902f1d4a382a40dc09d1be207f41018e9d0a4639640a081011abe0b7c17e80571c1a023c40d88b497672bac04e813317661f54a7e4bb38266031c04e8df10c4207f430c86110c3a080c8ba91a31766377c8ef84ff02020b7c17e88b5142a383a5d9c133013a37c431081fd0c32184430e82030d7614a424b81010b4a0b7c17e88b51c1e386402e86cd0d42503c0474aeb9be21c3c04e800d009a01240258bb915d613fc0748bb322ea08cc74089391c1604cc9eb4bb980960124006809d05be039c5d991a3116a37325d9cbb3040207fc3ea8879011e024409381cf1bca1b3425085af22ca07146a281d11a8d2ece02e805b00ae2ee2575c04b00920134063809d03fa07fc07f811f15d61f54047809300ba016c02c81cf1d02363c7068e291b721a8ca178ed71cd12bae04e8df123462bac6c58e0b0d4a0924393834b0d723a52575d175013a1a8c50a8d8f1c1a50bc63f8e690f223ab250ac09d03ee0174366808f0fa61f6c8f488cf142a1282462c09d1be207f41018e4d00ba23140d6808f0faa1f6c8ba91a3119e23e4508810123ae48ea508c4ff0a4614a472891df1c9123e604e8df105be0bf445a8e04835b07f410181ac918b01746f881fd0406047c462802b006603ec2948e48918b047c04e8df103fa080c46280fb1cb203e427f85291ca20b7c17e8e4923be381443a87c98f9222d2462c11f0d9a031c04e81f703fa013402591d71c92381446280ff05be22d440c882123d24694250848109ea19442ac93be918b013472486cd013a37c42918e510b464c0a065c00b1be2032c08f88c51c9a397402e8a11005623e2508ce5d1cb2384a47cc6cd018e02746f881f703fa01340258e491c0a14dc728852301fe0b7c45a8819104247a48d288f8918b047c6f886210c32184430e81270266231450891ab1d7a3964006916494231b3404e8df103fa284449c921b01fe00ac026804b05be382c352936c94231b3402e80c7013a07dc01992c51192231c8ba91e911f312842a0853d277d231604e8df103fa3aa474e85231cb234e407f802b00963a0416f8e0d258a46a445a40cb8016027410081fd03fe33b411c88f9118a3aa436480cb258a1a8c46488cf22ea1f6c241808f0126162c02a8059039e36e40e183891cd2075c9388d8e819702746f8820104063a04236804d0052032c02a93d4918b031c04e8df103ee07f4101805d0d9a023c3ea87d30fb645d48d191e9119e12845088aeb142a3a444628529116a2e7e16f8100942b194436686a3272a28542404aeb8ca21b34063809d03ee01340258e911c2e1a8c9d39395142b13d49d94a11813a37c42a28537258a4f5c508804d00962852508c93903fa080c3c380fb020205044f6c2fd205d24e629185291d0923e611c809d1be208040fe8203005600cc01888c5019615143c38073005211b450a82fd0202148c29b8e84819718840fe86190c2218741018e0f01963a02462c1fd04063a440658e168f0f07f41018d5b019635320d6c02b0359150e0a09164835b00cc0188e491c0a032e29482fd0201002e04e8df1000e028400680551ae2002c03980cb0a8606b468c8e291c7200b429b808f1c5a1f6c4678ea51a9d06b604e8007001601cc0658df11ae2150c462807100aa028436788f9005a34746948d0d035a53b489f86a11a421e1c69e48f9800e0154050809d125123160038055014234c47188ecd005a4ae22a1c007001a28442a18e091d41150e25c8542819735c4003800d1be2032c4628a111b7a150c75048c58016001c0398d7100aa028404e88c511f234a4714802d1253502404748f9813a028400380551ae2002c03980cb118a0034688809d005a023c3e987db117e233c366934d013a37c475293031c4923164948ea08197002c6b8809d118a001c038807300aa))))) (q (q (q (ReplayFast.packedGroup 6 0x188620283fb08b103a661e8df1080a0fec074800708b301b4034831483ef31fc1a5937082971a1c39240e9828a3962052c00b19ad028601f86af23c1002e6f880e90142052c00581f70dc212b4358870904f212b400380a50e46149c291878683ef37c400580a1095a1ac403f8ced0db623849f08709118a001a0a5c0a1095a11bc0748bed080a0fec3109415062d0286074800b080a0fec050814b08de2fb49cc8314814302840a5c14b1bc902860508dd301d2002c04e8df108de2fb494484590c42459408f873f1bbe11bc5f68203040200a411b81f703fa00cc04787d50fae45d441d95050ce6120427f891f020107de0fb8e248e7f016c02c88e88c430fec23780e917da36720fbc1fd0406380c0fb873f17d5116623780e908b107de7018e2500621cec9d340a1813a03a40a58007014207dc3104459880a0fec22c462180aa007474e8bed00f201d458241f7800e0074074840507f607dc22ccbed15d507de00380550142052c005809d1be234a4470802d011e1f4c45f80551d524e7c71480731415052e005814b005a00bc0fb845924e634220fbcdf10016052c018803303ee382c271852683ef37c4074814b006607f410182fd142a04020a5c05d01d2002c04e8df103fa080c0a5862103ee236c2918e590282040408f82df05fa279c5f5881a83ef18840a5849901d2002c67689f91be2237c11c80c70402080c0ff8073243200a408f846d15fe017404e808f0fa647a43ea917503ee3af4742902f0da24e9c35784a109ea15049d948df856a336a310c14b1ba637c400586b1013a1c3c39187250a460b7c17e86211be214a4291805d013a237c18988f117d6539c74248f18266284246fcdf10a52148c27f805d013a237c0998e2d1272509c8a593a691bf01740478beb0fa6389445f94268c4301748178133011e1f4c45f85391a9a0c4ca138e028c230074908414b800e37c400580e902961844038807300361ac436d801d0e1e1a6c02e809d0142023c3e991e9117e1ce4a138dab11861dbc7204611880a0fec18a800700361ac436d801d0e1e1a6c200861d0c221d2c3ac93f724161c92308c01b0d621b6c00e92868297052c00588df0c421864308861d11e246ac29c84e91d7923c629b854509d2358a46fc00700e633b20a5c05d013a028404787d3117e001c005807f1be2238447c88f10142001c0a588df13d923e66f8800b000e238402e809d0142023c3e988bf1ba603a435888db11f227b4370805d011e47044f387d52346126438482b91d624e943c68edc93db1264a138cf091f30174050808f0fa622fc00388f180e637d49cf8dce91c3006c00e86b10e1e1b6c34d87390c320fec8e848db89be4a32462c79305fa0b1239fc4ff173d03a620283fb0e7e03a418d481ba7ce3a423e4c1ad03ae495441040e9801a001c8b280e701d21ca46f8473f801600340038df10d621c3c39f47878f0e12cc25e8e9c8f0f3a0425b8e848e7f1c8c07a87248a871abca1741ad8d5e4e3a065c4d311b64c22005c07f1be210141fd800b019612b42938d851bda12e426084bf18ba24e474081ad001a2bbc6e241ad88de02746f881fd04062fb40808e2505be0bf43678e0b11c200c489188b4819737b4005807f1be207f410180cb08de06b42a1802b006600c40178bed12721f240808a1313d9150e0d680cb00161e1c478873f0a8623c4237849917da01347708e848e7f002c06581ad0f0e23c4237809d0e7e2fb402680490096392447c811f024e45946ad473f8016032c0d6878711e202746f8820104061cfc8d78a13205e394471686a510351cfe712873f00b639246ad8127118a023a509c6bb278123c66f88939013a003402a807b00ea486c478811f1b2e023c712940b1ab51e1e065840507f61e1c5098aeb80ea0c52478ce5111e238b2509c787035a002c2a1c5431c5a016c5094543880a0fec2a1831494271b3c50948f19ac6049ca8188f09427027420283fb2a0a0c52494c127011d23163e987db117e233c9a68d4e9037016c894473f80fe04148b2873f023e05043648e2d00b6284a3c3c1ad019611bc005807b17da0124462811f1ba6049c3c391651a891e1e575811f08de2fb402586ed00f61a8c04e81270e7e206c36488c9119e4c1c8d187db125202448b2878695d701ec18980cd1ca228460938d62918b0274065846f17da002c024804b0d46284403d81ad00fe37c40fe88c50faa45d48d18bb915d60c4c066902f116a0b7c9fa4aeb80f610141fd831b020a206a462c46f17da012402586a314221bb403d808f00ae1e1c189881ba58a1cfa3c3c057230e358a39fc6210c32184430e91ab0a863af20d6c0cb001602740d68787001a0134024804b1036231439f831311f21a8c37d8a11801a2324467917523461f6c241808f012601640e78929246635da494c9291d9123e60ff8e0b1b161a9474886c90dee232446791a30fb6476404985011cca073c76b8db48e7f003402688c500960124237809d1be223e47058d8b1ab61a9402b808f0faa1f6c8d188cf04921bdc1a586cb0d923a5474c873f1d2123e600688c5009601242a9846f00fe02746f881fd1422477c27f814f01fe0b7c57587d50fb6468c46788b5258a4c0c6bf86cb18fe23e2575c08f00ae352a508c1ff10ea45d43ee88c9011e024c981805700b2073c3658d471ae6) (ReplayFast.packedGroup 6 0x9640c3836c85eb062c17a4b6584b24872595d0bd0f3a42fa563c17b031600a252ac6350e36371247ec023023922be0e4822c8443031c4f640ad844233146378e41015921961ff83f1080a38a23ffcb65035e2caa3e3c3ff07e20da208cc119005105de0bb80288e1b08b489e81c8815b02b4386471583523fc2386d1bb020652cc7128647188e295488d885d173e17f424f4221998a31bc72082208cc71f1c63f457b893e411a285c02f03ae0abc8a842218e6a02b411087250d721af4358836d1872179c2fe81630eee2da46238cc1191a127c0d48433173e0774244c7ff10c9088622780c904421cd439b80ad093a1c0c3ae8c3909121ddc12a85fd1c12127e5b483a9191912765668ac90d35088605687290ae632dc623871b0ab241ea064c3390eb24712056c0ad019210a4227879729661eac30c914f159a088438f8721123d0886a598acd0852113c3cb8619229e1eac16a8dbd1c16247a064c0ad0e2a1c5c22784150f2e52cc08186190c8e198c89a91331c4a0cc465b8be5019213d4085855903f6089440788130f7a1f34386854c81932b2c5638cb7191a2f9466084f5021618d42ac81af03f60894110880f093a127c44388fd10ae36fc285879f0afa15ec01c80c90d5622ba38ac7151c170b546dcc42904b60c0238ac0ad2966186438a4a559b722f9238ac429089e1e5c8a782d529661eac30a8715159a247a500c337005102b622787970e6e1cd40568a010e2e1c847224a019c921e5c2278e0b0e6a1cdc16a8429060209346e99047226a171452a83a7140139361d390b89c93096c381875d091139160058acd0b8930e63ae87948b8b10a4899914f06721a6a056c7350e6e0b54214844f0f2e30e438b872300161a0435c825b0d6244cc1b682ff066e01249ee85c5243a03ec18a801727e20b3c056933e8b8b0db4107818f0b8a1e9c3ca45c58f2e1eb431185c50b1130e616a842926f20c0461c823704b644cc19c8acd0d3539066378135198938f632282189c73200c6d44e3182f600a2716c3171c420c6a714d14f267a102a5e4c10b1791389621a84331791388603992829c3b085c8878049244d386ea3883829c330ce42054e17835e087a709d11d08ad125e02684969c07007c0e44135826a328a6e7c7450d3504d609a8dce86af0b54214800b226e0bfa09ac3d51bea0f041eb8717082a0e7c5b48c8d184e10cc04e845710be218c40187ef06ae1ca46238da9026a2ebc21589e686af10a41ea8c2701061e5c227913306ae384c1088e029c27031c4f6813d175e156407b8cb69c23042c32c82249c1f0c946234e0d86aa102a705c4291bea09346c74dcf873e0f541eb83c11b9e38223d8c66708a21ec2704cdf5082a2da46238c8d0866115c42f886310061fbc6d48baf085638243228217026b113c6138083018e04d4082810b265a2f92704ccb70ae61c6c2ac90c89c0b1cdc34d4df5864e309a6e7c3c107ae0f5420a839f16d2309c64683270866115c42f886310061fbc1ea8c2701061e5c2278df5196e373c701cbaf187a17c465e4dcf85aa10a40fe80f71b9d37d616a8429127215645d7813d03fa031c6e7d13306aa0c1a62ec64318b937160698dbf8ab252126dec735274136e608582249423205c50842d388560b4a6dac1af1b5f19541114dab84aa0b3a6d4c63921d9122624486c485031a6c6cf828107291d3e3a788c09b3f1dc43bc869a9b3b0cd47bf4d978856443a6c7c2d50601089e21c82269b170a7ca124d85809250826c0c03b27f135fe27693129aef0a4c7b5426d80b609b2573c6cf15cd107620e94529ae70a84a0f4d71896a4d1a6b6c29523ed359e36693949ac712ec9524d5f897647e26adc05b227d1cb6007872c9aa71a848cf42738d5a09ca57ac41b15e9353e08a94c49a9b1954a724501805e14022c7c1230b1d351e2159460920b10644824d45805a40fa6a0c2a727ad34f601b930a9a730184138485183a6214231bc41d0c6d27b621089ec91e301bc4784d31807e4e9a696c067284d34a603c923298ff00f463f45d38dca174a20fc41f29113496216944c85a7190c1694d2180a24c8a17cc04b05f1347603c93c89a330a549824d1588de490a461c0651185344622192c6916707f4459486983fe21a2686c42704290e1635e838497db11bc5f64d0980a64d8a682c2c1286d33d6273931e99e301ec92b4ced80a648e2674c44f0e6e09ec8ae4ccda91e0bba31bc63729b131768878217017e460261ec63102d610841034bb984ee48d25d9c65f08961eb25cfc411064a115a59ec63321d924e631b8938961f03aca514b0581da4a5a0dcc449066a06e41df8aff8eee0e5a577d1cd04452bae32a81a70445285622394429427199c22887ac942313d4317860894170ffc1f7824d060127e618b831b017e51724f6c6390411279e322821692730344104491f8ee64a121f2c45126210e1602582fd04cd0e0e1c283e507051cce3858732844319648c6822091ff19442bc94cf0b7523e602d934c91e313545f748e98d7a0bec13148e1a2ea468c96f48db89ce129a462c06d057623fa40dc03f0d5e120a3c3c06b02ae078c0e4473f8dca1ce2139c34b049107de1ba8272814b1abc01f81f680170294005806f09b230f4587462181de1c8a074c0b1016607cc163400b8016335c07486211bca37a429c8e211a95)) (q (ReplayFast.packedGroup 6 0x52a23adc75b0eae2be2943c79d069d21864308456840f10643198171040d36d621c8db4a4fb106c93e8da8a12f033c84b8da8a50b014c9b3527d82d249c64028845069949ae0d78655070251c41114c51a4d631441d68c78a4d70e8c1d38c58a4bf45ac1a85257802200640575231810e31ba909c75b0d35241e31c8421120e27b288bc04f23a93b46025804906cd39465b48769198938165e78b53034a31e257cc7351c091e8600681948af7005c00680fc8373196c21e8222826b10f457c4087810e047c3d0857b026a06e472847a1810e0f44231457b87a2021a056c44d1da1021e2bd8343023e021c70792130f42445c05685751cba4132909c08708c5445e6518087810e113488b4ed19da2046c03582289d133a2422b5211a42201141b34087823e484c92b9231077e0ef42318135010d48c6909844724be48c413b8eaca46349ac92b921324be15ec7078447066a047c82387771d5a0e5c13f8b690efe071491880111f5a02bc0eb8f02a4d7495c0dc525f88c6495ea249213823e495c9098463026a497c728c3d5010f118c3d0857b1c1e0d0c08f80871ca1497e1eb9212a287450c5cf525787a2484e6468be524ae497c909844f24d62da40d28ff1063a071a935c49f1945497e0dc9257a426113c88b5255838e3fc2909d21308c52d365a68c7916a60eac60452138846484a926c3ab1fe11fc661387f1196d490e38d8cb6a4730b6c071930e8fe3034c52a8559111a1fc4a6b523596d2020c6135095a12a32da919c6b70d660db2707ce0f19452f7e0d481a517bd42563228163043109760c5825d06d938d611d8e349edb42f484a82ed1ed9486e08e94dea4230d9c8c78262a3ff1af43924281866a1d743ac8280837f1e6c8ff41bd837e06f40144c05980a482e03b8314a40310e47084e198f3238628fbc04900960db28ebcc271c830c8c6234c0586360c54373928296733c34780828f1dfd021e08f8e41010e301459c51d1801e02ba726c1051c990bd6322842b05e939ee19a844b1cf5473640891c58ffa0772718c2d3085607f4322935511661cb47188d96a357463ca038366a35352b46df519f889652528c7c3670d820daa8c3c4490729454e069871b05e1351e6a383f722a5460e0218194a2db03fc7b2516580d202ba8adc65122ee22842a686070b79452e2818d30a27f190429650ab854a42aa483c80b120d425e403883305e140ee41982ee9d7b3af4782903b0536416a847c66712552bbe2bc87fb8caa2bba0f0c7fb03c13dae3198f6a9beb37d46514f159e2a425ca358f249e2b3c5414d82a7211d235e46b88caa26f18cc2098f6b82d6081a0dcc1b919453c660dd948086ab10a41aa8f6a9e2b3c541478f18a2631a2c3488738a25b00540138194a23b110c22e5113884224e278dc2911e3543b621091308af715ec81f8ca2a17f12c479d503f87a245527bfc3350725241e483879e9ed70bdc2054ee1845a01c488f4edd8852062c07882109da302bc768804304213b5e309822c9da301040574ecd9d92339c1558cf69d93338c72382af1cad3b161ff82fe9d8301040584e4982c6392275ecebd05320a5c7864ebda0820abc78041d9884207648984eb586b2102a758c84b10013ab619a877707293aa603581c89c3709a470d4ea186360c543738e9d80da4a0a74cc04306d915ee229857a8b8b113c2e24e958eee284a728c0b71e0539360cf82309c5306941c04e0b833e08b23b4c65b23a51d9e3b387690f7e4c62602c083010a305209dc55d027515ee1a1811f0af637d43da8455015a0f5465785750aba41625adc3351ce244d43cc8e0a8af715ec3d084628af715ec1ea81b916d20d0c08f80ad195e15d405b80850aba3c2a2bdc1b908c61e5c227857b226a1ddc30c87ac969b2d341d983a918092d365a683a71671021e041808716b5239e47387549c170cd489a84470f360a023d2c7630e5e1e922e2c7370e6a17126f4c75d04aa0db21f1c56107c508be209893883730f5c0dc81fd0856060c11783351a8e0d9c3608447066a118c0648acd0f2e46ec39b8e28845f1ed40dc8183085637a47078343023e02b46238c8d195e10cc2ba855d1c9a08bc5f28e110216203c40988870fde295409c8e0b196d39367268c26837339446f484631cca06e4748c80117ca3a3688d8e809ca31ed46f48e0f0686047c05684631cca311c5d78c8d195e113c40086390866446c2ae8e11222639445f2422f845e028c12994c30f1a0b3a117c42b089a4d54a51912d244e08ba744c85d22363842740c4351c2137a61a1811f08521ed4056846315922b346578797089e15746f481fd03063a0489a8e3d17ca323465b810b09ea089c18e8cc09bd3047c1a187b5015a32bc231855d0aea113c3cb8acd05aa10a45d786391bd23234744824d228233a418080c70e2e27b40058807111636fc65b915b0e3e1712744ce89184d37a63cb8de922693a261d390589d0b08f45004e8188521134a51912d01c203c4305860f10d236f40144e7b8eee067c1cb4e778c1651ea738c42904b61d741b44e6d836e4bca734c069016539966238da9175d38f607b8e3c9cbb15746574e59893641b272ac4511ca304149964e4984b61d741b64e459b8a126c30385c09c17031c71e4e09836651b26e2c55d093615226a5c10b1a9536f610083372265046608d8118830f) (q (ReplayFast.packedGroup 6 0x4cbc0e68c790206284c0fe879707a6383c39a830f085a44548a7840b071e057476e8a0b02321a0c391442f87aa37a21e9c0ad0f2e07343338103159a4cbc1898451045a07f424f842f294610ac1e980bf229e39b2217c49f07be0734056842f0cce040c997831308a208b450981fd023e0e3c46b842d01461c143c19163165638940e68c791945235e997845102061e5c978449f815a10bc0e68c7914264bcc2158e3d093e2da2430c0f1030208421f4c4511d2a0c740e4438f871e0fa224fd2df093e31621f3cc8d194631bc152c43310c107665098427223a1144333822d071a4cbc08181fd0f2e0fa497841cd815a113c0ec82871b9e37d408f8e4107ce02b418e82a511ae414c3d582d50e6e2eac6468c5120720c541bd8fef00e247cc0e64c519bea4fbc94d8fef209616dc6604bab823e07641438df5010e0f2c5b480831e062eac18a806923a204725d5c38904fe3fbc25580af2096010c2db8fad18d605a45d548d7815a0c743bb87630be50a961438df5010e02b408f904718a21ddc8dd88d7054a394481386b704ca003c00680f5008a04747ac8f0302423e02728c2871bea0a2c81c83131f024c4c1d69230854b411c1438795209e0abc1528f032706409a720c0ad1b9e07641438a131d2a021c6288df51c7b1e2c82341e983d208b26e7c3e7015a11149964ccd801e003408e4ac9808a02ba418c92b1b9e188a3a3c57324563e1a2f9c5f31945028e1ef82cd0bfa028c950442f9d2a02b21f4c15d06810f9e62388311c1e0fa45d781d9010e0f9c1208c6e87d302b40818a1310620fa404384510cce07fc3cb932f224e08b418781b3085d0f4e1e9825301460b12217c42f24490d063a3834091670ccc419c43924d520c605c83dd07d307640438b6918de0ec40ec8e41050e2ebc5b48c6f188e3994177842124fa033c40383e920751fc632281811d210d4e2078435075a3a220cec42d1c7902b60ce80ac869b10948b040ad815a328a178d18b0a9902b655780ac85df0bbc61340ad833a02b2177c241188d02b60438c6f05de328c5648c27292632341d18333188e105c120842723ae02b4407883110860bc48a9834d018e4252056c441188e2b24a4580ad07ba1fc45b442f1882e20c4421928705e102b622084271592021c08f948b07ba394491a8be5015a22cc12f8efe85df07640438c6f188e09045d780cf08322b248eb8e65212e201c402879d106621141778ccd07d20ec41a9930d16d12d4e1998b5295930a1c5644351881e0d428f6c42d01ee38f417f8163047e0d32748c0f304252b260ce8ac89c5308d495b826e9c4b4c3c63749038a0632a220dc9030835327e37491ec993705b489d4c91902221345e74c79884e4ce25e7c333074a38a23cfc4eb253d106e20d879e97370e941a84ac999461eec0ec4a77a486311a0ecc1d9184d235e08f8573245641320ecce9111ae4d3492f81d894e70e8470948fd8042006c90d421f889e0b5413b8a1526861ddc1e4931f073208f403888fd1921076610f844f010e047c53987ab18de2ebc5648acd17ca32446468333074207648b592f716d129ce227831d0ec61ddc2f9ce25010e31bc5f28cc1191a384419983a1035e51ca10fcb9b0c72021c62c9313179e29cc53b844f023e17cc3d58c9118f2087c900880f1006081c9804c91889e0b5413b8a1507924c7c1cc83ef067a01c457c921904a20bfa2f9c763179e196431c808718b20c743bb8c9f18f2087c6da81af101e204c40888030f9a1f2c1038e45193617cc648525f810e3a4446b8103142631bc5d78ac9159a1cd4333844f123e0944382932f045a0c4c0cf82c705920e7c1ef807f251a2da2430c3a110c11c3e17f870f1c0b1af43914b538832497c103421f979e31e421c8e0516a6087c93d8904a6bb13dc311534d9d22235c9a68c2687030e941c0534d884a487a944c0c705fd49c620c816924e2241290fc445243d07661d084350c7210640b481a5120a076440088032236217c10f812708ad45ae20c820722d64a2246bc8d7184d4d1e19e8394869f0ccc1a7534384ee111c8ae45878b0e1d2a99fc68d0d261ce471a48d788c63a442208425243d1c7646b871c8a9b13d42ac854ca4bf05c492f533d86760e5a996c42508bd1e9623387a4a647069c0ee531f87920e521f5d4a507d54c661d09046a627042c5e7531182163532986c17125ef17d465e43c38786116a964c6df0d35242e1f783968f4b019c9868d2c826b10f432d844104ee0f0c09a88151216116c1f783f1072a1e9418b4e919d222eba09ac3c3087a196c09a8223020a067c5dccbb914293a467488c46a23310fc3bb91189d234b2497b8e911b514bde96492f71b52200488d930b97ca4804646530584d253c25dcc3ff17714bde6138ca3078602e28e2d1c510094b7e1d283af18f14b269648baf24624b7c97b930b26094c3e1d08c8ca61732341d08ca2a60b32346238333084236a44028803108a217c94492fd260317d464d52fd88662e7a97bc087085e118c979c1ff0f2e1144333932f02060c741168ee103920574978c30f08154b7e74a8462a593488c61352b9887a3842957c27f06294a9635b82648b031d5c2c043e79b52201c41988012236033c21083e6a51f1ddc8dd831307290f9e17783e71c222f92946c16903b1227635b830290c3218444e528982e2) (ReplayFast.packedGroup 6 0x39bc9158e2f1b2a3b0c1bb873d25960d244754d6d87ea100c1b583fd072a39ac7158eb31b223abc1bb834918a51de62568045080e0ff495087791cd6393c7158d6d0dc60c5a6b6c11f24363a0c25d8e9f08aa050c6b68d608ef347ec25687990f2e12c425a877924361e0471383730f0a49d491a88d08ef31de4371867d008a4a8408f840707ea100c3c3878506d6099c16f92352486392c729883d11ee0c12921d1fb0dea232c41d832f08aa388c73c9231049d48d634f86a123ee3b0c41e8eda906f0ca441b883b117e232c69686f50d4238fa90fc2c11bdd09be15e82b305820a1c90f88bf04de39cc71992351b82490c75184d924263b72921c26f05820a1c90f88bf056634b4719523580c65012137d21f117e0af4143923524d61b3c9218db324fa372c1bb826ea4fb0e6c6968dbaa4871b3c0318270a46b0a1c15986fb119245d491a86c70d9e490c8fd5235a43e48d49358287269149ae1598dd0a4bf1734a1d524388060ff415982bd07360e54237879b0f3208dc90d869b1c4e1b0471f8c7f1b0617343c35235856648946f380671ba148c673580671c4548ae71780671d3d489626c9388a43f0b0414388c70df637ba90dc79b0f3208dc23686c30d3538a63858e28a427101c1fe920f8dca0c5a900d109264e3b6a8fdc6cd0d9e38aa737ce75107a39ba8fbc6a30d423a5a891c6d9051234e489180a0a3e7019c89f51ed85d247828f2c8d11a3101860309128a3af01b402282b3016547468e48622a31719bc9e148398d4620e28a9c42704210d661ac9422a27f1b3c8fd502596720a9c14d9024a24f05ac8e28f6a8b8b1e5c2e2511d888a1eb286fc661088608b2865c1a523a60e948e6424b80761ab412550b980d6010c94c50b588020fec1c950a99a7202f43f08828a14f4794045509780d202c284ac02d05264b0233bc0310ced413e02d8293011d411e45285c0a0771b6490748d38a1200e446992aca07340bc86f8fef86963f2a7c9c45104590bbe1778c6e9f0331c43a98cbe8f4300643d04b3b982e2cec0428afa9eff224c3354f758c4e192489d8f61a5a619aa7a7d0ed24f6088a792c90524f62baa78ec44d0cce4cbc11681b302313c6e22787aa9d5b1b7c2514d4787823ab21e7c3cf1a8d357e14a8d5e8e5b07f43964e178872385a704c427223905e60bc8e0884e700ec1394f15884a4ce22c3c41929b90cfe19f85868ba701e42e94eff880a002c38b83f3060938d6018902e93f300fc9dc41ab9c6a27e202fc05f03553bae2169462861301c41844ee78e024b623fcc0670ff13b762e68e408eaf1d5c45b4ecd86d216ac1b34ec987da0e5a254c5fd0bd212a2748c017001a0402744ce89215a0a4c7934e8985523c6a5f1cf1f214e0a5c85a464d8c9a193c3248be29ccb169c89f4e5d8b4a0daa728c43515d5390603c84a89c7b005c00680f89c4b1bb434d44978a52125a362c75d04b61b12707c3f707da0da2706c05b11dd380e2848f609beb056c0ca4c91846e32425b2c42906022d94182435d9e2a0d7472b8ce30536387a6e7cdcf1d9137a6781904f053640e26e7cecd05520ab47394ac7958e443a648c23b060131ae35e872a98b30ba41738f7498a31ad424a4bdf8856062c0268210979310ac742836b06d208dc5634bab846e08e41654b4d82fe16b2595c6bd2869282e68485ac8f631ec422892b5045905de0248176892f1aec24b4a0187ee0fb41b749e7808605dc05a477d88961df49a348439086279c7b081211e15279e09281291dcd23f603780450165235e406822290873e1c7a7812f1dd50d761ae8e0c8fff1ffc79282991e391ffe14d829721751f2634485888f0701c40398f7e8eaf446c8e946b9885607f42f9d14f1402102a24fc0ed13cd0f9e05f804101f90f4e14a8d2c878719242dc4353802e380a187c20724f636d210fc757242507361f687ac8137021c18783d3013637d40e68ca317ca0d4c63741cd8136309a0ddc1bb04fe0e62056c6b10d721e5204dc087015a1e5c04d83d3089e07340fe8e0f085a0b542058331061e2f9410f8c6f07861eb43d586470e5e328c9858e25081e203c409810b10861f348f6854d196d0f0e3cb844f03fa383c21682d50816047c5f2834123ea042c1f3421f81360c3c0e680ad023e112c1e1821f1c1d0f0e21383c2881b10e4648438f80661f2204dc0ad089e17cc18e81cd081a026c051838f07be17f4187811f093e15d472e8bc9262642e41d0923081470f2413b92f51429026e056844f0be61eb430587ab039a0c3c08f83130f060f7c051809b0e0e15d472e90cb217242a41bb8c8c81370f7c16685fd0135028e1ef844f0f560c4c47e928f07320cf40dd80a3023a1c140118af88f0702b422785f30f560c4c18e830f071e0f24947839906761d1e03881c48be702b43bb8763089e0c740e6840d061e17ca1c7c30f071e323224fc11f0aea39747c9438f838e0e3c7f7440d884e487a04dc09b253e486410943e7823e44543a343d3839a05bc056438f97be1ffa187c0ad0f2e07343338acd08a208b49978a1303fa0f4c187842b29460f5c8a780bf1cda1e148fb430f839a02b43cb8a1302061144997866718f20c3c116838f093e103474a819f0ec637d41f3449f83fa4bc21e9c0ad1d2a073463c830f1bea0f4c21592f287a72d341f09046861f02b42288667045a)))) (q (q (ReplayFast.packedGroup 6 0x99c38382b1056a1e6c3cc82370d8e486c2ea86731d463b2c23791b18d7a1a6a339c2870e0e0ad4158826722a21b1c90d80cd046e17542a9879b0f321b2c339813319921af434d846f09e22a3a664ce7521121bec46787db16fe173c6e1467384ce1e6c30f84090c2e183c11b8e4f1cc6396c23786bd193d175614386731cce3a2c7258e830d9604cc74d86fb119e1f6c5bf8db70baa3322339c6c70ce600cc281848110ea45d43ee88c90df639cc72b8ea3026601ec04981d527fa37028a8c2670e0e0ad406682870f361e6411b8cf719de11bc376807b24361a6c34e86bd0d82095468086fb119245d467d8ceb0c3e183c8d88cf30a5a140c632875308fd39763cb873884cf03341338cd88b9f173c6644d8d8e32000c4604cc78e0e0ac41fa840309ba331a665cccb278d331e66393c69997169c72e4cc78b4a169c1b5927484cf099c51dc707056a37ba2d4c79b0f2e4b82133c70704ce09ec90d42678972017438382b1050e28ec1338e471cce39f46c68253049a20e41b2c0331192233c8ba87db0466023c27f811f025a049c69192271ab1099e51d84b90d9a0a1c2d4803306ca332c13381d723710d963518033050e36341b29151006612e436681d7198e46e641c88c9118e45d48f48dc904664f2c31785790b3213d432893849b1b1b043cc87610b162a2e41c887da2ce37222d4ca3b1d2e21f40e781d703aa36346db85a9233121f651d8e971c9612e4366805d050e2a2c43e887b0fba233c0488d45221200bc6938e8f1b1a0d941c24a8b94763a5c36087071c9612e4366805d050e2a2c6db91b91a4e47fc46787db012200bc6c6836526ad47fe3cd910923fe3a3a8dcc4b90f321e5c016812d1a8a355c3ed8e8f119e46e47499131254d33263cc87970dd60e443c04a8b91861e1474d4a3b9bc20a1c38382b1248612e4366805d08ce00cc6e482330b1a4afc46388cf23d21f6c9e58779011e168c6ed8dd503aa04b40938cc909ea194431786a1115a216442b87cb110a22dc44891390a1e19ac2a6873d0e161efc51d85f7151528ee04387531475490e35084b925791c1e3838dd09c871e2c72152318c2e11b411b86c30c1e1e6c30f8409193e390c26081330f22132c9218e3f1b06354c01788cf0fb614040478dad00aa48c2383c707019a3362918c5cd232948562588c7ea3ff0bf48ff4707a42a48c445f88c70e0e12e490a82870df5398637a940124d1372635184bf24fd1c1e91888bf118e20b43ed92150d9e1c1c14387911b921bd402d869f0d4249a47308eaf1db6130484a84cb0a4e34fa6e4c7070f2248c445f88c7242a1b3c6e4527d85fa1caa6e4d1f71b9149ae7298d19273e49aa93ad22b19d949ae75f8e9f282a3592915c053080e0fd491552698d3e1a8476d8ec319c23aba91ac6f72576413a918c8f9242948ae9dd8ea50609485638382bf1bdd47ee16f921b0d86016c72b86e51d9e47ec69993c11d6e04cc12751fba4361b9476782df00b6395c73fc12d049d1c1e3838e7f1bdd296e0e792288e0f1c0411b86b71daa48546ed879b0f320ff4201921b0d361c1c7158789072a3acc1bb8a5a8e0f47ec2598707151d487e934903aa3f747ec3c48e9aa3f747ec71352159cfe376c066823719ee1adc380879b0f321a6c90a87891a05485666f91fb87fa100c3b18377072a296a76ac79b0f3211bc9644e7f819a1bbc1664dc9850e1bd26d1c79b0c3e102430b860f1d363a0c2378c9e9af300b40178d0a9adb4d2c4634c4f91a24852475c02d025e023a458c50909011fe67178e271c56338471b46d780b61b5a39fc79b0f2e1cfa137c6e904dd1de625f93d28ea3016c237879b0f321e5c11b921b0d361a743a8877904de07dc6e547798f321e5c3bc47518f321e5c3a8877984de3b523a8c7990f2e12fc74d826f8b961e02133c6a32821033614382b3057a09bc90f8779019a12b41cd826724364f1c92e85a70ea239ac715922b1b751d461cd82670b4e497425a923507ea100c1b586e323f60ff42fa845b0dea231c45f87511c4639e4918939e8ea31d4470f8dad1b0638fc0e9834908aa2d0a3a8c067117a4e7c6e34267a3f6099c2588db71c4e399c94988bf118e1e148fb86f484cf47ec3fc40cd8ef2487c13784ad057a0acc14380cd23f6099c3a887f99cd638ac6dd8e831ada4a4a3a8c4b11bc1099e30b861b0bae01141fa84030d864f1c249925d0b16169c1b58267033a1d4473f8e431b96368c4288ee48ea30fd4201836b23f60ff41c987511c4636cc7358d891cfa0dec2db81550ff2313c0b48b928ea347ec3a88dad1c56360c71f83790b6e0d24627475186ee1d446e48d791b761a841a4873d11d649d23a8d293105622c43a885b724573abc4288d908ea30ddc9238c4f0eda1d446d040cd8ef2487c13782bd05660a1c066922aa4871b0c690522b9bd6376c7008da71ba212ec36592931bc222fc92e88c71bf61a8437a40cd80de0acc20383fd019a0c5a6b6c8bf0d464bfa3bcc26f095a497c15982bd04de487c14384ad008a1de491593c72542173c2d38d6ca4573784737c4b11bcd1de6256804507fa100c3bc83950f0e07ac95081c71ada39bc91584b509763a0a915ce9f09623a1a737c61707fa050c88f4d6da3f612b4022840707ea100c36193c7092649742c5836b04ce03bc1828717107a35b425a8ec7246a) (ReplayFast.packedGroup 6 0x1e441e98d2d11821ffa4f3c25723d2230c45f86d513ce0f4c47c8ce3019a23046d849e784ae03347138dad1182337c02e8e1f00661bcc46488cf22ea1f6c156808f182e120408f85f709fe15ca460c04509d6494a3b2d1750daa119c15693cb006630ac50184810eca1c6446045e791c6179c33e876304ae033430787970c36279c3ca8a170b5a1e8c6588cbf0bfa17dc5b58cc50f7232941e88c711f0205b46d04a17809e4eaa4f3c79104ae0fd41fe87970f4632c42fb8cc50f721174652490391c637ba399c4551949179e2f382370f321e6c34d87970f462b5a2f3c8e30d821af4341869d0daa095c1fa860f046e179c7658e8f1db61bcc46488c722ea47a490a88c30a8a366c6e18d6b009e079c0ab8071005202fc69b80390906162c10b91d48bcf095c39987970bce23763d18cb08e671b0434e88e304ae1ccc3dfc79d1da51cce38586d508ce1e5c37988c723d2237448187bf0e7a279c3b2873293cf32b49e584eb1a01240e3d18ad090e713fc01c88730901238e27486b7019a101c1fe92b323820c5a383c40707ea1c1a466c6ff0d351c763cd872284bf097c25b84b31d0d097e67984af19d5095e38e8257019a4a1425693c724e61de212bc25f04ae20be6f38cd9096637823fcc0cd0c3e183c2978cdb0a591de61fa84030ebe364a38ecdef04be1c7425c8cd88e3b095c6f34707828a0c1233dc5371add097e12f83fd00d201b4203831484bf011412b80cd04be1a0c13284ad016a0fd420187070f1a37bc737846d1bc1097e25680cd008a02d41fa84030e3a03342568045016619ec00f80b507ea100c11b92ab03e61de4a3f91ab04bd1de60668045095a02d430f8407016619ec3fc81f325561e6c1fa860f080614bc3bc9211231e1c8c18247f997de050c062467b819a011425684030c3608dc33d47a5846a1e9233dc67b00511de6066840707ea097c13286bd060919ee92992ab02c1095e33d8de1095a095c3bc80cd008a01bc05a83f508061c76942925d0e0d095e33d826704ae3a2c378c267046e1b0c7128e33019a342472b829323f5095e33d84ad09821bc412b82ad05361c749308e268e3b08dc36184a59c4a387a12bc46f093203343cd861f0812185c307823704ae342436192852436469c9e382df1c4a327c1a186c70dca13fc2c5871d0ff23afc77185a51dbe1cf43aa88e3117e496c2528dc68ff3486c36386f500b6469c27f80cd1a120b7c46488c711aa22fc948849924d6185c23782370c1e1e6c30f84090d86327c670908924b612946e1471d8ff238ec385871d24b1095e0668e87105e3a5c12b8e27253601ec678837325ca16bc2e58e931d361b2446642578d9e016c37a88c7117e4b2c1b984a504ae36dc1bd8e9a905f11bc24c879b0f3208dc36087911c4a1a6c6d18e671c4e1b1c62746f18cf611bc24c84ad019a1e6c30f840907ea185c1fe860f080608dc34e86f10d3e389464f87f9105e47dc6d18791072a399c22d8e4b06ee11545ff482f819a4a149e3875f24d11de633d8267095a033467b8ceb250a4f1c3bc86a10ebe34023bcc2370cf633ac3618e2519be185c237860f0f36187c2048c9f1a06099c67b84ad278e162c90d86c7019a4a141a185a51a021cf43aa88e511921bd414a8ce28cf708dc33d8e250f321e6c23792130d351c1e95581f306d519ee1b284bf095a1b0435e86a308ca0ff4201937b00aa01e403d806f19aa337c67d8d010d9e1cfc67f870b0cf6340c3c5839304ad19ee11a873d06f619ec417827486cb099c6f7426f880e187c201861b02860514062802913ce494c0b04267846e1adc76a42578f321e5c1374255a536285c67840cd8e0e0334256926114b5033652d826704aa03348a8870705620ad414382370dda389435e825104ae240c51d8def16fe0d9437d88cf0fb6369c02c81d50ef12dfe7238db100b2075437d92bb0ef128ee08f861f0c1e28ec0968127233614b469792271ac928ee8cd8e5292071c1c37680cd22a20ac415a82871476395c7238e532336240a51dc2370e0e389412b825100f61bb4133915105620a1c9fe8a3b12060d966d9805906ca1bea481c6fb119e1f6c5bf8da68bab459c63f42679bc2095606682670e0e08dc3618e25198e3a7a066d15104ce1c1c15882b5050e08dc12a86c11c4a39ac7518e4f0266033474185d50df5033611b870704aa1b047128267019a3a9c15a8ea322a20a1c3cd890309fe141439582fd1a55240e351803326621202066c707056a099c11b82550d8238942a980cd0c3e183c38b8dc10a5a13c44818e829b8345443838267046e09543608e251c9e04cc15a8ea3056239ac143921b0d8e44242eac8cf0fb62dfc0498dbb039e075c6c885a5233109568a8870705620ad414382370baa095452d86ed1c4a486c34e917d1b821bdc46488cf22ea1f6c3398e671c9636dc0998b7e9b83395c7458dc1026600cc2818059107d296e1338de68ce700cc84d425584ce1c1c11b82550d8638946f342558ce617548a8870705620a1c8d886bd04ae095473a8e8f1cb63b6c90081331192233c8ba87db1b9231fc5bf80930b16366c52d8dc2a36319cc2ea915104ce1c1c143879b046e38947578e83264e00cc6b188c91a5645d48ef84ff24fa3a9a712c79b0f3211bc712467384ce1c1c15a879b0f3208dc7518ecb08de1bb48d845d5a2a2)) (q (ReplayFast.packedGroup 6 0x14e43668257019a35ac22e8d550dce0ab41558cd31ab24b6c9f78d751a92499c461447b81320334189847b0baa387c15682ab19be141c71145d58132033414d82950532338c723850780d204fc0f98ac888f7347c14a8d1a88bb35a46aa82951aa10dde0348045019a183c09f921d225e2b220f4c53707a608c43fc82570f361e6411b847d1db2140c0f48ecf0d6e2a8c4668ca883d308c429b83d30ff211f476c85030932026412b80cd0dde32a429c84f11ade01141bb867d04c601a4066840707ea185c1fe8e5f060a0aac09f92191cf207a456443778dde0f4c24c82570ff232a42788099019a185c30d8e5f05560a5473c8e3b27de4b6c2eb8dc71dc616dc65a423187a61fe43cd847b1d161adc22e83d31d0e08c41bb871708f63a2c35b83d31d0e1fe43cd8799046e1b6c34d85d51a4e141c55145d5819a11ec74586b7046e1e643cd86db0d36005413282630626389c308809907a61fe4203860f1c960a4c675813f159244bc5b2437787a60ddc743447b87a63a1c04c85370a723a4c6ae83131c4e0a5472540998132378222ec7231d1d116e3da91fd065d0dde29c8d5c846314dc74941f1940e233204cc3d30ff2095c066879b0f3208dc0f882310d6e026428188e3181d0266118809907a603343c681630c1e186c2d68ec30b26308a118c1f107a61fe4066823106ee3ada118c1f107a61fe4066823106ef140c60f42318d9a02641e98257019a0fd41fe8797182e4c1c2c98ec30f2217dc22e41f187a61fe43cd81f11c0a3aea0f8c09907a61fe40f8823108b60ddc50186ab0b2611f476589090e750dde0b180cd07ea183c06385050432306c5bc859302e205ac7698bf9166e0f5c1bb445b813208c412b8d7110721754501423184ae03341fa83fd0f2e1e443c682311ae211ec73a845b1cb511ee12b80cd07ea0ff43cb8cdb1a46116c68f423184ae03341fa83fd0f2e39cc22d8e5683e30f4c3fc8257019a279c06682570aae17c42f68c1481330f4c3fc8257019a026445881f10a0a279a0f8c8b1019a230404c83d30ff2095c4fa80cd27da08c423d858b04ae07c450b835f0d7a511c76582df1cb6359c46488cb22ea20ec23f8559065107c606693ed140608c423d858b10fa17c40f8487d90fa33ec5458eca90fb095c0668cdb199e21f46994a03819a3b6c66d8d3e88f71a8c3558ed28463162c06693ed009e12649528189140608c423d873b19b61aac76d4231a75a095c066861707fa1e5c201861b09de4e3460c92ab166a1e242eb8069072e304c1188c01178a1dac6e5473b84ae033423d8cdb19f6396c02e803324fe04cc39d4a0384ae03344fac50313cf17c4607487d90fa4afa471c9f51199026604c88b187a637aa2e7c039116111f63cd8e0488b7116c22a85cf0bee301a04cc8c107a61fe43cd88e30a06141404c86b708fa1c8c484c6b704ae03343cd8799046e242434d86db123714dc76c490989de27ca23ec04f019a4dd435b82570f361e6411b847b19b633ec72d81330a6e3b6436d869b004e27cc48d80eb0bfa065223dc6b70f361c8c69b41ed8a6e34ea04cc5050a06033412b81ed0132304423d847d03e224246998ccf00ba20e446785a327f52426066890883e3033412b90b91212348c6998a031a1d0266281850503da03349f6804f07a6126412b84f103de07c404c91d5032a495c4f38d231a7e34cc68786ab140701940fb85371206346c1898d3a93cf033466d813f0a7235aa04cc5050a0603340278099015e01a4481890999b637ca481c5391a0d026606693ed009e183c04c86831a4a098a0f8c04f019a183ca2381970332349492b41ed819a4fb41e9849904ae285c1af86bd288e3b6c69b890909e207c40f680eb032d238e1e987f90f2e03346108257181e17dc3d98c1c81330fd430780991792036c10b43779cfa03344fa879b0f320ff420182370d6e1a6c37086dd072a38fc7728377180523061e987f9019a365448188e31182306c0668257181e1e5c3c88da10ea62fe42fb83d10b9d238e1e98d950c1e186c2c585ad0f1a1e446cc88e31b11240e06685030a0a366c66d8d0a91c71b344718d631a15238e3518257019a336c6cd8d870a064c9488448c19b1203341fa83fd1b0e116c51d476599f60ab472d47318e62280c3a78c228dab0dcc2d7878687a70f4c27589e711c6373c1e985f713ce03341fa83fd0f2e117622e85cf98521b521e9c3d31206279c12b80cd07ea0ff43cb845d1bb6173c1558dd48b9f30a460343d393ce0f4c3a688e30f2a17ec2f183fd07ea279c22e890311c6095c0668a5b1bb6095c0668b7f0b9e230475e876519c52dfe30b83fd045a369c6ea82ab1769296e3cb807f1b9e30643da8c0687a737ec1e98a5a95a3017401781d70121296e3c28e009477115460549e787a61e2c700490998221d4c5fb41ed808a0d7c0f69257033121ce351873d0de623248ba8dc9090611fc6c68cfa8fff234c69946d58daa30323b2c455180d1b563d98c088bcf0e5414b91e287a7240c2f386d504ae03343cd83d31d261a8c3b28ed919b61af439188731a751d9635186d504ae03343cb86f31192231c8f488c31b8e230467f87651cbd0f4e36a82570f361e5c39c86e707a6231c3ff8e270d461bca3ffc6d504ae242437986a31c950f4e4718257019a22fc8f488c313ce1a8c8fb8e271b6e) (q (ReplayFast.packedGroup 6 0x1490d86e70db64f1c30f87170aa6469c73282571bde37446be8dd50d3e00bc131400581ae001437693cc800b08c406b82670132001412b831f1d16395c71980330d4e140c099802b09010c7e34f8365063e389a1b2c0050462026412b867322ea23245738365055e388c99a86cb1c850d9612b80990462001499886728463035c1338099000a095c1cd8e8f1d9600cc35182311c6e396c131c29b0d9e04cc91a4231873608dc3cc879b01ae11bc1318ed90dca1a6c3608edb01323a3c01982671d96001412b83130462396c6b5813300ae023c3ed88cf1aa642243c58cc884c70e6c74780d704ce3b2c351846504ae03343cb82370d92098c71b8e250d823b6c1189303182e30ac46492cd0bb61cc2131c39b1d1e035c1338ecb0d46026412b805b2252396a118c23101ae099c04c82371cae396c14d86bd094908c606b8267013200142a987f9055a11f47654099800a154c3fc8099019a101c1fa823704621adc1338e8319de011468292a507363a9c182850306ca3aac1bb826286cb1e6c3cc86db15461a6a118c0990462379a131c53b1ac108c600285530ff208c4131836508fa33ea1cdc0050aa61fe423e4365800a154c3fc8257019a08dc1b28e8f19b61af41e98d271c4a392c16f8e2706f30a54098937c86cb011400285530ff2095c06683fd080613641cd837906ca494c94d85051b4e31f46e8837b1c010d960668df319b6344a131c23108de1e6c203879907fa08dc76586bd1c4a483c34d42318462098c6f78de1008a03341fe840306ca4a6c1bcc06f09b20e6c05a925303e60e5a1b2c0050a06011423785530ff2095c066879b0f3208dc1b286e50d361b041bc8e3f00de183c30d84d92556360c2d68ca686f301bc1bc82950532391c26c838b83e602d21bcc6cf0d3e1bdc46491750003426c000913e86cb38ec72f8295183d098e118846f000a154c3fc8257019a1e6c3cc823719ee33fc675869f0dca1194281869b0d82340413193351192231c8ba88ed213611fc00180010e9e19e41b28cdf2252338a1b2c6e5253601ec1b984ab0b5e172c3b68d0284c733dc36786cb19be340c03d92811b9e307a118c23119c600141188ceb0a06119467b86c90d3e1cbc38b846f0aa61fe412b80cd080e0ff4201861b11a6333c60f8263062e012c6e7807522e64a040d5879102c2340c680835f10e61d4c63242638e5e101c1fe831a846308c4022872f019a0ff411b8e2522ba098a12ad29111aa232499a423180de19f497740058132095c0668deb000a1c5c118825506ca3a8c7458cf70d4e375447887ff06f10d9606686b704ce33bc2768d0525661c1c1378eaa84ab08c46f5800501320954751838b01320d9437f80991cd61adc066879b0f3208dc34d8a0701320aa472743659cd61adc12b80cd0f361e6411b83650d36393c15489f286cb39ac1fe84030dba1b8475985e71c5509561b28231813208c412a8e830e7e3a4a12ac2311bd6095404c8de706f21cfc67f437989aa4b9c6fb42559bd6001404c825506f20e2e3c8879d1d5d0de604c8e6b055e095c0668797182e30ac3d985f7184d09561188deb000a095c06682550f221cfc76f803308ca1a7c3cb83791c7608d4367829b00b62b9c46488c722ea22fc268878b04664b2c60c8ee30e321d9a1bcd29b06e60e2c77186cb0e7a1bcc46388ed09a21db42d78cf0863f0a6c02d913e84ab08c46f580050d3e1cfc26886ef04ae03341fe84031cf20abc18f919b04aa0e4c6e38e3b18020de43a8431f8dda1ba471d86d71dc509be022872f019a101c1fe91d71cd20c7a118cdeb01ae101c1fe84d10e5e498418b40d78132379a002c09904ae03341378e831d4e336c35e8d2b1c9e00e422e8ea3000a33bc02282650686035c1558e6b08c20d7c75782311b21035e0668cdb1a5600e422e8ea301ae3aac12b92c5119245d423d40d7819a00146778b2b05be336c695803908ba3a8c3518e4f04ae11f427f823310de45d43f088c9017a35841898e2b052a5032002c0cd19b634ac01c845d1d46393c12b879b0f2e0ab40968005258a3aac23e92e109fe38ac119802b90da413a002c6a3019a336c695803904ae232446791750fbe1f6c01584831a8a023c16f858b039e001402c80d71b7608140b591171b21117672780cd19b634ac35e82570f361e6411b871d08ba33bc09685d71c561b848e0869b0ad224fa2ebc12d0f361e5c149805b209e1f4c45f939f17d23aaa22ec0cd080e0ff42768d7f25660c5a137c257019a1e6c3cc823708de099c22e8e8b1d96336c35e8d331c4a1a6c72b80391c661b1c2ea8cf7008a01bc26a88fd04de09922eac293025a016c9cd904e88bb08dc22e85d51c4a1af493084d50ec917566ea82951ba100ae12b80cd29420f4c01587e488f708cc27f847c88bb095c06684d1182d0f4e3cd8c6a84631a8c63f866322ea19d49994099813222c20f4c79b0db6397204cc79b0f2e07a45f48231019a0264281850507a63b2c66d8d3287a707a411880990a0a033423d83d319b6240a1e9c1e904620264282845c813307a404c83d30ff2126412b847d0baa3b2c2838e57062638cc654829109e239cc23087be8bab0f4c3fc847d03d2126412b80cd080e0fd43cb850708f6031c18285d5008a455c13145d589e232a2283c79b080e0ff43cb87390dce0c5222ec09908f6) (ReplayFast.packedGroup 6 0x110ca4c46dd87aa09341b646d7953205ac4b846cb8a9a45dc400441d8e36107233dc44b1a8d19e60fe863f04dd19d6551871b144519ce00e8015244602d2331c2c10e11187e1ef80b08c23115482545e7a0aa115482445db8d5247b22ebc2e90141173e532847714d5141e305910e894b06940d489d6890b1ecc56b447d834e3e6223dc44d223d118631f89b288bb14dc845445b8c7a536a1e9c1fd0bee26721cdc46f08da0e6c83084b520c90e6e25784bb20dd0de625f90be86ef11341164365900a22642cb43618846117a1aec55715450c7e2af891884df1e5c32f892a84cf3a245f142578b26121212ac16d02d22dea127cbfb16ea05ac597423180ae04a4260808e83db01640f641f180ba00c45c041ed8062075415180908313164c63f834910e105de2138c5c82631414496412f8d4e173a06bc5391f1d02663548098819b1b6425b81331ab50266174829d23c100ae029800517da4fca002c0cd000a4a141fa8403013200ac26e8cca81330264015c02b1bd5026600280990f3611b43cc86c3240e0334942836100a63a9406b8ed90f3a3b7a06bc00509ba469c27f80531d4a035c90d80990dd603343638d0905be095c09790890d3e0952097c257000a13743cb88dc81af001490d80990dc237ba04cc02b000a0334684922b01321e4c75b40998f1600ac06680051a1248ac763928506c23b0c39e8e2f1ca60d0c12b86a1052a503446488c711ca1d542c593c709964d2c74f402b800a03349428d0900a60fd4201855300560264272925d0b4e469c1b581f3016a02dc03480ef029902660159381000900ae01580050d86033406b8099142e04c409786f1000a486c3638257019a3a9c7518d9119b61b840178d2b1c9e1754715412f826203340028099250a0d8406b921b0d8e342416f81771d5e1a840978e4f055a1bd450c88ca82ef08dc00286c31c4a1bbc0988099019a4a141ae81772462387a0bbc005243603349428131046e1b0c71286ef06ba04bc30b846d0c1e1e6c30f8409193e02641b080d700561b1c12b805b06ee023c3ed88cf1cc104c6066800501ae00ac68482df0d86095c11b8cfb19de336c1338e25199e338c67b837919bd026606b800524361b0c11b809906ca33ba04cc0d7000a486c04c86ed1bcd026609780d7019a001468482df243602643788ea31c9e39ac71586db0552016c1278eaa813304bc06b802b000a486c3638257019a1bbc6e7813119b602646958e4f1c5600b42ea40998dde04bc002921b0d8e033468482df0d8611b412b879b0c3e102430b860f046e327c372809902ee062472385d51c4506260c4937d1c3d062602d88ef1cc6093c7714131819a001468482df24363a9c72d8e370dca016c1278ed881af06243cd800508da1e643618131240e486c37080d7046204bc06680051a120b7c12b8797055a116c61541898f36001423687990d8609bc098c005243604c40c48e570db6035a0c4c257000a486c09881ed00561b1c06681890db61b8c7658e3319b605dc2ea8d328313062400286c3019a095c3cd8799046e0a4c29b8ecf03e2305a0f6ccf70db60c7a098c131063e1bbc002802b019a4a1412b805d06ba4ca4097808f005a07b466d891a825f00ac0668133025e396c66d8d1e831314dc71d41318dde00ac002921b019a4a1412b86e3026201741ae81891c6e387c66d813302ee4f620c4c0cd000a4a14377835d00ba486c371802b06ee375412b81330312413a1bbc6ef000a1b0c12b80cd005e05dc66d90891b3623bc50b8e748313095c9944177800a1b0c12b80cd005a35e450b80988263001490d86e300561b1c06692851a120b7c12b8cfb19c6337c6818cdb052a019c66788ef0262339c1b088368057001490d86c3046e00ac0bb8365031233ba1b2c40707fa3894907418984ae00ac0c4817719ee1a7c671836529da337a1b2c02b02ee0014361846d0f361e64137d207063d05de06680051a121c5c20383f5060a09bc0bb850684df03340028d090e2e101c1fa830504de0ddc0bbc0cd000a4a14029846d0806186c11b817684df03340028d090e2e101c1fa830506ca09bc7554365819a001468484cf11fa03bc8d3426f8e2e03340028d09080e0fd4182800504de133c066928500a611b4201861b046e14ec6b0817780d204fc05f9219015e46bc736817702c109be06680051a12469c077826e831303340028d090e2e101c1fa83050056486c94282670db60d942738cf5278e03bc05b81890ef10dde29c867a86cb33bc18fc53719fd02666998d1b1a863834691402b800a486c04c86e70056138c0669285063e0ddc1ae8c270abe0ddc002921b019a4a1401584e301321b9c1ae8d090e2e101c1fa836506090dde06680051a121c5c20383f5060a486c04c86e70056138c72b8e3302660a4c1b2435d80fe101c20483fd1b9e0ab41ae431f8bee00aa04cc0050056132c2718717019a342420383f5060a02640998365055a0c7a1b2c0cd000a342457d80ef27be307c2f58557184d0c7e75182318a6e3b3a04cc0050056132c118402b80fe1c5c2a98005019a4a143618d0904ae101c30f840907ea0ff43078403046e469c9e385311cca1694077836b0056099c712809906ba305a015c005019a187c38b8553234e3424307853101de095c01580990463393c06bc5371cbd02660998b108057)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230c12f863d0cde118423687b508dd11b6256846d1f6911be4c2816b157111b63da85f884bf0c7c1cd86610ce9009e1cd866103fe0c7c2f68027002a18fc895892b07fa4b1c0a0813f04bd116e1cd866103fe0c7c2f684ad0bc21a443418027002a11b44b2845b0c7e5194895892b141e03b4532847d0e561c6c747445b8bda1784535866103fe178c256846f118626640b5845b08fa18f449588d51b21116e25685e108de11b446a8fcc873717b42f185e1004e00740e2839b12ca29c453589c5034e116c46187f91331116e2f0839b12ca0c7c2f18a71138a069c013801d038a17b425686910d060054236863f28ca44ac50780ed14ca11f4395871b20290e6e18f85e30bda0e6c34c86750cda1a44341847108da1a2c481845a8ceb1a44341801d0ffe19c40a2856b000e19e449587270cea37ca34cc63d0d171ed436b439b84de1a64348868b0d0611c43cb865f0f5e1ea41fd88310f1219bc1cd431f8bc209bc013801d063e2b342fb85e30bda29844b58a89150a15e44a689c9038a10d40d387fb1ffa1d8c3d18a9312a3197c3d4494d8bc217dc530826f02061ed454949038a5e03bc392425f88de11b412f48af920609bc45749499e1641640eb8fb4927f14dc83f438f85460e3a496c60f0c2e19c22f0c5e112370c7c56648538c9619aa242c62d0cd50eee21f83bb10a50c7e18f8484923310f4575428f803a005427580b085174244145829d05420a24857428b851e0a2c85549099ebe40b41769070915f22bc83e85451f0d240e13788af0a6e14e47c648ef884e4d12469c2ed05ce4322339c6a711a5178691186730bee19bc3458683003a005405c83d10f260f1c13292830bc123b625a84c11e5d22be137846f20da3e1429d907284bf097c74f8cef097a3a0a339c8af0cda17ec2fb8673105f2a3c3ffc46f08da20bc3ff892a915f17dc54788af07352396077852e9187009c00a85fb0bda0652457c793017122962f681988ecf112411645e1873617823aac8a522711b5e5548ac51572261438c89e28cf30074003892b07ea101c00282fe8bf32aa42aa8a928bd744b423789a1153a2a0436b849b1f6517868f389f28b9f115482e428fa14a0a3c85d42f185e2384223ec5cf14c111ee7098e5088e7045c23d426fa26211cc3b38553226219e4137847d136509be137845a88fb44c44578aa308fa2a3c2f685fb12fe19e42368ab3225a05ac3aa447d93ba19e4013801d0bf217ac2f0912d12fe2acc0e28abf02d611f2457d1310cbe009c00e8451118608b2137c6910d061c5c391863d001609ba3b3c8ed0ece44c400a847108da008c457867911ca03e4080856b265523b63b386910d061c92472c6910d061c943cb865f11ca18f4337867520f5239634886830e4a11c4236892b0a6619d46f848c38bf60fa23b3d1310ece19e423948af88e644c23b3d13108e644c43b388c3115e15b43378145151e1ffc13748af85aa113c46188af062a197c55787ad029e29f496d905908aa4132461c65f0f2e0074003892b0c7a19bc47248af828222ba3b3c01d004624fc4618767023a23b2461c6910d06005423680230c7a19bc07d88c3154523b63b3826f1a962772472caa30d221a0c23688c38e46418c701907a915f04fc46685f7151d1ffe237846d0ffd11ce566831f88e6114418e84731d2a11cc2288667063e009c00e88ae8fa718b43e9439b873611bc236906320da12c483c47f982d63e62239c473094b1ee453e4473888a0d8405c8445063e009c00e831d038a0d743dd801503261a2c1cf83db25061fe423984a5129a25e44af897512b20c3c4a444a58c96230c2528a511382293451481a70832449a461c989132a264c3f289a4894b12943168a4102d20ccc9388f9d05123e6a1aec4450eee0f1c1cb83ef22c10c7e18f85fd0bd219a4237835d0ade41b44618abe91ab2354538473b887206bc5774575888a529a18fc31f0e7623042fe85750ab62a3a460c117265d15d62fa85750bd2192c33588b91006230455589a9040e28e4a4f87b914e123062fa85750c9619ac45b911b1172200c4ee8db5118226cc33588b9100622dc450911b0bea2acc2bc820714820f2c2fe86f3293e067c88685bb11ab126c53048c18bea265452682071452527c3dc8a448aeb18b431389a4863f0c7c46e88d508a2199c2fe86690aea08b40f588c091c712e479848c1927e2a3c2af849b118123763c48a1291ab17a455f48cd88de11b4836906309663c2a465c61922690c7e011801d023a17f433485750bd211bc55f88cb063e39644e448cb8bfa19a42ba85fd127e11bc085855f1f2a230e24d8a8e918311bc23690e306f243e2458c3a91fe121f69a0866a90e714d442b41e19ed605ac0f0487187d23e4a437c49b0a8d1d9e0ff87668fff477466b4473804e0054236847307a21e443c581930ffd20de228831c8fff16b4305911c8ff326dc315898d13e225444fe84391e4a27aa3f2c16d21951f4e33588930b0d1efe0d491268ef30eac120833324e11db600293688ecf1e5c8474765832616b22ccc20728ce16623aac4771f611d463a98fba8e7f1d4c81a473b8d221a0c238846d0c8a03b42998d250e491cc60858f8a8e3b06947cc47198cb207ec2bc8a111ca11bae21186ea8e0f1914a5746f3866a112c57f46f1a0ae3c1425c905a8dd70cd41dd836a8dd3) (ReplayFast.packedGroup 6 0x178c50f8a3f127618fc88783f50d2e00942c481fd0d260084383852d0cc2513a296c9cf1396274c38d8af4838308dc7838eed24823c442c98a34823b004c01281990d0a1a5c3b08967145e2a0c0b68750815f17b405740fba0d241842a28f82815f047c05780fb0c7e008430a85fb0d261a140098025033244ac887842d0e4a03f4336852d0bee125207dc63f0bc607f42fd8013004a1a5c2f68671033244ac2c4910f07ea10b48e38622815f02bc2f685fb10e20c7c07d899112b60702057c0af12b629e207dc99714cd02be2fd811f0026006c010865f015e19c42fb863d016203ec08e8842863f17ec4a28972815f17ec05789990cbe17b434286970ec20c7c08f8013003627142b380b112661e2c3c48baa938b047c4dec5f70ae10c7e0128013032608dc4a789e907c20c7a057c68d0d0a0a1c05785f70e1121c600d80250cc221c2057c11f0bf6004c00d8287015e08e411b828c9267113c3d6428da04a2ce4820828d206124963498685222a10b43918c90922324cc48886391e4a10f421c8941133224924cbc7b5156925863b58380886f10d421b89de8383162c0e78a2b132e2a243198753100a226489d8a6d0382290c540839d866645aa0e0c239047a11240e0877b07391dd63a989610eea1ed44ef477584723f0c0e7801b004a26640e189bd1f4e06a41bd89d30eea3faa4b0c7530c6210d44e2895b297e2aea4adc7b515a525164aa894512c21d4c53087b512b626644c0499182d605b44c849d78caa069c4eb4a89932e081c5334a858c5e13d49d84a8195020e941d08960950325541d48a2a94fb004c012823d046e0da41b3875f032929c61748f5881f303e47ad4a6b94ca40cc173905094cb0bb41759026946728cc3a98a948e7f090439f438186660e02459c3a1116529861d08b5294b704649974a578ab62c42528c277236929362af8ae2948b0c6c48183149483005c00680fa947747148764a3985663a721dfc335077e0daa514c63110ad288e3308978943331ec3dc8a19191924e622692c68d971b2c49c454f8ca2157424d854e943331ec2f18c8b179627ac5ca85fb0bda2d3c7288c89101e200c89b4a11889a045c11449eb93d632343dd8a038f7231ea3b9c7730e6e3c6a4fec44d002927ae2fd8b4f14062c2c2fb8c81010a1eec63d85ed1912178c64587b5191e197c4f58bcb08a208b44fa89fc940717ec5a7946518661eec63d8a570f6a323c2f185ed0cbe322c644897913d632145e5871b1f262bd45018c52941f1e2c4ee49f3884e18fca1e89f3221d281e3d98c8e940710ac31f943d1b2e26a499749fd895a126c92f8f0893eb3aa400892a093e7437c4d48d10938b44ec4e28aea851f0b5414749f185aa45fc147c315229a0a3c17f49eb8bc617dc6458c8113cf195472881a70af220443e589e3893616ea4eec65f2239005633092c7002a08b24ebc435239a088a2ccc63302e216624e4c1a715dd271644c881085f712f433c42f785ee0bec20549c198161ed46154877806204cc25b88768d070d1434149b785264e7a41fc033097a016c41f49b385d603624d4c0bf009200524d2d11f13430fb410b499d984e1ee460549998eee2eca4cac6db261124a602b8928932701d48ca498d9a32480ca184989a0fe3e3c0948f12930b1e5c228913c92ff15e432485ba92f318f42b5867091af193c46b866a92eb050491349718e22030427e496b896e50a200ac015224105de00a817692cb005478e495f802a2b1a4acc0151d0917ce00a85f28d73005435c421f802a087a0dec0150379253600a8e6c85030054140492b802a2be23adc0150eb5247e00a8e308233005408c45c5802a1712432c01510c9247600a8b5a835700540d5491b802a247a481c015254d23ae00a8d9e91ab00548c048cd802a51fa184c0150611230e00a8ee6915f005490b486d802a481a34dc0150d3500a600a8028906312f48a5481f8d9e016c35282a3006220c4965886d01220e9440f940c90db1a9491748318d9e1a9415192d4905f050c73447ff80de4bb23fdc3c12369013e027936a8ff304cc9ed4483890252e424147a98b4e079c8d947838bda065a393d4770a62124236bc0470921078e0ab81e30086238234cc04913f11a46618871b18c9178600285e11c0e347c1768e5a8d1701b415d92aa8d07074c5a08b27035e2d1a23ec05108f919e669e886d11d519de02d86768ceb0adc1c541f1896e07c22fcc1331a81178600285f90bc238522fcc2e905ce34da2f5c6a7007e0ba4a7a45e185d6345a297c1451d811296091846088fb169c0cc4471808601ac0f180b088df056c89e83ed221d11b600a844705aa0cd489a8dbd04063bfc76880290f064aba230c2a119b9116e39486bb0a5d0f4e00a80e525ad0e6e7f88f0503a23eba127c255049d0c7e12a8fa91f760d1c7d7428f802a1af4953426f8022492a013cde9004e3c341499040804f0ab414a8f00802b005448d4023877e4dfa00ec899111100562fd85e1002a12945664015804e007400a80230c1e185c2fb80b1105d008e013801d002a008c147826f0c7618f4337863f115e04742fb85e3129a02c42f5855511990a3e013801d004619b4330811d115d09be013892b0ce207f414785ed0ffe17dc4618a8507a624744b54027804e246a12fc66508e5009e18f826f0bda0e6c081845b004e)) (q (ReplayFast.packedGroup 6 0x1b64018867720fe21ac2ea8f668cef1b64033828902664e6c33b486b806215ec14493b720d61abc9a5881910d6176c8f08d3121120b7c27f87288af7421445e90850db20a2411f8269095a12e425a84b11e2641fc83586d50af6011c07494e900d220647c788bf1a7115ee842823f04d23d9c45e84ad097212c4789906b0daa010428f80e9148215ec9f48643085a169c88749a1932a22fc47c49958d4a49ba45ec6a5051247ca01bc289006e53bc84242459ada359a01bc2890a723e3c03480371ece01049a5813f103221ac4fc906b09ce149c9ac908905861aa42ed82e920be00ec1228fbd068e16ac8464037851214dc84586d900ce04c483584e71d7200dc2ed9089132a0b0c4bd46d58db20a240a281431ece3e3c17380371a7242a4891882709fe41ac8d18cf5116a42120f1c1e31f7a02942dac78d2119078e36c806703c6209c43c92cb0daa40ea253c4a7254216ce83b924520021abc14482691bfa417c1cc88bd06ea209c90f8b0922ea468c2d985b5103634c42eb94330ab22a124cbc13310c926467c7898f80e614dc93b907690cb19dc901886493171b2409984c10a6e4f1483b805922fa40024c2d08b09b213ac49f907693033ef40f188c88cf319e41c78f6713523ef24bdd05f20a602e422a8c9292e718d427a860892e300348ca496d818214548e4422b845608a430589a08a37124c24a851b0a26166c3114967856e02d224bc5a7092d257e008800d0391233602293968b5308044668efe8677111ca6f82d5062a09fc19d85a912ce3bfc4af4967888e537c16a831504fe0cec2d488cd0402257e2058425142a26744cc89c08b53111c16a83150b5245fa19dc44707de0cec19e88cd13e1234e4698f6e83ef018c0fb428187820a024adcb0f1dd50bde00282f692ab199c4c2404f800a013a374c4230dd1095e01e825686f312ec1bc495380b642524a7c00527692516002936a90cb016c4db468b89de1a2a379c3c10de5092e1a5824a87f30fe44324941800a4dda49dc9eb1729146628c897092671354973470d9dc21c32497c05b28110a663288e4483ef0a640fb4281888e0a02491c42b12bd0a9620782a486ab00141aa491d8ca237121f1c0d307c524561e0891c922300dc6c545438546150a3d8c6670f61243e21c8bce920f0f1c88c4865880e2192452c33d0e950c76222831c847708ec11e8797088a102a3bac44f08151cfe1ea811c8e2b00dc67e91e0886f018c9cf908b24b6420a1a8c43514e636d20e6c3a106660d4207cc589289d02be2cd85c6804b05a451d401b8ea60c7a009c5e30036114c057865f0bf6004c0e684368027004c01282370bf617b40ca80f8886f29f40098025047a08dc2f68791131d0e4e1b7879106cd03e63c5878506d900861de8a508037114c057801b073e17ec53e83ed267d006e2fd8453015e26bc34682390026006c0128697047a008421b8781078229f41f68429072607143da8a2501f2033c06a894114462a9207cc0f914fa10a40098021144604047ad443788a602bc39f89af086e10a422980af0f6a26045608a5d035228ec11e823702c605ac1b7875f156910de22980af0e2a0f5439f89af08261dd4452915f086e1ed44c08a251412277c190847a914b1ed452e8a25128221c621991431b511c56012801b08a602bc39f81c90e2a1dd63da8ac08ea3198411647158f6a297438a89808e7f08e41e0893307311cae5358f650e4b29945388f568e3b193c8e94599833e16ea12ac78b1425064e220819307ea117a0c9c2550172287c2cc8423084e516411c823707b6064c310c79323cd166650f8255047608f420582371b9a0ba46e94193804a004c0c98237131627a44a781691f5a0ba47d44255801609548a7452da13a42f41738f7284ab095434986850a5a1664349868504720a2439290428a5b08dc34986850e4a40ca12ac4270846188491189e513d2262c009801b004a14b40c980b5129e17c412a452d8d261a1411b83dd0e4a41748198a6b0a59188611c82370c420f6c1624621884e108c009801b004a262c4f480b9023a0f741e389ff0326253c4f787b302d2282418e81c913f606a47cc45998e4a4142296c347120d0c7e2bc859883871a4c34686850d2e12720e0c68d0d0a1c2208ec0af0bf6004c012811d0c7e2294849411d815e17dc91181c30bf61a1434b82370bda1d8408e895512a625cc39f894e823b009400981930d0a1a5c3b08255023a1a14009801b095a022405a84950381095634286970ec227dc4f482550ea1070e05785fb0026009421281c30c7e229488741c3815e10940e180250bf6004c0c980af22c21a1400d86970bda178c2fb8761023a072424a80b121be070418f808512f50c7e2fd8923121e244448a41c3815e10943498685047608dc648862105fd02be53c85fb0d261a1400980250d2e08dc0e1863f147e17b43b08199221e10b405787070e560c7c296871d0e36254c0b68a1a8e3b25b40b68a948a5b40cc1a59086863f3ee47dd875314661c6c50d40af802600942fd85ed03321a1434b8761147e070c057890f125e14b40b6821b0ee9070e2fd86850026009434b81930bda1d8418f8a3f038605b40b489a28387006c0128fbb0ea6265c4cc88710386292438e89ce926708e400d8025047a07148c381c88a5b18fc00980250bf617b40cc910f085a) (q (ReplayFast.packedGroup 6 0x3ef401d8057024e24a46b981f10faa1f6c7b390892346233c35d8529116a0b7c04a92c3211508c635286cd0de907c602f9085005640dc1508fbd0076176c41087db001241142808d412002347483b4123805640dc02f90851f7a00ec0049045094a3d9c091812ba4c241da091c6cd05421a94293908926b6176a015c1051f7a1b0c0918035005e3d9c789802b046241dc29c907f09c223da015c6c300a637fc01541238d86014c6ff81f11e26048c015c2b300da00ac095876c824707c478986c3020a017c84290451a32209c3ef823120ee14e483f84e1107a469c47b908909fe3d9c09180bb136508c63ff86e5063107c6361805300be42147de8dff1c02049c156807903ae074482f900103e2411468c882d0fb608c4827907f095a12e428d90770b9250ea0f8c389056245cc03b9283025741dc373808a80f30ab403c84ad025641dc26487f920fd04ae09380531aae14e484480cd9d4a41fa03cc2ad131a411409391a724c241dc6ab85392112147483f405f9f7a017c7c79053019a41dc26688db1e2600bc09393a9208a0024149903700a646b49e380790b1640040e8815504da140482f87d5057e1fcc96892a4819b414c02f8f8f0d6a3ef4095907f276e137c7b38035019a41141218493234e00340f890368487033482293b71ece02ec09184df0d6a13fc28e908913661f8c410854521164acc14382b5048e40da066d3b71ece137c35a86d9001240dc34a91a7211213fc17590a9050e0332095c05f01ad0336959808b8a8a422a033d0770a7241fa02fcfbd00be01c4034807500e640047899077208a414c02a84e324da4234065802f05260d24066808b20fd017e7de8dff025640dc4a79045235a41dc03384e3278e1694846905304860a1c16082bf1e26417c017805f0692022c83f827112d5022e02f93b71ece04b404582718fb221541dc4243825640dc02984e320a637fc4a79045235a41dc033937505be09c4845824308ba41fc9db882f1ece39fc789424385220a4c121427189c61ad495942439e2608fe1c5905e82573ef401b904520a604ac83f93b727323d9c83b81f185ce00ec4628f13053e04b402e81f10572417c02f8c2e82573ef401b904520a600ec35a812b09c62314789829f026607c415c905f00be0d1411f85a5091e125427f804d1ece0b9c121881d10421f843ed90a6847f3ef482f83451e2608fc846836d1b022b7c02e81f5249e41da0f8c8c51e261b84941878d0f260dcc846905f00be0ed2095c11f0aa6414c27188c51e26054414f85272752422483b86a905d207c2074c5cd2001017e0eb92731f7900de00490528063133c2ef89928013002483b80311e2600dc83588db210a017c7c780e9023e04fc2308f6681d300dc83580311e26002483b88db008e133c037823f04d203a202fc0311e26002483b803720d6236c842805f20fe133c1448d19094a04ac4148f671076149c19482e92111017e0188f13001241dc01b906b11b6421436786a50512017c8f28f8e80bf00c4789800920ee00dc83588db008e133c037823f04d220bc0a1861f058d00de0188f13006e3e3c138907f0286017a138c0371f1e00c4789800920ee0a24138908b282a12b426d8131210a4dbc7b34271806e3e3c0188f13001241dc14486d304e204c47b38041027e4d4484284db094d09c6004907700623c4c03784ad09764674842405f806e3e3c01f80311e26002483b8289273224cc842805f116a206445f843703c74894800405f85be0ba417390891ece148c1f3403780623c4c004907700de00dc83f8d5f253a421201bc0311e260414004907704d224cc18c4031801241dc01881e320d609c484286df04e612f483f919b273240047c7805f024e00dc7b3427384e242140f1906b0d5e00c402d800920ee0a244888f6700be3e3c9cc907f0266265c41f8beb211613fc28182df2546422202fc12700bd09c60f1827120d5078e018805b001241dc14481e3210a1a943678273273e34648458f8f282a12b4264826320fd09ce0188827117e468c4ca94e90bb612b47b385272111078e0049077099a1ad436f805b0512078c7c79399282a41fc8458133273e20b46908edd0fb63ef4280900083c7002483b84cd0dbe00c476e900104da032e3c9905e80bf002483b82890d5e017c2ed80a121120b7c0f18271210a4a8c065908b20fe12f4432427185121b3c25f89a0819701fc0049077047e09a436f80ca83c713fc291883f20fd017e02d8dff1c02206441088bf0fb64e7c138892921161b1c25684bd20fe25b425193c3231614842b74037807e0a24a1c80bb00be2062004c23f0af600dc25680091e2600c425b84b320fe41ac9db86b524e63d9c7de812d0f263c4c134905f058a075c9598d772115002601b857b0db2019c144800920d600fc257907f0daa491482f8271104e03668d193a50b69002601b84ad0af61b640338289008e33d435a849509fe162c0f1811f24ba49cc8468fbd007609cc40c881d117e1f8441d8d3925963e3c09f80691ece0b9c06c80090fea073c05a82c320be0ea419741e38af61ad401b84ad008e12542c582892542491492e92732002417c8468fbd007605540e987f4806f15ec11f86771e2600dc83f84ed03c641ac41e93b721120c0c3928c3a83c715ec33b8f13006e41fc27686d509320a240f185b28cef) (ReplayFast.packedGroup 6 0x1b84710939906e641dc259805d011a1f6442a8053009e3c4c3c983b720bd018683f80610626263c8454061a0fe013c045806120be3c4c82982a9005641ac25e8053029e2b6c57b408ba0fe3c4c099905280c3013c78991bf20020164015906b097a014c0188fbd007a02343ea917518fe019a029c04f1e2600c47de81d703a2417c8df9000809f00c47de86e11bfe250481b804f1ece014c7c7806120a63e3c7b3907f024a00ac835850501761abc173814d0e2a0a74922905e80c313b4984908920a60bb4015906b0a1200f405e87e310421e34125908c80a7013c7b3802b20d637fc4a090370d5e01b437080311f7a0c4c829908b00a641fc27693092112142495688d9234a1e3412b908c80a714dc029404f80da013c2768bee809f0104036907f009e014e94e9076809f01b427786751bfe250481b80311f7a417c2da802b20d612bc052829d20a500c6018868b1e2500c6029907f005641ac6ff807f006612f4018900100b2018481b93ad009e4fb482f8073211a07544c486ab011a1f548ba84810a06141484488df1ecd0186018900100a641fc065802b20d61abc25e8033054607b43ea9175234620c424091e1211213fc16f92a3211614ec015906b00661abc8f082df097a120427f883121124a8c4c8908a806300c42d786e100ee0184255907680c337fc03b804f206e46fc82f806102ae00ac835805320fe12f4019807f0472017417d86791ece2624024808f0faa079c470405389d2014a03cc08b1f1d014e370878d211a4c2402940678f1e4232018c79300ce3e3c018868b1e26417c030812b0dc24c248449053005641ac259803312521f548d185d70a8a40dca09908a80cf00c43458f1320be1b84015906b1bfe01cc189804f20a6422c030903700ce41fc9cc930920ee4224259805d0da2175c8f584a080cf0c4c8458537025500c601884d720ed00c63458f1300ba12b482f802b20d637fc030803100e60c4c0279053211640dc36886af094221dc488887920fe3d9c8ba91a302821a62018c4e900610186154905280bf0b04034402b80be00ac2728f12805700ac0309273210901860309045012a41dc03c907f016640dc033807301ad02ce04a90770bf2414a03cc4dd00bd0186497806900c20a6c02f84ad00561b0c1af905312a63d9c03c84870a3e361483f81cf285101e601585a727bd0186829805f095a417c15786ef00fe00ac0308f6700f2411416686cf103e254c81b87db27da048a03cc02d00be12b404a907700ba35cc81b806700e601dc7c7900103aa01e2030c05f095a00ac030809501650186377807f20be4114166881f206e08dc9f6908d0d4207dc03080cda00226a47c740b3a0ee02cc845805f06263e3c29c84dd20fd019e82982ad012a41dc02e86cd0472017c256802b1bfe1b0c066905f0166422c0338f67005a04b46ab808f21121f6c48188cf264e4234668874306220bda033d07700ce40040ea82ad0d9a017c256802b09ba125c83f9089079a25aa033c02b00a2055c01485a703ce019c9ef4123919e4c9c84640cd8562285a059c05f09ba24fa04ac4cb00bd01a601b903680cf1cb48ea405f805616ac84680510b4e51dc029c79d211100d601b9044805700ac829403181ae41fa017d261208900ae0189077005e019c81b805300563e3c02f90851f7a139492e908d00d241fc25a803480d320bc0a182bd05664a8482f904510a2400201ac05f210a019c81b8053005e00ac7c7806909ca024c92e908d0d4200c483b86cd006a1bda049c287055608fa01ac067206e1b0c01791f10b1613940158f8f00d2014c7de88c9118e1fcc0498265016a02cc4798343039e04fc8008f6702aa00d40b94093805e019c81b803120ee0a1c159934b208900c60178067206e00ac7c7805f210a3ef43ff86ed208a0a5436187ff0dda41148f784cf0d8e01a40298031132602d42d785cd057a4004923905e805f019c81b802b1f1e017c8428fbd1bfe3804789802f0126033483b8095095a13049e391a720fe168428993c3132502568228f13210a0254789904500b642141568122819b3c4c049904500b6017c84282ad1f7a00bc25c80cd024741fc09993d8819b017c8428fbd005e019c81b81232112355c09680cc8247014c75240958d9e016c02991290baa1a7c7b390890a520bf44ba409380be42147de802f00ce40dc04a9089012641dc6ab8133025a41fc066d3bb1ecd024e02f90850246422c364809521121a7c1568067206e00ac7c78fbd0dda07c406686f720fe233c3ed8092824700ac1898f8e819b13241b8409580563e3c118805f210a0ab40339037012a1f6c46780cd280241fa066c1650d29025602f908500ce40dc0298fbd019a024e15684c1026614dc280809320ee40040eb917320bd019e0158f8f00be42147de803b00121a94150904500ce3c4c12390890d76048c46491a329d222d47b382df009a14a44ba809520fe262c84541239e2642141508243024641da121c009208a42141508242848f3c4c0049045210a0a8401d85db23462324091907704871bb40f8934f0d9208c6189908a83e312b41b8412389724f8a033c009208a4214150806723462324091823120ed048e039937280cf0a84a7488b50bb63d9c16f90890a524942015c12300563c4c26784e100cd00ae09184ad005640dc02f90850542)))) (q (q (ReplayFast.packedGroup 6 0x3c4c015906b006600f446787db12523e3c0398037006200e483f84f102661bb401f40398006411403080011e2600ac8358033007a233c3ed89291f1e01cc0189085119245d411984ff234608e46ff8e01007204bc2eb8f67206e02fc0a092190096113408c921d01fa0c2c216840b02ba0564027c507045900e62a98003208a01840008f13005641ac019803d119e1f6c4948f8f0062421446491750466372446391e9006e37f4189908b0d9200e4317803300ba4f2c04785410a7a15e409693b0807f023c02c80e9095500f603080310df64212001c0011e2600ac835803300624214351826320fe00dc001803989a241da001c06100a5000601b804f000242248298003208a002481b8045046e00c484286cf00c200ac8358d6300b6357c7b390771f1e04fc05f838505fa01bc92892370a56248a000c031210a000c82286cf00c200dc015906b0d461bdc46488c722ea4d2c83b84d5000241fa001c0370062421400186cd00cd000e0018061006e00ac8358031210a1a8c8b484ff00ca41fc2818d6321123d9c26c90770a723e3c9a8925105fa40da001c037005641ac01c803f1ece40dc1598cdb2112000c281804e80070184015906b0062421435180391ece00fc81b82b319b6422437b88c922ea00f47de93ed211a000c01b846508fe1d3c38584d909d6422c83b907f0626035a032c4eb006d018603080651e2501860188061210901960329089006e26148298287006242146ff8e01055a0a5415082ab1e26411481b905f008a23a41424065850e00c4842802b20d6414c156829505420aac7899045206e417c0328f670b1e19cc1188f8e80cb00dc6ff8e0105f20a14845806500cf136483b4065806e14dc027c4eb20fd00de0189085006e3c4c0278061855a414a027c06120a6233c3ed88c7117e013c83b802b20d600dc7898033006242144948f8f06e21bb447c9044809f00ac83580371e2600cc018908500ba20e446488cf22ea1f6c119808f09fe047c2d1804e80c300ac8358031210a1a8c91d86f920ee015e01890850d9e00ba01bc037208a01b403292ab1f7a414c030805720ee00c4842802b20d620e4464917518fe42343c8941920bd019682980610062421402b90770d9a00dc822802b20d60acc15b903720be019441c935f1301019615990372002019401890850d9a00ac83585eb007e1a8c6fe88391192231c8ba91a323d234c440d94e90142128427f84f50af23d9c16f865124a2035c24140618062421403090370542414a030c037208a01b40189085008a024c829405f8542024c022903680af00bc01bc031210a00dc14a9052806f00ac8358031210a00dc8fc8f8e806f00dc8448031210a00ac83586a300ae41dc02d907f0d9e050c2b884ff0a463d9c01c916880b700c4842802b20d61a8c1224057a0a600c4842802b20d61a8c894806303c500de01b9037008a00c484286cf005641ac35186f71192231c8ba88bf025e3d9c029907700ae0af4829905f1a324a4c7c7928b2001015e0189085005641ac47e88f1027e41fc8298d5f1f1d014e015906b0062421436786a31ada1bda027c57120fd00d60f589f4806300c482280690f26013c789938d2002014c7de8155005641ac01e803520be074c0c485b480a7013c789938d200213bc01a8053006241149d6905f07320dd4600829120a500d601a8053809e3c4c018805f208900d6256804f1e2600d481b804500a641dc03786df095202d2029c04f1e2600d481b80450d6e12b4015906b095e41fc959882f00f1013e0658031208a016c015906b006637f414b8035206e014c0278827105a45d43ed887b0122073c0eb81d51f7a40040ab924f104641dc846903b0d561944240927f09ea18bc2c6875480a700ac83580330062411425984bd20ee41fc927939900a64002027c04f20ee015c927900080af00c4822829700b65012029d05304da3e3a027c031208a0a5c6964035806a00c6015906b00620a1c15d82b505723c4c81b905320be00cc02784b3097a41dc83f924f273240047c781d5286203643ea404f809e3ef4015906b00620ad481b86af05763c4c01982b920be414c143823900a641dc02e89111ece01843ea9175234634c404c80a100ae13fc84482df20fe4a8c22e4061805641ac019892903da033202bc02b20d600c415a90370d5e414c15d8f1300a641dc02e89111ece00cc15c905f050e0264050908905be148c394405380620ae482f905300a61f5c41d845500ae134c4bd40578062414c14382bb01160cb2029c04f1f7a00ac835803105763c4c01982b920be414c15a9037050e08e449481ed1f1e40049cc89a920fe04c47b3404f805641ac01882bb1e2600cc15c905f20a60ad481b828703ae015c41087db28623e3c0279077273241fc04584bd0a85013e2598ad08063414c03d903700a601840278f13005641ac0188fbd024e0a7c7c7939920ee12cc02e838f014a019c82f407b80a6013c7898dff20a604b40938f671f1e012c039894480af0a8c0d6405380a6013c789802b20d600c47de803d20a602347c7805710ea1f74a1882a90195015e82980610dc2015c84484e92611015e0278f13011a3e3c02b805300623ef4015906b1bfe1a9c3c6908d04ae31fc6c08509096640dc7b39077009601ec4a2408d80c2014c0278f13005641ac0188fbd007a) (ReplayFast.packedGroup 6 0x95c0f58243043617ec11942438bee266c09e8469130e09b46888a23114e041448987cd123907ae12b863d047e08f43298131027a08942fb846508d60284849917102c6098c4e389170486165c4a581eb1135098e09e82570c7a424c0b1823f047a0894232846b03f608dc44a859684af08fc11e8653027a089412b899f0c7e028412189cd025e25ba12bc23f047a194c09e822508ca11ac13181fb04ae221444488a1113209b431f9487212509b609e846b08ce261c2cc90de84af04c409e846508d2095a131c23f047a04c409e846508d208dc44282578a1a031ca1f89b0847f18c4112423d8bc62af2098c2250c62154c2f185f702622a1c11e8a9104ae178c2fb8a870ca618fc4cd85fb047d08f62f185f702622a1c2a9813d13ba4aa43b1863f133607e432881f68263154c11e92a915aa154c11e86710cc2095c0984243827a0894232846b08ce424c2138163268a090a12bc6710cc2191c09e822508ca11ac23385fb047e08cc849842702c64584121c597112a228411b85b903f61dac4df4233930e251c0fd8232847f04f411281f9047e07dc0bb843f078e45843b1819f121508fe232846b08d207e445681f711321dac2cb816b12b904c609e85e313aa15742aa8935153645c44d38131048508f611f823c848b04f4112894712ba05c41dd8956847b18fc31e823d027a09143288555154e092e4ee82478ec607da122c5e30aaa2a6a11fc63f0c7a08f432b813d044a178c232846b08d222b444c8597047e067c86f8245134e261c2fd81a7128d0916112846b08ca11a445688990b2a1d342cb8163027a05ac0b8824503ee1dac2fd89570dd62572122c5e3048717ec4bb423f844a178c10f89a70bf605ac4bb423d83f215544cf423b8e5e1d8c1184239833e041447f423788d611a432988588467069c0bb423188d6119c23486510a8e53342dc41f788d6119c0fb42258bda2ac2098c43d0cb607e423584690c1204c440581a5120a293ca248a36843f194c0bb42138c5e143400e859683e313dc01c413d827a29ea0bbc46b08ce05da0f7d32f282a1ec20a6c0c7263904f62fd813d029a07c20e1c655032706bc6da91cb0b7505364be814d0bc62af40e189da829b05540f7856b154104f62fd893d03de2a842fb8a8d12fa05344ed85e30bda2af40c9911514420c9433080850aba194409e8213018e0fb4a1e414d8bee2a3421a855d029907ae44181ea842711ac233846903d621fc8bb88a10a9239342dd420b8946465433e800d092502ce216880901c2443c07880b2829b042c0a641ef83de1ed456a41f7824a4faa0f7c1ef0bf607c62f6819283df18fc32f87970bc613fc55e919f0bf625f40e189db020611440f6d2490e1a0d4c8e441eb88ca119c04284c28327064c4d841e3a70a165a0c9c97d03262ac209ec46508ce04f426188810fd9070e32a812b239639420e0c971092106f63b18832835b06a4152419388ca11ac0c4c63302d60d9489b4177824a228c2dd417386ca30f20b2c8970b2d05664f080a113690556330863f0ce1053623384690cb24634112413391561432097c65503f611ac2348a29025d04c60fd846b08d2182440b8222825f228c095412d841622b2095c46b08ce069c2dd4127920a3ac41c0412588d211ac42b4123888e52da08ec0752409046604c9337018903f662c88d281d31a84285408b8cc2022c11640d983fa11bc31140d781ae0364590817116ad03660b4816d1741035e5c38b4502d6317a066c34b11ce0922065c2b31199002600485a8817b00244d440b3801227f200ac009002902960048a5a814300244f9409d801211b204cc00907a502560048176812700244b2409180123b52047c00912450236004821e811700240de407b8012253203cc009050101ce004892a80d300243ad40678012247a032c0090231018e004891480c3002448d405f801223aa02ec00915c9016e00488d480af002418440538012230a01cc0090d3500a600480288063018c93c402f8422084c1f680138c1608b2004c031032610940098c910e2e027411d802f0062002405c80318062004c11c82370c4100c60098239046e0a2c01885f700260a1c0e04013940a004c01c8239047a08dc08e873f08560da43c682c6807300e4018403f8c7e4aa201ec71b211100e64928192802728149118031002629e201bc42b093d00ce2078350805f00bc0e140318d261a343428697093a1ee453c402f8f662b4a015c78506d1008e2e3862280130f4408e400384b22562000d053000600c4842802b20d6000425f8f13096241dc03784ad00bd000e0189085005641ac00084b120ee12b402b86a311a200c4842802b20d6000425f8f13097641fc2589077000640dc022893300de12b400485cd200210dc82286ed23ae0acc1b88a39016a008c19d9360801300c4842802b20d6000425f8f13096241dc25693168007002482f8001095a00ac8358031210a12c483b8057097e3c4c00181eb03de40047de91d9103222fc9c5802e80070004256802b20d600c484284bb20fe12c483b84bf1e2601bc2978f6720a600c4842802b20d600042589077095a1a8c001400980624214015906b000212fc78984bb20fe12c483b806f095a1a8c0f9852f20a63d9ca28903700074e4400482e7103a411441d86ed19f20dc47c74001a0a6000c82280610002)) (q (ReplayFast.packedGroup 6 0x83c0db864903b22a5c2b1850d110a21640fd89d1043e08920ecc1b70c92114c11f41b782622ab454f8559042505e60c18185026205e453a87b5159e07ac11e4179830a060c0b181190c9208ec121846508d6119c2cb889511420f0c3b1812f8f721ecc4e18a1314fd02560c1818502c604c40bb8095153e2a5c324812f0f6607ec55381d9139905de0988937021f15d40fb40958262026c8b7860b023211ac23486490ac60254087812d83f621f2087c7b30489025622181e7045900be089801d005e34348c28215252e0fbc1f680e501b602540878119826218ac31a8a9e821f031c098846508d611a40878a9f13b228740fd86550e3621644428510821f031c23584690c92091c0fd87b910b222140bb409582f2043c03d8228805f0074089812d005e189430086050c5644bc0db402f805e05d40c0816308ca11ac23482330b2e225444d889f1142222c3e88095018e03ac08c89cd03ea26e204ac18302ea06040b181310496276451e809504561d4c52981e5039a382453a424b82ea0604233897f033e08ac3dc87b3138609162ba89e08457043c115423382622ab44e8810f265e0892017c131005e2ab44e8823322a6090e3dc8a688467039406d8233048d00be098802f153e276408c813108ca11aca518211147a10b43a98a1d0b2a240420f402f848600ba08cc0e501b60912017c64908d6119c12394a30496228c2dd819f005e0462125c46508d6225c2ca87530f7228b2123c0e501b60464122c07b1421090e232846b08ce11a484991530c16031c07280db01d608cc4dc89cd0e36144444288a107861ecc3b1911d13c108ce03d8012825b044c00e865503f604c4232846b08d204b489794a3161e18940638859110a527c0bb87b9143a07d454f417788ca11a450681f514c504b632a81fb036e18ac11d8177084e06bc119812d22c2289a119c8ef149506de0988aad025a28f2089c01d026219141198b0522e203b489787070fe205d408981b7047b27643288aad147a07ec09641b7847a04663dc89c28227085c1f6810f045226940db811900f5043e089810e812b534404a810f821e00a211ec649047707ec3dc823a846700742fa8233047a090c48b93550f7207dc0ec8926848708cc11e8645048627443f887b914d2424c8b7817501c601ec11b42438466192432293550fe21ee411fc62b08ca119c11f812d0ea637746f18df90d7e500a11fc46508d628b484981630b2e157c7b0423d847a08ca0c9c46b08ce064a11ec1fb0c9219143158177035e4d543dc823b084e4d148498a4b02c604ba11dca69025a28b2119c131046624da11bc44d00ca08a2119c131013504b6232846b08d218c43a9812c83c7157c335412f88ca11ac234862703c5007600e897c812b044ca65401d93620564097801d034e02543dc819f138649243d98a7e844f004c4e84095833e069c232846713b6110c1149249045a182c8498225012a01d42d39060844b1ecc55b41f78f66250a097c15903ee26c409789db043e1ecc56a41f782b204bc3dc864908ca119c4e1862b0f6605dc53f8de31bba132c0f741f58e361442097c64903f618ac0bb41198c2a046200ec131025e07dc11989ab13b2089c00e81f5126d00760988237153e18c400e860b0c1e089451e8af50e361ed450e8f1514e908962c593df08ca11ac2158bdf2442089444a859702c60dbc10883f707fe036c77086b8844b16bc112401d8c6204c4232846b08d2349450e871b15ea28f42158d97042e058c0638597003a144211bc13103ea24dc8b887b514e907d6318858b0b5e04c4232846b03ea021c11b8a3d112a05b42cb4227844e16bc2c5813108ca119c8308f0709b217fa113c1f70c62162c2d781f50ca61194235823702ee225411342338f6607da113c1d10b2d089611b81f5826211942338de303ea3772009c4430026424a10fc6e903b107de0978ad503d6276a0fac4cb0bfd07ae081872f14261d8c235846708d219442dc88a70f9a39542a8415982622b2a09ec19f249104c609e85e303d607dc0988ac3134e2774222821e826307dc0f58131027a08942fb846708d207d454889b502b218fca1f9093084e031c0b18213154e127c4a1810b044e23fc52f81a7268a260a109c46508d611a410941f5826207d409e421f8f16522a0fbc1f703d6178c5618233044a18cc232846b02ca087a119c13d044a178c0b5817112ee52ac51b421f843e07dc2f1813d03d62b0c8e7872f0262224423384690a961964082932f13a9087e0fb85e3027a07ac56191cf0e5e07e4098822508d6119c2348a291122151a0fbc1eb03ee195410f82330476069c4c1423b827a07ac0fb821f0caa08cc0d78a5f087e067c112863303f20f149a283ef048e0e5a119c2250c6607e40bb421f8caa089431981f9049604f20fbc1eb026204f40fb8131027a089423384691a2208e486f41f793c207d68e7823b13b907ae09e822508ca11ac11e865303d607e43198237112a07d410f81f70b2e16540cf876b02c605c43a690df137e1bac4dd41f5847a194c11281eb0c6607e4092880f046e200409e85f7087a2bac0fa89691b6a081c5239491146107d60f5843d047a194c112863303f204944078aeb046e225443f8205026204f4232846b08ce130c10f81f70b2e01fc0cf81af0ec6058c12283dd03e907ae11e8653047e) (q (ReplayFast.packedGroup 6 0xcb438d907a856f52fc15b822a865b1ecc624432984ee0b2a188c44724190adea5f82b70509063621680eb229a1c8c21682d501d60a420bec18d02fa0c2e0888115005104be22381fd085a0b54075812f22fd0c260b1947c813b0f0404e42b7888245ec15b43078c9e1f9217bc8b71172446c40191d305ed0bf632787d30cd61d5c62942b788820c743d98be706c231c45d8864f0b0e200488d91d3191e0f1c8aa8c4906fe0ada17dc8b71172446c40191d3120a315217cc5571efd0bde49d863718650bc65dd863716e10ace72a855705650bb62af8a56851f1064147426d8abe09b2123c363048d022e224808a858f10ec16342e7850a118a16cc289026904c621181308043111c01040138da6004a163c1a912c1093e0e7824e813b10a404e42c58f6e32e215fc1691e9d0ae62ab8c96856f177465f42af82d6315a144caaf0511009e1578026847f08fc3ca4239868208e2159c64b28bd0ac61a38fee855f2b248f342ad8d622272155c60b24c90aa618282910e450a963d98cb085471ecc65f42a18f6630aa14fc1d51dd90a7633e933a8537512c181429794823b02148c3050d7a0bfa147c33302d22e6a145c7b916190a163dc828485131ee4a5f82858f663292140cb9d193a30f45aa427398ee31d423b8c7284e30e841ce426d8aae2c4a131c79705aa1dd212bc713018613f2125c7210e3e00e2123c0051d6909167a2837911c6438a121c6ff0e0600e211fc67d0ec108f6930941522b903c62c2874a81c30384078423b8f662f9a11cc8af081508ce3d98b1a84630bfc18186b105b108ae3d98b6a845300640068198844f17ec5b3410f821e0c520f5c213105903c60788028839b1dbc039419d8e8a057c2c4413b888e5232027c1b302ea013a09ac13b0bf604d209dc13b02f2026c58b4159885a21820a6c10b03d504eea2c81348273197ca59872f02161964178413596ce04d40ac8b17033a073409c8c4517c217dc19284351c22042c65688130fde04ea09cc215089a505c62287770bee0c946458cad075210cc2ae8b9f10be218c40187ef1b522eb43308869127249240e4810502ae053409c41cd833a04d458b8159042a32d4622899914aa322c44683a910ce4bf20cec13502b207340ce8214844b1e648db419d85aa2c5c20a87970cbe113ca0b94b30bee2664371876f0e6a32b46458039010a0ea4390819d175a07842f68cba833b07f421680f7033a102c1ac8306839b04d40ac81cd042a2c5c32f94b3196a2f84397810b0cb213d42ac843528ae38420e6c159026a0854059844d0cc22c5ca0b94b3175a32d44cc876f00e618e411780d109ea15646458789100e201444588451b7e143438b879d08ea1b140e68c6c816718fc059413b810a04ea10ac7b51985004e0098e288427004c3e241e580261f020e6c169039904d65b381e5026a328209bd2eb038904d60ac8135175a2c5c09b84410c72084c5f08cc32572203c4018361120a31b2109cbe10882197c4ee919f0ec6322c32c811906c231b209bc63d0cc2344408285ed155e19c42a98567197632b46228c3d010a033c09b4135975a056410a8cb5162e444c400880722361fbc1098be119861da46458135078e30948aa8c4507c617dc65642138842473c397821317c108562208159162e1ba42f68aaf042a03440678c3e842b065c996872901fe3d947a981690d21084e32c810b0d95083e0b4816b18cd04de3f5813683ef05ac7a741eba22227b20f2c7bb1941078e9f487c324c5076631c8904836f0ecc1d78bfc8327019491c4185818e11d428641819b7a44d40e441798f7232820bbcc6d0b0e2eb20accb1701361ee46508cc1027a05bc5578b670c5602e46228bad07b60f1c1e88c2519161de4636413d8f66330a098c445293104be8a682ff051e0cf417b412d834a235a095c44d127208b40d98064824b18fca1e910f009202fe224808b017e4b1a08cc40d23a5043e0ae8077039103ce35f848e805f1dec1dd401382b21ecc56a8013021e056453d831d157a1924017876301e6276c09e811881e70564324846b08ce03ca017c159021e29ec18e8abd0c92004c509819313b5004e087801302b218b40fc846b08d2108452c8777233e3a543bf91bb03961854323872f10b20494400889111460824063812b14f600bc2ab85531542455473b845b22c504ae1e583c712c629bc09589c28233004c31c81f908d6119c2349046822710b4075821881e706bc6da91cb0b81038e07180f30051004e00987b302b1007631885968027004c56a801d021f1ee40ac402f88ce11a43258546803b2af418e8a7a802726c400e8113005e004a04ac8b903c5004e0098159012a1ee4493409582321ee45318563012a07ec4e187b3025e29fc3b181030e5e08c204ac649024a4b72009c095023204c4232846922a6031c0098937153e043c2ac850c821f04c46868aad08ca11ac44488990b2a1d343a983cf1479004e04a91531a1a04640bb810f023205e42af864908d611a4009812d1399004e849860b08ce11a400984430472447a0bcc64922a6031c232846b08ce11a42b1850d110a22244508859113225fc0fd8595033e1d343a98013079e26ea0bbc649018e1194235846708d224c454b85630a1a221445088590b7607ec0cf8226812b0464232846b08d2058c0c08185030605e40bb8095018e) (ReplayFast.packedGroup 6 0x110e1928bf0885f0c6418a86db07f103a61cd80e9053f074c14f40e99ffe3fe47fa8ef501d23e62021c3d5085e36ac02191d484a7094c74c443b87fe0ce40398316821f0ffc08744378fd209d2218c2d5085245e220cc6810cfa1e02206ca0b06d90f0e3e583c287cf0f3c31588d7050217c41f1c55b19250f4e3dc8b54825b189c09643cf8f722f421e6c1af11ad0f162b2866a878714d44bf43bda62220341ce43bb8b6e00021dcc89329a5034606880cf18590256316864929a6200c04a43b78f6631c21dac363162909b62f4826c875b0e74447854e873b157c42940ad815a458a0aec43508f5027e13b844707921ddc3be80a32976048c98f8073022204540ae87050052027c16643818fe21c1c24f817507de3c641c0438f9d2a0b9a0a4d23f029106d62258777079606d499e438b8e2e39da1c2c6451a490e060148111247105861f7816086ff055c90443758cfa455c71643638ca60d8a1afc653058e1dac0d4835e85c70b8c17282e11eb641741c2902886e7017c01c43598c0616ea1a4c1051429052667694970a6502a6054856902910bf61ff83391489084616a895b085a0564075821105fa05d418543418b9e414217ec0a7028d0bee32894bc83db26640f642f98ca213d42aa886e80bf111c13b83c900be4d1a117c327045d0bde17b83a723410bde59883ad168108be1d384568413333484b40ff81fe128a0b8c42b1b2e05ec04c821681ff264c07f4139963e2d440b88b4281ff1b94930831880c32da45b08061155e1ca459f871b04122b8c0698139165a03fc31f84271c3a1cc2104cb3f0e36059c83d85f70aaa2d7207fc0ff1eca082406980d11639082656c80d515b904e6050916c80c30bc45b48b5500c22cb44cc81ed164a2d848af8ae3045e202c41b8b67133207b45928b6103f219444b98579106901865b080610e522cfc38d89990bc6086c5a782f716cd01864cc8b4f08662d84030813915c501865b08635082a51945928999169e197c22782d5297e52d439a87ad16ce01843b18db51166203c5a488030852096c944820885ef071c0d78ffa83db040c41b863f03d90bc65b582b78f6a2d52159c08d004a1eec0c241ed8cce11443cb81ec84af15e4439897e811b009404681858f72325a08bc1170cd502360c286e9030a0234924819f0c56009474a922304ae31346018b9103bb0ec40ee4185811a11141b0826d004a32d431581850352095e5d28c6504a30e940ee4185804a32141368025011a32d43158ba518ca1ddc0c2890503ba20045ec83b12236353408280a3183d07761b98904830b069c5ec40cd8d5a03320bbc1a9034e2f1a046c025056d015e21e8358804b1ee4012403d87521efa012c03d0566009415c826d02f2015c61b871b040a19a41738e95127606a450987630c92040c333879703fe18a433588b71172228444391390b7a327430385770c86143c31180c704ae269202bc26d056605e401282050cd20b9c01e8e95127606a40818a130dc61d8c32486670f2e07fc3148057085a0a2c2b1866b116e22e445d88a1110e1ff489c85bd067a32743038577133a190c31194e104ae018404683e50f1209440c2816311ea1e1c0ee839f05950096159862904da05e43248b9d004a30dc31b8803117205da012c03d056619a41738a130ec6040c397826d02f21924314802505164cbc92485630cd604140cf8117a2b622da012c03d056619a4173826d02f23a545ce8c7b0352009408b8c5a856700f463c82f7007a09b417882f90aae1924314866b116e45dc159810285f32eb420e8c4485ef00f42ab826d027a19241a382f10dd20d02178cf15007905de15c866a807b0bec01e816f17a209b40bc81a70c5205dc63d84390572235a162c71b1ff505de3bb91bb058a000201ec2fb007a2f440bb8b9d083a30da0bbc26d05f600f40bc81a70c522e7415c864f0f2e235c3e9843918b631ec465919e807b0bf4394826d02ee1924314803d05f20bc201ec1770aae00f2162c72f058900f631486490cd60bdc3bb91bb0e5e04c4324834117060b1401e43418c5219ac45c88030fa618dc61842fd84da05dc1a6813105fa2dc45df834917950bf631481a70aae235c21c893b207e0bf20bbc44517c205dc1a085570c9e18a47bf417797c20d341b0837524f605da1bac64f23a6322a1b9c16923890dbe645871d17c10bee33482e70f7609b409e864d05f50d1e3d98bb085f708ec0d3862905f6155c33588d7117210f4401834717610bee11d81a70cd20b9c31484250aae235c218916106c2235c21e82fa858b07ec324862909ea155c33588b722ee0b121b2c1a9034e2f0a1b1c1a90ed644e21afc8a922710d663b589c886a709041d88fbe86a31d4c64d4349835200961d2802485f719ac46b82fb08722e5a159c72f0565015e21680eb00ad08661de947c841f17c45d14181841e2e2c0b68ba680af4924997895f00ae084208bd24908a207fc3cb82d5022e06020c2c643043206142d643478c6e31221a0cbad0c6e311219ec1a901050bee45c8803120a0bec5e04181a4160602162c2c50a8d0cbe08b8c0514210b162d88858813b018c204809c84db09b4a5f82c504da325c136831d056f1ecc65c408381060eac0ef426d865e0adc332847304d90cbe33482b7065e0cee41b82e6865f0c7433482b70cca11cc2b982890e52))))) (q (q (q (ReplayFast.packedGroup 6 0x5262af8042827b01ac0e2411780422bcc18e8b17022e109c2ba8ae3034e18ac8b08b0b08720c1c46b82ed1629045e0108aed063a2c5c00d8b15288a2c2c15985f515c502a632487d2811b0e7408b88b71176041c42588a10ffa0e0c2de85bf067a077c2be80810f49009625190db0d1208fa010c08d01720234010802507a20eda010c025011a04f48b88347015208ac2c388012236008450394450119008601080250e3a097c11d413d84da0086012802102790096054808d004a45c418e8021175a2d9c0138c6d0b0e05a4400911b02f231140fc864b17c2474c64583c7233e0d7404f860b0c2a09bc91e8c2502920d4a0bcc021011a0c740129171175a02a45b3802718da161c400911b1e2a0d341b74025811a0c7401080a9004a32d2054d459011900960128b66811b008433482e7297e05e2010c0a908820d8404683b7004202a40fc9459011a08ac1a3823b0b0e0acc0d3862d1002281c0ee911b22c20a846a683f1069107e6220922305e602e41f883c7065d064e21c83cc81530a14046c08d089e008432480a9118251641b08b8d16922efc31681a701ea31a40c9944518a5064e31684390326235a07ac421034e07e42bc816b1ed63d3c400911b11420bec07a8d4c815302340548027032102a6046844f0152280c8dd877707961cd40c8867b26fe032403c886d0f2a079c91941918f72316a054c8c1079e02a43168db5087206bc407881111ae1f2c12b40a980420b32046c021041e0c141a788c1068616bc05483c72376467c3bb834d013e45841ae87350c26182c1f7819f04de48f4046824300d216040c885ac848716bc334830f063e1d344528795048617fa187c62d16c60774611408d811a2d8420e8b3e81530d0c324835101522d3c2c381690fa6069c4028a3b0ab62264974821d0be23222054c2b3061e10e40d78db516c620443e585f101522d721a8cb2d05662f2a1a7c305041e19a41e9858702d20acc40287fd14063a5404f83cf133a0ec49914305a8b2083c17ec5f500360be63dc8c9c841f0d0c010864905f22c9404682cd118218ac5b881fb034e083c49d83c72376467c3bb834d013e0d74483860b0c2a2e0c5be85d3062605241d8824121323e4484f85b10a7214fc43e420f88721f9446b8ba90ab6083a17cc02128b20b320c9c5f103250ace31682b285eb0fbc76441658af20be423b81651121095e01082cd0c5a07e432482570f7206aa16dc7b9186d0b363dc8b9c855f04e415782b982d205b45cc42b38352094208bc649022d0a0698b919500eb01d40a3427f8ea64e1a054c6490ab6126c1ac88d680431ee4140827f0f762f4405483d3004a069c0c2802101da316c14185690be232741838a1915ea0e2c8cf428397a219241f1862b1926235c335849b087222dc50c9177114246ec2dd872f0c0e151a0bac02118b619243158c9d0cd622e444b821c81531eec14180ed160a1fc49aa8707193a316c0b18175061602a41f187531ee90a0e10882810f761dcc2fe82b90e5206142d786690ade128c141428989ea1d4c17d8c3711f6107a141c2830936324a141d0fb0e3630da140c7bb050909fe33488c10f760b9a131c5fd1745018e35b806284b3189c1e242478bf607b211bc3d316d10196169806480bf1a0402f421d8c620d420dfc0e7086100860e78020804b13fc012408d839e0232066c4dd0a3500ee01d80cc81fb03f481741b3882e09041d1834e835717d464e41938ab6318a0c8c48b00e505862a9814e80f71fc40b081b3032601ea0b0c44d046e08b40ba804f0c2605820c1c183085607f419a8447037e0efa0bfc7051b5503d610e853f0b7503a686b85b721c1019e3ac82cc80c70ad4217402780ce00860108191056603a401380630c32467c14240e981be0a12013c0210566009c14481c70042064401382d9050a0f3c22780c9034e369422787971b7a0b5407480f503561cdc0bf85c483232abc01040df8f2e113c6de842901de037c77f826281d3113c21482d51dfe4504182829105fe098c70c824b06aa0bf421d825906b6091c8c891650506251407440df88520b5407780df08620c141488191005105fe1258db880430084159806784d60f4a010c02700420bd40bf828107a60a141699353297e05ec31587b902f232741de828b01be00a40338a1904fe19ea033c579034e193c0fd871d00ce203c40883c314510a06010842b293505fe21582f3079d0086013817f0c9e09ac14294bf07a618ac3dc817905021d7c16d802118f50b6e013817f04d60f4c14294bf02f2069c21c871d24f60f9a140c1a703f60a0464e88010af2446c45082fb0b7614fc6a6417f879e04c411d4021878219ec3bb86f3004201dc0bf81c481bf0b6c08884f901be03120c8c11505f904b622c80b48237442c39c408fa3ea1d1a033c43902590196322872d011d009e013845a80870ee42424027804e19043af844d0cd20d84142838f02060324039819109164cbc03285831699009e013826b11820a12013c45b081a046c033840d0dd219a408d844d050a492408187350e6e284c064831300721e2402180271339116e374845a881b1ba4206445b85660f4a206d32f050905fe320817e8323190424681910afe16b44af8ed682ff160c0bf840c85db17c417642cd8eba01cc081427b84f61c0416641bf837e01e2222c78d06d9) (ReplayFast.packedGroup 6 0x203c44b81db0966007202bc42702de45846248057186503d632a863301e9096651181ec83df038433085f7187617ec59f8c4504b22e0c63c8c370f6a31240f684511332492446e825503de3b84619942b07521c1c01a86f084b303842f68c430bee30ec2fd8b3f02d643b440287fd04b22c0c04281db033e06a486f8c33186e26643da8c4884b3457c0704257875e05b44eb424d8bea0202125c5e3162d052e33e814a83af0e6c77a81d71f31046e8c4811a8487069c0d48bca847f35ec66b81d11b49087e1d283330ea6106a0eed05d1e1e075c7dc40eb889e0b541c280eb085a06d471641cd82ea0f82001c429081617cc00180e702cb0fbc7624157a1da056206cc15921da200488d807b086a0b9c10d823702ea19546da83d71e9e39ec50c40a589ce011c24a40a182c605e2030c0a50bda055c0528061177e31a406c8c710142087a0abcc6901b231c40e68b4903ba31b40528061177e19845c6816b02ae2c1c61e8801100a17dc45087fd18c60d8c0428c5303b611247054157814a01848af8bbe81b307345a481dd18da18c40528061177e19843cb845102061cbc9248ee1047e0fa45838157144617dc06c8c6518c605945c6423f823e01845df80a502063a542288797039a2d240ee866124923b841f4815701b22e340b585f7006a318c0428eec81b3198431f815501b225b493141f78caa069c0fb406180c2316c21a81df171a090c5a481dd047e31b2121c1df014a17940ba423f814a2bac4078803226e1f3a030c0b9047e0184638423f941e0292030c0a50bc61e2c1e38c6d00021dac62940218042018211dc02105dd08e60108a76810f0084043423780423302119c02116d108ae0108cb6844b0084646420f804232ba0efc02118de178c0ef8c71041e087e3da8c5a841f00840e68b4903be31c421e8c6d15d620443e58c6f084e458462983630f9d077e0ef94bf18d9077e01081df18d231bc0b78c5b039a2d2421a89c903d71d8c0cc41df804217b463741dd8042178c63741cd804217ec63741bb8f6a32c20dac2d50e1e45320b2c16b02c906ae3cc879b0071064e0c98199889e505a0c9c1cd29690646328857913c5061629682e905d63da20c1c6b70cc505e631f8d96821306bc88d884b021105d601085fb175e33042fa802118de006c65e415980422eba0a4c63d11c904be28f93e8825717ec08341178cc204aa04dc0210135041e01081068213385c982837c820f026c04140e18042311a012c4a30dbe0092052c02118dd02760108c26812b1ed45f3409380422f92046c0210bf62c62041c021163102060108cbc80f70084651404f88520934674824b1b1d010e0ad8198804f044c0be812e8043020c14280210102020c03d8191079e10ac509810300ce1134013876f00e6013c1eb825d01490086040808300f600841458191079e0b34013806707ae192c2af804305b6061c049408181060a14040855f0106008414540818042023410d802701060204a5f8183026a18ac070408180420234041864f059a18ac04082db05b219ac45b911b1b6a027450140818042020c14594bf010204d2046c08300f60642041c083012a0234374823a811b020c81f8021010602541198027065a17d4151864f0882529c1a38b3d100622e404640958262020e0418425021201ec99c8bbe8107020c084807b00420edc5df8107063a087c04a813482132abc041807b0c9e041c2af80430f762e3204ac0951719041e03d8c30810701ec0108b0680f701ec041828481c70c7c5b340a982da2ea2041c7bb0105023612c85fd0549020e03d802104660d1c3168aaf065a534c40188b907390206324804280f71ee4334808100f608dc0108083067604d4081872f14261d8c74a828b0abe192463d862b03520e940464083810201eca5f87b9079e19a411b8021026a069c145855f050617c40ba407b8106284c010807b01020d0c3cb866708a23a5405482cd05fa0b62054c1ff085a3b840ac804f0471020e3dc8081079e008403d82d90516157c3158083059a02a4070c193143102a621681fd05aa113c8dd8777079606d411281bb00e6038414840838102008403d82d9003606aa03dc0810cd2020c19d8021026a192416d828b0c56157c021866b059a22e403d888714aa0612041c081079e193c010828b01062864a5f81351b6a446c45b855f0291020e0418081079e07ec010828b0efe46ec8cf8777079606d409a860b0c2a02b42fa81bb05f218ac2bc87b90ea60e7414488b9030a225c071859508ea14ca041c081079e0b6c010828b059a534c400911b010628646da94bf0269020e040802105161dfc0bc813481032abc08b821f1d2a5164010831d026a077432481030e5e284c3b1862b041e02a42af89ad127619ac0d483a5116e22ec8ad884b11421ff40838109070616fc2de808303be34b42be808103d502a62af80a8841f045c10f8021063a04d4a2c8e9503ba19245268b2500862cfa0eec02115da2b8c1598b0a822f1eec08b41498c5619aa08bcaaf022e0c7401081350292511431581dd16e20ef459241dd8c560d440ee8db50566203c71c8b3e83bb0ef45a7414980420c7409a8649022e05e40ee8b7102922eea0eec62b0bea077404a855f032624ea0bcc5f503ba05e45b8801b17b90776621801b170505e68dd872f0c56025408583ad04c5)) (q (ReplayFast.packedGroup 6 0x52fc11b81af089e032422b83a7013a029c0bf80731e361d8c577414b804e089442e911b1b6a05d2072c8c102ad03660ab88c128b2039404980f500c201ec0ab8797089e052c04e832101c206fc6de82d5061645fc18a8735019252fc4368e4901b1052e0ab844f0296516404980f500c2009c112807b0866029c13d817f019252fc03983f9046e3c6c18b81af1b5e1d8c70d414ba8b2115403d40e581ea018458782d3006e528c04080a104721ca407285fd041e124423b906681eb51640ab88c1012603d4013822528b24c6403d40f581ea056403d8027044a0e841998343082a10cc0a581af02eb17a411b414b84c2375c40787bd05c6097a07ac07b004e0d0c102817501ea052a0abd45905cd027e239802e804f07640138e9501720b9a013c027288a0b9a013d4450efe024c0ab809b005e076403d87772376072c0cf8027046634940568341070208e2013c777046e024c0ab8061034e0ebc04f8026833f01ec21a823700c205640ba86391e4a08ca0abc1d9288a01ec1738e952376467c3cb844b0de61ddc04986190c8e03240cf84350446203c401824b00e60c4461c842b2466058c0ab42618cb2088a12fc21101c107661e382e703b20f1c03d41d9820e0e7c74a809303b2067c1c683cb04660f041e480610efe009e04e8415086a08dc32a815d04ae0afc190808102b2072c01341d983b20f2c11941d98de6018474a8093086a10541cf877f0eee0f2411b8659039602740d3815d04ae0afc190808102b2009e013801c82971774040412da8b2035a07fcff503a23eca06bc44108be0fc405c94450bee0f6c06b80ff025a15ac3c585ed13ba0dd4247412d8882117c1f880b907b617dca22878b0bda27740a8804d06ea125207fc0470259035e05c83db0882117c1f88aaf288a035c31e856b12f20aac954814b023638b206bc0b907b6110422f83f1288a035c1ba878b282d035e55784410e52008405c83db0bee097c22f83f106c245ec8af944504c2178c3c985ed01fe035c1318ea1027e09b20bbc1d902ee320a136c72b0039098e0b3819081af071c06b8bd31f31097e220836122f61e0a0c2c1851ed903c6078833f03890976050871b17e10946223946884970c3497a4169855e0ae45c2408380c205a40414245a1a2435c2598f2a829315ac0a4422f89b24c5a115c5a706fd081e17b8b4b168507de137925283230644122837911d907b67fd81ed1e1d07be694823e83db07447dc41df9ff207447db41d982ee06945eb41b9869601820c8c245032212f42578f3c83233ccc25b90e481c7183497d40dd8c7a25e473b861528f1031616b80dd018a13ec15440a1824e325c135822b014200840718127192e067c86f8bd9034e2432071c1311972038c5ec865b087a01840938c970142008411582bf174a109c0dc8811109a24340988cb9024e325c0508021058e458464240e380c208ac071915f005d038e1158127192e31e45d280a10042076440288990bda32cc3a9821d01c632d4a6a8c84826304c40308127192e08ac0c890df033e05bc5d28639014200840ef82511909077e74a81918456049c64b816f174a27743b180a100422f64098806103b22004425890f13323212098c1270262325a093c1df032232d40938ba503fa0284010818f005e08ac3cb844f082a06643b1899903da32145ec83a9106622cc0ae833100c20c94899801c824f06440508021045632d40938bd9086a07dc2c84127824e077e3da8cb8824f32d40508021045626645098c850ec610cc0d481df00c218e409341df84562664642818f005e028401083a910e231042098cb50352449c659875f1476058c36e8c1f067a122405441918bc608aa0c7c0a1004208ac0c78bd90bc617b42fb8cb51966279c654418fa2be08aa054c433045d02862fd822a811b128c86d86e512a1020e0548060805f020c0178af3011a2c343da8b1b106e2c5c22889990f2e19842f6932f24922c54082819f014218f42fb85fb25522c443868553093613cc47f40a1810600bc579808d161a1ed458d8837162e17b458a85791626091c57685f7162217ec23b818915c502360c78061011a2b8c0178af30106437c0cf85ed162a064458594d5162e087444a88a10bee02820c8c18f00c2020c0178af30bda2c543a98c7915da0234571828f108e216c10e824a831f00bc3748af2805f00bc0468ae2805f00bc04181df162e063c58687b51636266458581eb1165063e0ef8b170caa00bc041818f163627743b1811903dd063e0ef8b17005e10f40c78aed0c723c920c7c1df162e00bc041842722c22c2c1af8206805f018404185fb005d02860c88b10805f077c5718b17005e2c3421a80830f6a2c6c4cc85ed16162c541d481f715da02844eb402f805e020c2fd8083043651242f181c6805f04c458d843d0cb60f44041808d15c600bc0dc81df10222c5c3e5825d15da522c1ec843f031e0ed4585425d81063d3c0b582078bda2c52017c1a5034e2c2c0178b1683df266458541df8bc6020a0edc5fb0041038e0ed85fb040e2014422828f01c5076e2f1809a81eb114c13887b5191e20dc50c4065a3523a0202bd4b10cbe11440f68ee100c9007662280e10bf617dc2f68b3f1876310c0f78bbb01ea2e0c070801d02c605b40bc81de803b19540d3857901ea2e0c02b8c371ca220443e585bb0ffa) (q (ReplayFast.packedGroup 6 0x9bc71e813682c3046408990f0812b02545e8403d898a00f20aec4c70079056625f803c82af11e401e414d8ac200f20a5c555007904e625e803c826312ec01e412d897200f2093c4b70079046625a803c822f12cc01e4113896200f2087c4af0079042e260803c80f30cd403c4109811204e2046c0df0119041e2fd825881f3079c115405f8d1e017a07bc5d10339029635a80a481eb0ecc1d783a917e503ae17b8207166503862fb802681a317b4337866d27a10216042803c819f038406880cf287e00840768c79165a042c2f181350ed606bc70b881310221f343e585f7053200f2070d43f004203b401740d38aba00f2068c16f16d5033ea498b4e818b18f401340ad815a0312064c06b1d524b3c0e240c38a3213f40618146816b004400c80b4810f021c01e40b397a2069c65040a98d7647c2049c49b007902260e78168810f0914a648f27096e433a03cc3c11d99019e1e0807906d90196044803c80af13c40c8803c807f11dc01ec03d01ca015c01f8ba300ca30f4655406581b22d7202bc0871002446c01380d900ca2d143748b29009e015c18e899900ce04d202bc0d90dd2015a032c08718c6009c400911b012601943748bd48127021c06f8c610dd20364630842307a2488c8b08c1317a60342032cdb512320192043c02701be036401f8ba3010e2d642f6801b16ad021e01380df100a22642f68cad043a32aa032c0c91901015e0278b2916be4ae4570404f825a009a01ec03d192500fe01e87bb192500f6013803d05be06ec01f804f00ae45242b585fb010e008202bc1bb004e013c02b809300c9015e01381bb007e00f416f856b0e5204c438d9050809f2e8c01f8553004e06ec01e8639009e00bc2b581310e3618dc06a9454809f00fc2a9804f007a0c94067814c807f013c01e8057007e2e8c6d48e8d1001015e02b802e80cb06ec0328635026101960dd804f007a00bc09880d30e360192033cdb51901015e0dd844f004e197c027821b297e26642fd87ad12f21e2c0708020807f009c01f81ba809f1ed46588bd5004e457c017803d05be4524227865f0f5a1d8ca5f89990bf632b46408b5d035a0ea4030887100ae2e8a01ec03d17aa1ed46588c3b00ce047c013865f089e1ebc3d6872f0ec610540858e810cb2204c88d94bf13321dbc3e6885d026a32042a680a9116604c460b804f00c1024e095809316b9019e0dd803d17aa30ec22780270cbe1eb43b1802f000652fc4cc8c63195a22cc640403d816630ec5d187b51962009c209915f297e26642f68135190232ac138803d00c22d741eb8067030e045a059c027016630ea072c5ed004d03860e78c81038e2f4c45840df8bc6009a06cc5fb004d0346a248c81038e4932064c999196103165749197171102b60688afc802f128c3448687232a005c00c80f8813f0e6c14f81d6813b0eac625409b9f463e8429c8f7a810f091c2fd89990bc62f4c0e3808728ca063c39482c50039024e04985e3026a26646408a13222a015c3b18061229206b2049c4150bc604d45ea899919020ea40ae8193229203dc16a842d0521021e2f181350bda091c0938bd50e3232aa040c5e5004d01ee2ec849080e719740134009a2be009a001c0df089e06fc3cb8dbd061645fc39a818d05aa0c5421480c5000609e41288027025a002403b83e5173a09a45be893b16e20e9c32c8073102a474c0ed4073909e52fc5d681af03d60e0a004c027037e1e5c2278dbd06160b5406f8429018a000c22c917f036a031c07284f5001218e44f688071116058428740098e2e0c0412d8192800700240014069a49201c4997403385760c62013c027044a036411980690126069421c803300e6196415f87bb02b101a6019809b03f200ba019c2e7013600bc460809b005e01cc1a1807b081e009c112843301b208cc1d28333012607ec0d282e7089e196408c8223057e1d8ca5f880f1022056478d87ad046e071c3de884d0c26182c019825705a20df4040826900d20c540be81130b5a03849168ced05c20b94801407380c209ac030809d00f603ac11b82e7004e089406c823303520ea4064833107ee0ce407a808700e61d7404f8093038e20cc80687630f3a02b4805409f8cce027a043c087019103d6013822502061eac0de8092810f021c017807b01d608dc013822501b208cc0d483a9066e0fdc0df830b021e3fc2064c2e7089e032408380731ce203d2083c07b01d608dc1738027044a036411981a90752040c92a40f580f603ac11b82e7089e0324013822501b208cc0d483a900e61d7407a8a13015a071c805879d201903d603d80eb046e0b9c013822501b208cc0d483a90f4e495404fc087013d027604e823701d752fc173409d80c2021c017807b082a009c11280d904660ea417380f507aa027412a809302ba0c843b980eb01c103d6013822501b208cc0d4806100f610541d48159224e020417383d50ebe095404e815900f610541738797004e089406c8233035216bc1d484330126071c575815d1ffe203c190879d1006113c070822106ad039606f80a081b3041c06c839f004e08941ee83d707be01ec030809d0866105417394bf1182113c11b81cd01260844070823b01ca1d4c12640e583f60ccc1f581b305a2042442040d98136009c112945900f610cc01780d901ea01840ab841501ca024c0a585f50102) (ReplayFast.packedGroup 6 0x1e7483a41cd85620732069c0d3005d09fe0628203228d09768f3825c8113327401f80a0804f022401340c98192009a01bc037004d03b6076802682d305a401340d181a2009a13dc849004d09e6995802680f701ec013408d811a009a138d483004d037606e802681c7038c013426d8ea2009a0bcc179004d064e0c980268333066401341498292009a0f1c1e3004d02fe05f802684d74aa4013415582aa009a045c08b004d09a6a0b8026802b005401342639446009a130c939004d097e1ec802684b32ddc0134257a87a009a0b3c167004d085ea32802683d3498c01341c98cda009a0bdc63b004d05c632f802682671984013412b8ce2009a092c66f004d046e31f8026822b052c05041118226179a061c7110185036e36f926106e20c62067c0270c7a1b6c08d40a78bde009a02dc02700122f4432c81fb0ad6028427a80a7022a0504088817124c6016c0308163193a18d40f485e3006d029e0139465186e15ac050856d014e0514a1e871b0e520fb41f8831b003e17b40f140a7804e051c063800917a219640fd856b014215b42a98053804e13d42f185ed194232742bc862f007e04ca015d0811ec614248324005804e001401585fb0bda0ff422f81970f2e0bc40418d7c800b009c0158005080e185c1fe84030bf6178c2f685f729320e4c3d0805312f24ef48ca80a70a5e0bfc39485e10039029e6f08cd9022e379a029c0270bf617b43d085f70f2e1e7c01782f1010a3362015c02707fa014ca5880cf2932009ca58860f221e05ec2f180db0bee085c024879702ea029c04a8171034e369c01385e3000a0ff420180770656071c01587fa81b7009c30b83fd024a08b477081c8814f1e5c0178095010a029c9508cd8819f009c3cb80cf05e1014e01385ed004e17dc02940a7834e369a029c0270c1e443c053812b0452178c8ca860f042e04bc1fe910f0092029c095922904521e7c22f819f0f360ff4201861b0f121e4c0298397013a095a053c0270c1e085c887804907fa1e5c24f80db028a15b48bd93bd014e178c04a85fb0bda05d401082292452069c8ca8cd51b76045c6db40438c46167c0214241925a009a0d9c02f0366007403090270482270212bce6b19ce045c7334255a8de009a075c9bd004d027604e80ea80eb1b94037d19300de01d2128c771268d092e023824a849b043c77c41898af206220e7c1cf005d092e0268150847b1e8494f421f8a8a41a4089908283d315e413f415f85aa08f418a41079fea3fe40898ff281eb115407a85e7022e3c0a07ac611216d027607a809c814f18fc1fe83f5002a443a04bc097020d022631e8386803f009c00f821f09da1b6c0c18145028615ac06480a705860aec01086db01921c142f685e3244607a498d8df102be1ce48ac8713085e2ee40eb83f7287a03441c9834102ea02241b28fa482bf03243828192803f087c2768027003e0326a2d87890331007e10f802703d215ac0a18df1014e178c336866f0192007c0af91d0848f266401342278ad6009a10fc933031e08568339081022641c20f3c1e7042a44040879104842b04c408990fa83cf43d4873811921dd073e0a680a083173ba408b8f7082df05bc8614107820e43ba0b7cf23022e4312083d0fb022e3d1a06bcf07024e418204bc097021e049c79a4097a1ce04e479f4037812e328401b8214812f089c0e780d6806f041c0b7863f1a4a328462281e700c200dc16992b11b2e062c0b8817b01421ca438d9051064230941858d4f012e09e418c856d025e4be411041e782de328431f8d25188a10442f692a9133217ec65d81e70ad6322c0b6863101421c6c10f424581be328211dcf0702623c3211ccef302323bba11bc239046e04e40988f2c84734344795815921b908de793810b21a508ce09c90648457406c09c901282e318fc0b84225804e089433e85f712e21252112c5f70945088e3c984448437045c80b41c38436009a081c2b7020503b62b5870701da070a0dec1bd21fa3d2408b90f084433c3c833811720e106f60de90e9024e3cda0dec1390379086e2fd801a842304b478541bb83763c2a107c3ed2369081e9f486d702a107ae0f5820720ca043c8374207826204648304205a0ae4154089905a83f34374868811321ad07de8ed879483d741b4831811320f1070e31e867101c639dc424805102d1006e08182b703d62cb406f8b67004e033c59280e1012617b45b185790036070c0309449169d07ae06f8b67004e033c59285ed0dd22d8c00d806082072dac081802703cf037c0cc8763133217b45a78b2d16ce1cec5b1410382062daa0edc0df0039040e01380210c7a4aa401380df004211444cc863d0cce1e5c08185130e19040e0138451282e1e2406f8103004217dc97c8a231332199c1168035033d0766049904a83af0fb494a41cd868a3f8a0e5c0851e1507063c98f04813b03ac04e8bff074a2fd204ecb4b013906fe79c810f1e85067687990ff022e3d2a060c0c1033906ee83c815920c5067e0cf81ba837b3d040878f4883773c1c78681131e110596020804502c906ce0d98327064630da0d9c443181506be77a81ad8b6e3c220cfc19f20ca045c837419f825a0564830419d8a2a13f20c8c5d9004d063e2b68026831b17a40e04187801a12520bfd3171326053a0bec1f7072d05d610a8ca082d317b42fb9476826f)))) (q (q (ReplayFast.packedGroup 6 0x42c6f885cd0142007c83d40a1a77a07b2019c0bb006501660858df10142007c05380b30b5e06442e585cd278e422480e902f1c6a498402c86a5054e42c41bd8031104e20ac8d187f7049234d40d883431fc2054c23e40b381ca02ae8ca80ab0945029e04080a704b24654055c67d030d028601080a70319007e09281c90a26007c15085c30133465425180190f91025e27286d68113022408c81311f9902267eb810f1fa10196032808300fb08e4778406f833a06fc09c812721d500ae015800301be05fc07281eb0f2601bc08a800320c6413482c8455011101be00180df02fe00ac0f5878900021e4c07180c501da09e40a493e104d601bc83e904d20b21e8c399402b80060394015820680eb1b6c3588193231101be00180df02fe036400d80e500de045464e8009194202cc5ce802b051e024c0b5826f23aa3eca037c00301be05fc0a580a100de00ac0f587930bcd00ae00180c504d6037c0bf80e5049605a424a802b01b901be0018475021e07ac308879320ad00ae0248041027e00ac00180e300de031413c80ef04e21b0c37e828b02ea076c17481d880df000c0248041027e00ac07293e903d500ae8ab80d900560c62024c00300921ad435980970f3a06f2024c00301ca01bc027804880b704b408c8ef08093000c02b804904e2016c049817480b7000c02d906c80df4f1c35b805680b7000c02b80e527d203bc0ed805b0216440486382e92141016e7908f3f05d23c5a029c06d12cd012e5918299172501260bd80c527d100ce01981a1034610da019c2350426079441687e704ea0694086402b80da4c8200fc17b0392166c150400b8b8e0a82003c04b1f6d000e00f8227031e000c07286d68007002c0a38007044e063c00f91a7005600cc18980030606047c12e90511eca40cc230908080670c4c164402b803e089c0c78032803f000c02d8007044e0284005818f00a601bc00f86db03060c0c024401f800e000c0c7800b044e028402d805300de007c03a802b022201f203ac007031e002c11380a100b6000c029806f003e050c08f81f3005601f408990491eba3e0c03a903d0196129481540759a320a54414883b015501be0378793033d01be07a83410bce14240c54003844e1ca40c78227000e0a748c48199089e016c00581b50006066c97180610d7601bc06c801b075e08140cf92db0286075a037d26102bd016e11380a102ce13d40048bd10cb207ec003872f031e154c06f8ca10126151c44880e501423274317857910ad014e005818f00e900ce07291c2800f037c0c78033044e002c07280068067014c02d8033031e067c0b38227031e01bc04c80e5011102660a1805300b603ea037c14300a6016c07d806f0286063c0898033043e3e22037c143063201b4029805b0066002c0c7811f0c22415c0f994511ebe412c83784612059001e24784910d0219fc0088589000d016e005818f00dd014e0c7822700a60a7401980a100b6002c0c780df0501016e005802b031e067c10a814300b601f67af850920c1016e089821f1f05012e7d981131f6100ce01986e10096050c18c404b80661b8436f8167044e063c029870101ca1e4c0258c0b0112099a003c1c9024a003c00684fd000e0a82029c67d01ca123a024c72b03b5010e06f80b28067063c11380db00860124019804b81ca1e4c8e180f520ae179c08b81c08067050c01940498086063c06d800b0e121ad435b82ad00920c640c78789001600240a38e9d088e0c6c1ff879301be03640be4049831e089c61a800b02861e4c0ed80f50309010e0c7800902ce089c050800b0aa62f4402d81fb0cb22e740218709055a30dc06a805280871c14021813b05ba0dca021c167031e010c082800917a2089c05084f50aa631ec12286590126463470b404382ce063c02d8b9d01b6002c18c91c100860aec0a3404382ce063c11380a1001630d41818c3701aa242438d8f790a8a3d42005c1c9024a063c00580c10d0e010c06f84a28087002c06086870cfe089c9ee814501860a7c0c7819f0e121e3491180df0f123c6c0ba80930505002e06f810100160504021804b01ca1e242e386890d1e1d240cc8739063201dc13080d901e1010e06c818f028a0404756800b0c3a186c0a0801b01ca1e4c3c6809f01ce01240ad8195008608343a4809906d2470403e41018016187430d829f028a063c0cf93c30201012e30e861b0095040625191950d120064072858881cf039406f861d0c3603442e3809e809716748de400b8542002c38b82a100160404073804b1ba6373417481da8203039412d82a107e6101410181fd044e040418082010052051406c801b032a08fc152807705460994154c3fb080207fc06f8789263e071a151c79307e61004580425b85420fcc202820303fa089c08083010402102414f86b704b61b04151942d01b20a960c782a1053e051411381ef033d0a8e0538764853f089c0c788f727d2469c02685270cfe05ec06081c90b360a7c150c623000b0fd4002429f83fa0fcc202892106023a42147cff7051e3fd214cc1a9034a2dba148c03f178d0a3e0878ff28517420483d811920e107be0f7802082c305841458131021e440a145d0e9023243da142c2851fbd0a2677d8ef702623bf20b0d10702c243f2118c29d0e52060c11842859faa044c7e7411da62a04740a74283a0e2) (ReplayFast.packedGroup 6 0x3940218155006e069c1b28bdd179a0bd42bc803f0c5e01ec44d821d0b2e0c245de407b9106222c03d8af1029a02140ae407b842e095c5db80c709ea07d201bc0370269010e05d80090172038406f80e50086325464c803f0296418a021c0d901c2008401380bb00f2010c03e80b901ca01ea03ec78d001202e407080d901ca058c0e98109010e02441fb826c80f700840d481330ece09cc63b8c75171e15e431781728087036401080b9008501e605d800900d303840f5406582ee091c3da8bda80bf074c08340278176009a02cc005024a072406f80e501da0a82013c0d90042002407080df00b201ac07592a1016e00d42388ec1008a09bc22481e900be07ac3c68789004e0aec0e78395205e01940b281cd015a3d52032c0d900420394041405f81c2036405b800901ca01ec02e8027010501767e58fc7021e3f2202cc0d900420024070805902a2053c05e80a71291016606c802101c2073c0e5802e804f1e243c6822304320ad4107401580f23be2008c0c12032042c80b400f839a40e2004c05d0172038406f80d901ca0024016800f002a009c00880a5013e040a013c0210dae027a008c009000a04940e4805d01be03942898623004e00442c4949d0e821e52013c009000a01740e481250a26188c07280d901be03840078015005a000c24a86810b1200640588023813e006a00ac005024a0724137849509221a042898022801f002400281250392017407080df01ca0054224822d004e003c28980ee804f001409281c901c203948e186b50a26188c2e3868900be1c2200ac0090392038406f80d901ca009c00a8c50804f036400481c901be0054004812501c2037c06c80e5092a449424887950a2610644aa924900d20fa2004c0d901be02040138133001200564af83768013039406c80df01c201740408015004e04cc02c800901ce4f1c05c912506da21a4058807d059e027200ac13304824f1c02885ab0f861254a3b8681002a4f3c28b4015818a0e1c00a83ed1c1e095c0cb4027810204cc02c80e101ca009a02cc0e101ca01648e14027804e011c0998449045a4f1c1948064804f51dc248808b017e009a004c009010103c6026805103d102060758081009a011c6668843005d020606c80b901d6037c09a80e701c203946288491018a09ac04080f1012b040c0d38094810303840728c51278e037c06c806501024a8416540f19fea3fe408c8ff681d702e4070802a80bb017406c882501c203949e380df03fe071c1f9840106ce36946bd8dcd0d06376203bc003026a36941dd8de480db093c081405d840207fc07080e5278e02e406f80d9048e0174137813d038a314467280770596270202ec24701b220941fd84010172038407290b5072e1e24036805d047e040a036d3c700da09f467289c081cf037c0728224819b0334808821b1df5033606681270272403a01dc0e701d6407c7d19011205e408439e8593007503ae041810f1f3d039e0418fa08177000c07540b381260214784408184de071c1c891250f2901f605d807d21ae042c86c407d825a049c86e40799dfa046477d406581be019202dc07d00b63f5c0938fde80cb036407280d7010201e49e3806501e203cc89280c5016501c601081cf1291019607380e501ae497c040807900e223cc032801a81cf039406b808100f2039c03893c703c6097c88a8179036501e69e380f90f5210ac03c406580ca093c59d807c81e30f041b640ef8c4603b68de80f70f29016e03e805b02163f52073c2470101036e3b587b518ed020606f80db01c6020206dc0d701ca031424880d912bd020604080d701ca03644af87268103035c072804d27d2125434085c70482037c06d85170266020206dc1ff010303640e3407181ae23cc0728151009a125434085c727d202040a7824100e2248428b81710a4e0122040c5cd1c8219f404040d7a4be07aa044c08905090356144822b02b2042c80840cd849a3bda061c1bb021608ca060c127025a406a05dcf2b1e52046479640b384de02be099812a80f701ec0fc4031800600c40b740a781ae043c09c8f0880f701ec087813121b1028682a810f20ad02461b5836d08523412040c0030496125203dd0d30232433a039c2ab00b3031409540318062043c09c8f2080633c7c09390c0803f0164018801f00e63cfc7a381191e9901ce039810b024e4402039d105025a43ea018c01f00620164039402d800a04940e493bd00a2169c28f8513019a0a84340802d02b602042c44073a0e204b4840405980b2007c1104059a4e603643c981dd003500c6001801f1e7e037c018400f824a0724248848f001e1a0433f80af09fa0a82018c093026900b6028815b225637d200fc01f01763c3c0ac9080803f01ec02c80910142498406080b32166007c14990cc803f49848598df1014e497c68a902321120dec01888271056468c3fb801f0b5e01cc2e181911a6a145c9e38fe71eee428c690802d0d3a19f41249193068608a200fcd1521124984859925f204600c441687db1be2007c88280ab1326169c7cb8fe702521402059c0b30183016487a80bb81be3ab203dd067041601ec00691930cfa064424740919d963a3c35a809081671ad4756919d001a064424a405980b2028679a80df01650166085906700b202841058df1003e02ac2d38fe103a2497c80e40a180b2)) (q (ReplayFast.packedGroup 6 0xc92f80df01ca001c1179195001a006409281c9000a002c04c80170542145489587a1094619f424a86c700aa264c678879307a20f6c132828d049e308c7be8f531f563bb47cc8fb102ae0484019401781ca000c07080df232a0034251867d092a001c3c98030801746540068017040607f410081ef0f4200a2001c003000e1e4c07080d90016003c0cf88250059003e00380e101b2039405b83d5006d002e003878b0002000c3c880e101be0364005800f016e0f5415e8135003a16dc7d99075037240b200ecf991ffe06e47f6400f8016001c3c5800100061e4c07080df01b204d40d7801b01fe04b40ef400b8006001c3c980e101be03640728009033e002c1e3800e801704940e4895f038e125424881ff0d02144c005400f8006037c09a80e501c2001c3c98009033e04bc0f493c701b20f041e48389051a024c0368fb28013001c07080df01b202dc1e48034800f038406f80d901ca0024007801d0006007c0128031004213dc011819f047a001c01380352542011403380830035009e07280d901c2009400e8003003e0024011819f047a009a011c0df01c2009406c80e5045e497c8ca87a1004500c66f68ddf022605646f2822f19ad008600f800f003a072406280e101be0394150805900420264013c01f0012038406c8205000e017c00d4025803e007400781fd004a4c74013851500b10096007801d03fa007c001800901c2037c06c80e50042145412b842b004a00dc0cf4027803e002405c80e101be03640728179004a0814003805f0205008600e81c9001e0314150801f000a037c0728030803f1e2400f80df01c2007475680b9000604d406c8021004e040c017c0b3005d009e05b81230069008600e80d901be038405c87891d5a007c78d8003026a07241bb804301263fd200fc0df01c2003c00e8ead0f1200140e48003018a002406c86db019201d400f91590e7213dc2998021054209fc0ff83fb03fa0fcc03b914500c6363c09b4021801e031400480e1003a01d436d801f0e7213dc299915901be000c00280d901ca18742e3858901a200647608022803f038406487050325007606c801b01d6003c06280df003a036400f80af038d007e00f82770042007c37080e10012003c9848072803f091c070800901be0084756801d003e021c3c480b9004e111c8da89c107660ec462d402781be008400e878901b21c1438082a9004e023c05140278356003c06280e50266112412885c726ba00e200fc021001e002407080df01b201ac9508035016e3b04137844905761c14380827b04a207c200ec0df01c200847568789001203ac09a801f003a0284074401f8012008400f80e101b203ac05b878901ca009c01b82c1050e037c09a8ead0f1a00f401d81d301a63f542db8fe4807b0024010801f01c2036407580b7001e1c140c980cf057605541048318806f08a494f40278042007c07080d901d602dc15d82c10f1a094c3e38e0f212e0c5200fc0df01c200847568009019a009c01080e101be3ab4004878d037a02e43ce801f0d62003c06c82630326010a013c0e10012037c0108ead010e03340ea878900de06b409a402181c2002401080d901ae006c02580d48043002407080df045e07aa007c00901c2037c06c8021001e00f4013803f024a00dc117804b846e075411d8f0a807f003c07080df21b600fc01e802701c2037c0078cf101b20084072804b03fe04cc00b404b8732090c64581a517c1010e04a8174807f0014120403d81c2497c007403781c2037c0079205262a0364072811b024a1e8408e8070804f037c01380e11d5a003a013c00f0012038406f80e5004e03540e48125000a369400b403181a2056ca4e81f6804f003c06f822e801f038405d80270012003c147401da012401c0879004801f01e43c4878d0176009c06c8021001202e407080df01ca010c01b801d001e00f409a803100fe00fc1cc804b00ba065c3d092ab0582383c134817480bb104c03e805d03a611547e2405da15a07841bd8c86807f038400480df026a00c406c80e501960aec3458223030206dc02e4031810e1154018403d81ca069c0d48bdd03122db412387b516e5003e00e803700f21e2401380d900420024072803d0102003c6ce8196807b02e407080df0079007605c80e101be007401ec02b0269007606c802101c203940d381a9007a003c1488bdc801f01e4070800901b2008405d87890086003c043806f03aa11542db8031039e3cea007c07901b200dc3c4878d0176009c05c80e101ca00fc160801d00560fbc11e81cf012240bc0078060807f02d4136918300020fdc2db8091013a415a00ec0b901c200ac03c82c10e0a00dc05d80e101be036414b81cf053608c407e801c807b036401081a70086009c01e81330ecd00f606c802101c2037c072803f17b900de02180bb01b2008407080df01ca055401b81a717ba00f401fc03f00c900f603c80bb02aa039406c802101be00dc0d38bdd0f12009c00480e1007a05dc318807a807b00243c480df006e02040b1815501ca069c5ee85790dde038431785971136220c01e807f02960572040c07d0b6e433c0e98fcc80fb43540e98fd280f715e4377839905ea01ec2cb889b110600f43458254807b021c03781d50b6e00f203dc16304a9010e03c87890f1a1bbc05d802701b2008405c80e101be) (q (ReplayFast.packedGroup 4 0x38406f80e5000200140049477045e06ec061823a8013038406f8970800b00040e18003000e1e4c07080e5000a015ca3b852501e204ac099800301c2001c3c9805700a2016c07293c70f221e2c06f80d904de002400583d1078e090c0c0400b8106010c50082688013004400a40058002000c003879301c2039405481ea8003070c00180e101ca001400580090002003400780dd012d003e0038793000a000c034400d800e1e4c002800b0006038402381ea8003001c07080030f221e4c000804702c21e740f3400181be0002004c00b0386001406f804100120006000813480130384027802a8003001c07080d900a61e2c3c9800100061e4406f80e5016e00240079097050e0f541e483db057a018437e800d23e21a7433e867f03321ce4009801702da036c65f40179fd23f7429b8fe280271cf41a5809b0b6e06a47e08fdb00263f62006c16106960222005c003000a001c3c9805701c2039400593e902a2073c836821120f1002e001800701c60384002879300ae070c06f80e5018a14c4135804d092a01240178134800b000c003879301c2037c072822f0156038c0dd827902fe073a001c0d900360384003879301b2000c92f80e501be08bc8ca800d094619f424a800b039202341bb80050085002e7fc8ff302b23bd2002c0d901c2) (ReplayFast.packedGroup 0 0x180070f26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35410 : (runProg 6 (evenMask 217) (s35410,get4 s35410 0) p35410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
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
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h39 h56 h62 h64 h80 h87 h88 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35410 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R (R Z7305 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4296,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z5353,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z152,Z3654,(R (R Z7474 u16 16) u80 80),Z152⟩,⟨(R u87 Z980 87),Z4556,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1735,(R (R Z5668 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z298,Z3876,Z7782,Z298⟩,⟨(R Z1143 u88 88),Z4804,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨(R u124 Z2663 124),(R (R Z6780 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z496,Z4118,Z496,Z496⟩,⟨Z1383,Z5093,Z1383,Z1383⟩,⟨(R u109 Z2115 109),Z6182,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3051,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z7375,(R u65 Z29 65)⟩,⟨(R Z746 u16 16),(R (R Z4355 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5389,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2326 109),Z6406,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z180,Z3716,Z7533,Z180⟩,⟨Z1002,(R (R Z4607 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1789,(R (R Z5739 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2524 49),Z6578,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z354,Z3992,Z354,Z354⟩,⟨Z1212,Z4911,Z1212,Z1212⟩,⟨Z1965,Z6058,Z1965,Z1965⟩,⟨Z2779,(R Z6820 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z513,Z4156,Z513,Z513⟩,⟨Z1414,Z5150,Z1414,Z1414⟩,⟨(R u108 Z2173 108),Z6224,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3211,Z7179,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R (R Z7417 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z894,(R (R Z4456 u56 56) u120 120),Z894,Z894⟩,⟨(R u93 (R u87 Z1581 87) 93),(R (R Z5477 u56 56) u120 120),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u109 Z2360 109),Z6442,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R Z7643 u88 88),(R u65 Z227 65)⟩,⟨Z1031,Z4690,Z1031,Z1031⟩,⟨Z1837,(R (R Z5853 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6618,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z383,Z4046,Z383,Z383⟩,⟨Z1304,Z4979,Z1304,Z1304⟩,⟨(R u39 Z1994 39),Z6094,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u113 Z2927 113),Z6853,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4208,Z557,Z557⟩,⟨(R u124 Z1443 124),Z5246,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2215,Z6272,Z2215,Z2215⟩,⟨Z3319,Z7218,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R (R Z7444 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z931,Z4516,Z931,Z931⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5611,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2412 109),(R Z6484 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z281,Z3830,Z7710,Z281⟩,⟨Z1096,Z4741,Z1096,Z1096⟩,⟨Z1857,(R Z5982 u88 88),Z1857,Z1857⟩,⟨(R u113 Z2605 113),Z6694,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z455,Z4078,Z455,Z455⟩,⟨Z1348,(R (R Z5025 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2043,Z6136,Z2043,Z2043⟩,⟨(R Z2997 u126 126),(R (R Z6938 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4251,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1460,(R (R Z5299 u56 56) u120 120),Z1460,Z1460⟩,⟨(R u108 Z2273 108),(R (R Z6312 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3375,Z7267,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z7345,(R u1 Z12 1)⟩,⟨(R Z695 u16 16),Z4310,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),Z5368,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6358,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z161,Z3674,(R (R Z7481 u16 16) u80 80),Z161⟩,⟨Z990,Z4568,Z990,Z990⟩,⟨Z1750,(R (R Z5689 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2512 113),Z6546,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 Z307 39),Z3881,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R Z1147 u88 88),Z4839,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,Z6034,Z1943,Z1943⟩,⟨(R Z2677 u120 120),(R (R Z6784 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z501,Z4124,Z501,Z501⟩,⟨Z1394,Z5118,Z1394,Z1394⟩,⟨Z2133,Z6192,Z2133,Z2133⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7076 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R (R Z7400 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),Z4424,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z5411,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z6414,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z185,Z3722,(R Z7570 u88 88),Z185⟩,⟨Z1006,Z4620,Z1006,Z1006⟩,⟨Z1815,(R (R Z5757 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2529 49),Z6586,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z360,Z4010,Z360,Z360⟩,⟨(R (R Z1224 u23 23) u56 56),Z4927,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1969,Z6066,Z1969,Z1969⟩,⟨(R (R Z2784 u120 120) u126 126),Z6830,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z522,Z4168,Z522,Z522⟩,⟨Z1419,(R (R Z5174 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u108 Z2178 108),Z6238,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3258 u128 128),(R (R Z7188 u16 16) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z66 65)⟩,⟨Z907,Z4486,Z907,Z907⟩,⟨(R u93 Z1591 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),(R Z6454 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z251,Z3794,(R Z7662 u88 88),Z251⟩,⟨(R Z1038 u88 88),(R (R Z4694 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1845,(R (R Z5894 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u49 Z2576 49),Z6654,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z401 u80 80),Z4052,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1323,(R (R Z4987 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u39 Z1999 39),Z6108,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2939 113),Z6860,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z562,Z4216,Z562,Z562⟩,⟨(R u124 Z1448 124),Z5253,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2220 108),Z6284,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3328,Z7239,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R (R Z7449 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z936,Z4527,Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5634 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6498,Z2435,Z2435⟩⟩,⟨⟨Z286,Z3848,Z7738,Z286⟩,⟨Z1108,Z4755,Z1108,Z1108⟩,⟨(R u108 Z1861 108),Z5990,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2615 113),Z6720,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z471,Z4083,Z471,Z471⟩,⟨Z1355,(R (R Z5047 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2069,Z6148,Z2069,Z2069⟩,⟨Z3017,Z6948,Z3017,Z3017⟩⟩,⟨⟨Z599,Z4262,Z599,Z599⟩,⟨(R u29 Z1477 29),Z5316,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z6318 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3385,Z7287,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,Z7354,(R u65 Z21 65)⟩,⟨(R Z718 u80 80),Z4330,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),Z5375,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z6378,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z165,Z3682,Z7490,Z165⟩,⟨Z994,Z4587,Z994,Z994⟩,⟨Z1760,Z5712,Z1760,Z1760⟩,⟨(R u113 Z2516 113),Z6554,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3978,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1192 87),(R (R Z4864 u56 56) u120 120),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1949,(R (R Z6042 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u113 Z2713 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z505,Z4138,Z505,Z505⟩,⟨Z1406,Z5129,Z1406,Z1406⟩,⟨Z2146,Z6200,Z2146,Z2146⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7084,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R (R Z7405 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z776,Z4431,Z776,Z776⟩,⟨Z1553,(R (R Z5439 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6426,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z189,Z3738,Z7607,Z189⟩,⟨Z1017,(R (R Z4659 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1821,(R (R Z5785 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z6594,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z369,Z4023,Z369,Z369⟩,⟨Z1254,Z4940,Z1254,Z1254⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨(R u39 Z2801 39),Z6840,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z536,(R (R Z4175 u56 56) u120 120),Z536,Z536⟩,⟨Z1427,(R (R Z5189 u56 56) u120 120),Z1427,Z1427⟩,⟨Z2203,(R Z6248 u88 88),Z2203,Z2203⟩,⟨Z3263,(R (R Z7192 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z70 65)⟩,⟨Z922,Z4492,Z922,Z922⟩,⟨(R u93 Z1595 93),Z5593,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6462 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z262,Z3800,Z7689,Z262⟩,⟨Z1042,(R (R Z4717 u56 56) u120 120),Z1042,Z1042⟩,⟨(R u108 Z1849 108),Z5958,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2587 49),Z6662,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4060,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1330,Z5005,Z1330,Z1330⟩,⟨(R u39 Z2003 39),Z6120,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u62 Z2953 62),Z6896,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z567,Z4227,Z567,Z567⟩,⟨(R u124 Z1452 124),(R (R Z5264 u56 56) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2231,(R (R Z6300 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3339,Z7251,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R (R Z7456 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z959 u23 23),Z4532,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5649 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6510,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z290,Z3855,Z7745,Z290⟩,⟨Z1118,Z4773,Z1118,Z1118⟩,⟨Z1867,Z5998,Z1867,Z1867⟩,⟨Z2644,Z6756,Z2644,Z2644⟩⟩,⟨⟨Z478,Z4088,Z478,Z478⟩,⟨Z1359,(R (R Z5069 u56 56) u120 120),Z1359,Z1359⟩,⟨(R (R Z2079 u103 103) u120 120),Z6158,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3029 124),Z6983,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4268,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1486 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z6330 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3399,(R (R Z7296 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7364,(R u65 Z25 65)⟩,⟨Z722,Z4336,Z722,Z722⟩,⟨(R u29 Z1506 29),Z5381,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),Z6390,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z174,Z3710,Z7513,Z174⟩,⟨Z998,Z4596,Z998,Z998⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u113 Z2520 113),Z6562,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3984,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z4894 u56 56) u120 120),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1960,Z6050,Z1960,Z1960⟩,⟨(R u62 Z2742 62),(R Z6806 u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z509,Z4148,Z509,Z509⟩,⟨Z1410,Z5141,Z1410,Z1410⟩,⟨(R Z2159 u44 44),Z6212,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7173 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4448,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5464,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6434,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z193,Z3759,(R Z7635 u88 88),Z193⟩,⟨Z1024,Z4672,Z1024,Z1024⟩,⟨Z1828,(R (R Z5813 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z6610,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4033 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1287 93),Z4947,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1984 39),Z6086,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6846,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z544,Z4195,Z544,Z544⟩,⟨(R Z1439 u60 60),Z5213,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2210 u44 44),Z6258,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7197 u16 16) u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R (R Z7436 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z926,(R (R Z4499 u56 56) u120 120),Z926,Z926⟩,⟨(R (R Z1653 u80 80) u88 88),Z5603,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6474 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z270,Z3816,Z7699,Z270⟩,⟨(R u93 Z1077 93),Z4733,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1853 108),(R (R Z5972 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2591 49),Z6676,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4072,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5015,Z1341,Z1341⟩,⟨(R u39 Z2034 39),Z6128,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2976 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4235,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1456,(R (R Z5281 u56 56) u120 120),Z1456,Z1456⟩,⟨(R u108 Z2269 108),(R (R Z6306 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3355,Z7260,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R (R Z7462 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u87 Z968 87),(R (R Z4538 u56 56) u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1727,Z5658,Z1727,Z1727⟩,⟨(R u49 Z2499 49),Z6520,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z294,Z3868,Z7770,Z294⟩,⟨Z1138,Z4790,Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z6010,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2652 u60 60),Z6770,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z489,Z4100,Z489,Z489⟩,⟨Z1370,Z5079,Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z6172,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3034 124),Z7027,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4288,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z5343,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2286 108),(R (R Z6337 u16 16) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3430,(R (R Z7301 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,Z7315,(R u1 Z6 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4297 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),Z5354,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),Z6350,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z158,Z3656,(R (R Z7475 u16 16) u80 80),Z158⟩,⟨(R u87 Z981 87),Z4562,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1736,Z5674,Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z299,Z3877,Z7784,Z299⟩,⟨(R Z1144 u88 88),(R (R Z4809 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1936,Z6024,Z1936,Z1936⟩,⟨(R u124 Z2668 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z497,Z4119,Z497,Z497⟩,⟨Z1384,(R (R Z5098 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u109 Z2116 109),Z6184,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3080 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,Z7383,(R u65 Z30 65)⟩,⟨(R Z747 u16 16),(R (R Z4356 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5399 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),Z6408,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z181,Z3718,Z7552,Z181⟩,⟨Z1003,(R (R Z4608 u56 56) u120 120),Z1003,Z1003⟩,⟨(R Z1812 u103 103),(R (R Z5743 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2525 49),Z6580,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z356,Z3998,Z356,Z356⟩,⟨Z1213,Z4915,Z1213,Z1213⟩,⟨Z1966,Z6060,Z1966,Z1966⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6821 u88 88),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z515,Z4162,Z515,Z515⟩,⟨Z1415,(R (R Z5153 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u108 Z2175 108),Z6228,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u64 Z3216 64),Z7180,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R (R Z7418 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z904,Z4470,Z904,Z904⟩,⟨(R u93 Z1582 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2362 109),Z6444,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R Z7644 u88 88),(R u65 Z233 65)⟩,⟨Z1035,Z4691,Z1035,Z1035⟩,⟨(R Z1840 u44 44),(R (R Z5859 u56 56) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2558 113),Z6620,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z386,Z4047,Z386,Z386⟩,⟨Z1307,Z4980,Z1307,Z1307⟩,⟨(R u39 Z1995 39),Z6096,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u113 Z2928 113),Z6854,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z559,Z4211,Z559,Z559⟩,⟨Z1444,Z5247,Z1444,Z1444⟩,⟨(R u108 Z2217 108),Z6276,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3320,Z7224,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R (R Z7445 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z932,Z4519,Z932,Z932⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5613 u56 56) u120 120),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2420 109),(R Z6488 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z282,Z3842,Z7733,Z282⟩,⟨Z1098,(R (R Z4747 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u108 Z1858 108),(R Z5984 u88 88),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2612 113),Z6696,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z459,Z4079,Z459,Z459⟩,⟨Z1350,(R (R Z5038 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2045,Z6138,Z2045,Z2045⟩,⟨Z2999,(R (R Z6940 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z593,Z4252,Z593,Z593⟩,⟨(R u29 Z1470 29),Z5302,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6313 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3378,Z7269,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z7348,(R u1 Z18 1)⟩,⟨Z696,Z4318,Z696,Z696⟩,⟨(R u93 Z1499 93),(R (R Z5369 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z6362,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z162,Z3675,(R (R Z7484 u16 16) u80 80),Z162⟩,⟨Z991,(R (R Z4573 u56 56) u120 120),Z991,Z991⟩,⟨Z1755,(R (R Z5694 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6548,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3885,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u87 Z1186 87),(R (R Z4845 u56 56) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1945,Z6036,Z1945,Z1945⟩,⟨(R u49 Z2682 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z502,Z4126,Z502,Z502⟩,⟨Z1395,Z5121,Z1395,Z1395⟩,⟨Z2136,Z6194,Z2136,Z2136⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7077 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3503,(R (R Z7401 u16 16) u80 80),Z35⟩,⟨(R Z772 u80 80),Z4426,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5414 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6416,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z186,Z3733,(R Z7572 u88 88),Z186⟩,⟨Z1007,Z4652,Z1007,Z1007⟩,⟨(R Z1817 u103 103),(R (R Z5770 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),Z6588,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z363,Z4012,Z363,Z363⟩,⟨(R (R Z1225 u23 23) u56 56),Z4932,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z1970,Z6068,Z1970,Z1970⟩,⟨(R Z2785 u126 126),Z6831,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z524,Z4171,Z524,Z524⟩,⟨Z1421,Z5178,Z1421,Z1421⟩,⟨Z2182,Z6242,Z2182,Z2182⟩,⟨(R Z3259 u128 128),(R (R Z7189 u16 16) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z67 65)⟩,⟨Z908,Z4487,Z908,Z908⟩,⟨(R u93 Z1592 93),Z5587,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6456 u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z255,Z3795,(R Z7665 u88 88),Z255⟩,⟨Z1039,(R (R Z4695 u56 56) u120 120),Z1039,Z1039⟩,⟨(R u108 Z1846 108),Z5942,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2577 49),Z6656,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4055,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1327,Z4991,Z1327,Z1327⟩,⟨(R u39 Z2000 39),(R (R Z6110 u16 16) u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2942,Z6861,Z2942,Z2942⟩⟩,⟨⟨Z563,Z4218,Z563,Z563⟩,⟨(R u124 Z1449 124),(R (R Z5254 u56 56) u120 120),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2223 108),Z6288,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3333,Z7240,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R (R Z7451 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z944,Z4528,Z944,Z944⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5638,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6500,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z287,Z3849,Z7739,Z287⟩,⟨Z1111,Z4758,Z1111,Z1111⟩,⟨(R u108 Z1862 108),Z5992,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2616 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,⟨Z1356,(R (R Z5053 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2071,Z6152,Z2071,Z2071⟩,⟨Z3018,Z6951,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z600 108),Z4264,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5317,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2279 108),(R (R Z6320 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3393,Z7290,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,Z7356,(R u65 Z22 65)⟩,⟨(R Z719 u80 80),Z4332,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),Z5376,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),Z6382,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z166,Z3684,Z7495,Z166⟩,⟨Z995,Z4588,Z995,Z995⟩,⟨Z1761,(R (R Z5713 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2517 113),Z6556,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z331,Z3979,Z331,Z331⟩,⟨(R u87 Z1193 87),(R (R Z4872 u56 56) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1951,(R (R Z6044 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u113 Z2719 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z506,Z4140,Z506,Z506⟩,⟨Z1407,Z5132,Z1407,Z1407⟩,⟨Z2156,Z6202,Z2156,Z2156⟩,⟨(R u124 (R u108 Z3098 108) 124),(R Z7110 u88 88),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R (R Z7406 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4434,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z6428,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z190,Z3741,Z7618,Z190⟩,⟨Z1018,(R (R Z4660 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1822,(R (R Z5798 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2550 113),Z6596,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z372,Z4026,Z372,Z372⟩,⟨(R u29 Z1255 29),Z4941,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z6080,Z1975,Z1975⟩,⟨(R (R Z2809 u23 23) u56 56),Z6842,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z539,(R (R Z4176 u56 56) u120 120),Z539,Z539⟩,⟨Z1430,Z5193,Z1430,Z1430⟩,⟨Z2204,Z6252,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7193 u16 16) u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3582,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z71 65)⟩,⟨Z923,Z4495,Z923,Z923⟩,⟨Z1606,(R (R Z5594 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u45 Z2394 45),(R Z6464 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z263,Z3810,Z7691,Z263⟩,⟨(R u29 Z1050 29),(R (R Z4718 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1850,Z5960,Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z6664,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,⟨Z1332,Z5007,Z1332,Z1332⟩,⟨Z2030,(R Z6122 u88 88),Z2030,Z2030⟩,⟨(R u62 Z2965 62),(R (R Z6902 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z568,Z4230,Z568,Z568⟩,⟨Z1453,Z5271,Z1453,Z1453⟩,⟨Z2233,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2233,Z2233⟩,⟨Z3351,Z7255,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R (R Z7457 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z960,Z4534,Z960,Z960⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5653,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z291,Z3857,Z7746,Z291⟩,⟨Z1120,(R (R Z4780 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1871,Z6000,Z1871,Z1871⟩,⟨(R (R Z2649 u56 56) u60 60),Z6758,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z483,Z4094,Z483,Z483⟩,⟨Z1360,Z5072,Z1360,Z1360⟩,⟨(R (R Z2080 u103 103) u120 120),Z6162,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3030 124),Z6987,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4276,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1487 93),Z5340,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2283 108),(R (R Z6332 u16 16) u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3413,(R (R Z7297 u16 16) u80 80),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7371,(R u65 Z26 65)⟩,⟨Z724,Z4342,Z724,Z724⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5383,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2323 109),Z6394,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z175,Z3712,Z7516,Z175⟩,⟨Z999,Z4599,Z999,Z999⟩,⟨(R u39 Z1770 39),Z5733,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2521 113),Z6564,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3988,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z4900 u56 56) u120 120),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1961,Z6052,Z1961,Z1961⟩,⟨(R u62 Z2754 62),Z6808,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z510,Z4151,Z510,Z510⟩,⟨Z1411,Z5143,Z1411,Z1411⟩,⟨(R u108 Z2164 108),Z6216,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7175,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R (R Z7412 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4449,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2356 109),Z6436,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R Z7637 u88 88),(R u1 Z195 1)⟩,⟨Z1025,(R (R Z4678 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1830,(R (R Z5839 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z6612,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4034 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1292 93),(R (R Z4948 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1987 39),Z6088,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2893,Z6848,Z2893,Z2893⟩⟩,⟨⟨Z546,Z4203,Z546,Z546⟩,⟨Z1440,(R (R Z5218 u56 56) u120 120),Z1440,Z1440⟩,⟨(R Z2211 u44 44),Z6260,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),(R (R Z7199 u16 16) u80 80),(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R (R Z7438 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z927,(R (R Z4500 u56 56) u120 120),Z927,Z927⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5604 u56 56) u120 120),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2398 45),(R Z6476 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z275,Z3817,Z7700,Z275⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4735,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1854,Z5974,Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z6680,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4074,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1342,Z5016,Z1342,Z1342⟩,⟨(R u39 Z2035 39),Z6130,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2986 124),(R (R Z6935 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4239 u56 56) u120 120),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u124 Z1457 124),Z5284,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u108 Z2270 108),(R (R Z6308 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3357,Z7261,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R (R Z7463 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u87 Z969 87),(R (R Z4539 u56 56) u120 120),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1729,(R (R Z5659 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u49 Z2505 49),Z6522,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z295,Z3873,Z7771,Z295⟩,⟨Z1139,(R (R Z4795 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z6012,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6771,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z491,(R (R Z4106 u56 56) u120 120),Z491,Z491⟩,⟨Z1380,Z5081,Z1380,Z1380⟩,⟨(R u45 Z2095 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3035 124),Z7037,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4290,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),Z5345,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6340 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3433,(R (R Z7302 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3454,Z7343,(R u1 Z8 1)⟩,⟨Z671,(R (R Z4298 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1496 93),Z5358,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),(R Z6354 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z159,Z3671,(R (R Z7477 u16 16) u80 80),Z159⟩,⟨Z986,Z4564,Z986,Z986⟩,⟨Z1737,(R (R Z5676 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6538,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z3878,Z7803,Z300⟩,⟨(R Z1145 u88 88),Z4829,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨(R u124 Z2669 124),(R (R Z6782 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z498,Z4120,Z498,Z498⟩,⟨Z1385,Z5116,Z1385,Z1385⟩,⟨(R u109 Z2121 109),(R Z6186 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7073 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R (R Z7398 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),Z4366,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6410,Z2329,Z2329⟩⟩,⟨⟨Z183,Z3719,(R Z7567 u88 88),Z183⟩,⟨Z1004,Z4618,Z1004,Z1004⟩,⟨(R Z1813 u103 103),(R (R Z5749 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2526 49),Z6582,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z357,Z4002,Z357,Z357⟩,⟨Z1215,(R (R Z4917 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1967,Z6062,Z1967,Z1967⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6823 u88 88),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z518,Z4164,Z518,Z518⟩,⟨Z1416,(R (R Z5161 u56 56) u120 120),Z1416,Z1416⟩,⟨(R u108 Z2176 108),(R (R Z6234 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3237 u61 61),Z7183,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R (R Z7421 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z905,Z4472,Z905,Z905⟩,⟨(R u93 Z1583 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2364 109),(R Z6450 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z244,Z3774,(R Z7652 u88 88),Z244⟩,⟨(R Z1036 u88 88),Z4692,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1842 u44 44),(R (R Z5865 u56 56) u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2574,Z6622,Z2574,Z2574⟩⟩,⟨⟨Z392,Z4050,Z392,Z392⟩,⟨Z1321,Z4981,Z1321,Z1321⟩,⟨(R u39 Z1996 39),Z6102,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2933 113),Z6857,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z560,Z4212,Z560,Z560⟩,⟨Z1445,Z5248,Z1445,Z1445⟩,⟨(R u108 Z2218 108),Z6278,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3325,(R Z7228 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R (R Z7447 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z933,Z4520,Z933,Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5621 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),Z6494,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z284,Z3843,Z7735,Z284⟩,⟨Z1099,Z4752,Z1099,Z1099⟩,⟨(R u108 Z1859 108),Z5986,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2613 113),Z6704,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,⟨Z1353,Z5042,Z1353,Z1353⟩,⟨Z2048,Z6140,Z2048,Z2048⟩,⟨Z3011,(R (R Z6941 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z594,Z4254,Z594,Z594⟩,⟨(R u29 Z1473 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2275 108),(R (R Z6314 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3382,Z7270,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z7350,(R u65 Z19 65)⟩,⟨Z714,Z4327,Z714,Z714⟩,⟨Z1500,Z5372,Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z6366,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z163,Z3679,(R (R Z7486 u16 16) u80 80),Z163⟩,⟨Z992,(R (R Z4575 u56 56) u120 120),Z992,Z992⟩,⟨Z1756,(R (R Z5698 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6550,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3888,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1187 87),(R (R Z4855 u56 56) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1946,Z6038,Z1946,Z1946⟩,⟨(R u49 Z2694 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z503,Z4128,Z503,Z503⟩,⟨Z1396,(R (R Z5123 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2144,Z6196,Z2144,Z2144⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7078 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R (R Z7402 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),Z4427,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1534 93),Z5434,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2333 45),Z6418,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z187,Z3735,Z7578,Z187⟩,⟨Z1008,Z4655,Z1008,Z1008⟩,⟨Z1818,(R (R Z5775 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2531 49),Z6590,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z365,Z4016,Z365,Z365⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z4933 u56 56) u120 120),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z1971,Z6070,Z1971,Z1971⟩,⟨(R (R Z2786 u120 120) u126 126),Z6833,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z525,(R (R Z4173 u56 56) u120 120),Z525,Z525⟩,⟨Z1424,(R (R Z5179 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2187,Z6244,Z2187,Z2187⟩,⟨(R Z3260 u128 128),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u65 Z68 65)⟩,⟨Z920,Z4488,Z920,Z920⟩,⟨(R u93 (R u87 Z1593 87) 93),Z5589,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u45 Z2385 45),(R Z6458 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z256,Z3797,(R Z7673 u88 88),Z256⟩,⟨(R Z1040 u88 88),(R (R Z4696 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1847,Z5954,Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z6658,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4056,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1328,Z4997,Z1328,Z1328⟩,⟨(R u39 Z2001 39),Z6114,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2946,Z6869,Z2946,Z2946⟩⟩,⟨⟨Z564,Z4219,Z564,Z564⟩,⟨Z1450,Z5259,Z1450,Z1450⟩,⟨(R u108 Z2224 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3335,Z7248,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R (R Z7453 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z957 u23 23),Z4530,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5639 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2466 108),Z6502,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z288,Z3850,Z7742,Z288⟩,⟨Z1114,(R (R Z4764 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1863,Z5994,Z1863,Z1863⟩,⟨(R u113 Z2617 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z475,Z4086,Z475,Z475⟩,⟨Z1357,Z5061,Z1357,Z1357⟩,⟨Z2074,Z6154,Z2074,Z2074⟩,⟨(R Z3023 u60 60),(R Z6971 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z605,Z4265,Z605,Z605⟩,⟨(R u93 Z1484 93),Z5318,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6326 u16 16) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3394,(R (R Z7293 u16 16) u80 80),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,Z7357,(R u65 Z23 65)⟩,⟨(R Z720 u80 80),Z4333,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5377,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2319 109),Z6384,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z167,Z3707,(R Z7501 u88 88),Z167⟩,⟨Z996,Z4594,Z996,Z996⟩,⟨Z1762,Z5719,Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z6558,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3982,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z4885 u56 56) u120 120),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1954,Z6046,Z1954,Z1954⟩,⟨Z2731,(R Z6794 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z507,Z4144,Z507,Z507⟩,⟨Z1408,(R (R Z5134 u56 56) u120 120),Z1408,Z1408⟩,⟨(R Z2157 u44 44),Z6204,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7137,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3534,(R (R Z7408 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4442,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),Z5454,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6430,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z191,Z3756,(R Z7633 u88 88),Z191⟩,⟨Z1019,Z4670,Z1019,Z1019⟩,⟨Z1824,(R (R Z5803 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2551 113),Z6606,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4027,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1281 93),Z4942,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1978 39),Z6082,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u87 Z2828 87),Z6843,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z541,Z4187,Z541,Z541⟩,⟨(R Z1437 u60 60),Z5198,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2207,Z6254,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7194 u16 16) u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R (R Z7434 u16 16) u80 80),Z88⟩,⟨Z924,Z4496,Z924,Z924⟩,⟨(R u64 Z1624 64),Z5597,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2395 45),(R Z6470 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z267,Z3811,Z7695,Z267⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z4719 u56 56) u120 120),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1851,Z5968,Z1851,Z1851⟩,⟨(R u49 Z2589 49),Z6668,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4070,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,(R (R Z5008 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u39 Z2031 39),(R Z6124 u88 88),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2970 u60 60),Z6909,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z573,Z4231,Z573,Z573⟩,⟨(R u124 Z1454 124),(R (R Z5273 u56 56) u120 120),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2235,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2235,Z2235⟩,⟨Z3352,Z7257,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R (R Z7458 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z962 u23 23),Z4535,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1712,Z5654,Z1712,Z1712⟩,⟨(R u49 Z2496 49),Z6516,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z292,Z3861,Z7754,Z292⟩,⟨Z1121,Z4784,Z1121,Z1121⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6006,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z6764 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z486,Z4096,Z486,Z486⟩,⟨Z1368,Z5075,Z1368,Z1368⟩,⟨(R (R Z2081 u103 103) u120 120),Z6164,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3031 124),Z7011,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4280,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),Z5341,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6334 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3417,(R (R Z7298 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,Z7372,(R u65 Z27 65)⟩,⟨Z741,Z4351,Z741,Z741⟩,⟨(R u29 Z1508 29),Z5385,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),(R Z6402 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z178,Z3713,Z7517,Z178⟩,⟨Z1000,Z4600,Z1000,Z1000⟩,⟨(R u39 Z1782 39),(R (R Z5734 u56 56) u120 120),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2522,Z6570,Z2522,Z2522⟩⟩,⟨⟨(R Z348 u103 103),Z3990,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4906,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1962,(R Z6054 u88 88),Z1962,Z1962⟩,⟨(R Z2757 u56 56),(R Z6818 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z511,Z4152,Z511,Z511⟩,⟨Z1412,(R (R Z5144 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u108 Z2165 108),Z6218,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z7176 u88 88),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R (R Z7413 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4451,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),Z5474,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2357 109),Z6438,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3763,(R Z7638 u88 88),(R u1 Z201 1)⟩,⟨Z1029,(R (R Z4679 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1831,(R (R Z5843 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2555 113),Z6614,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4035 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1293 93),Z4957,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1989 39),Z6090,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2895 49),Z6850,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z550,Z4206,Z550,Z550⟩,⟨Z1441,Z5236,Z1441,Z1441⟩,⟨(R Z2212 u44 44),Z6262,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,(R (R Z7200 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R (R Z7439 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z929,Z4510,Z929,Z929⟩,⟨(R (R Z1655 u80 80) u128 128),Z5608,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2409 109),(R Z6478 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z276,Z3818,Z7706,Z276⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4736,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u108 Z1855 108),Z5978,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2603 113),Z6690,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4075,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5017 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u39 Z2037 39),Z6132,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2987 124),(R (R Z6936 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4240 u56 56) u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u124 Z1458 124),(R (R Z5294 u56 56) u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z6309 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3359,Z7262,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3651,(R (R Z7464 u16 16) u80 80),Z139⟩,⟨Z970,(R (R Z4540 u56 56) u120 120),Z970,Z970⟩,⟨Z1730,Z5663,Z1730,Z1730⟩,⟨(R u113 Z2506 113),Z6524,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z296,Z3874,Z7773,Z296⟩,⟨Z1140,Z4800,Z1140,Z1140⟩,⟨(R Z1920 u103 103),Z6014,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6773,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z492,(R (R Z4107 u56 56) u120 120),Z492,Z492⟩,⟨Z1381,(R (R Z5084 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u45 Z2096 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3038,(R (R Z7038 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4292,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),Z5346,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z6341 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3434,(R (R Z7303 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3455,Z7344,(R u1 Z11 1)⟩,⟨(R Z694 u16 16),(R (R Z4300 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),Z5363,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),(R Z6356 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z160,Z3672,(R (R Z7480 u16 16) u80 80),Z160⟩,⟨Z989,Z4567,Z989,Z989⟩,⟨Z1749,Z5687,Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z6540,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 Z304 39),Z3879,Z7805,(R u39 Z304 39)⟩,⟨Z1146,(R (R Z4834 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1940,Z6032,Z1940,Z1940⟩,⟨(R u124 Z2674 124),(R (R Z6783 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z499,Z4123,Z499,Z499⟩,⟨Z1388,Z5117,Z1388,Z1388⟩,⟨(R u109 Z2128 109),(R Z6188 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3082 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z32 65)⟩,⟨Z750,Z4423,Z750,Z750⟩,⟨(R u93 Z1529 93),(R (R Z5408 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),Z6412,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z184,Z3721,(R Z7568 u88 88),Z184⟩,⟨Z1005,Z4619,Z1005,Z1005⟩,⟨(R Z1814 u103 103),Z5754,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2528 49),Z6584,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z359,Z4007,Z359,Z359⟩,⟨Z1218,Z4924,Z1218,Z1218⟩,⟨Z1968,Z6064,Z1968,Z1968⟩,⟨(R Z2783 u120 120),Z6829,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z519,Z4167,Z519,Z519⟩,⟨Z1418,Z5172,Z1418,Z1418⟩,⟨(R u108 Z2177 108),(R (R Z6236 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3254,Z7185,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3569,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z65 65)⟩,⟨Z906,Z4475,Z906,Z906⟩,⟨(R u93 (R u87 Z1590 87) 93),(R (R Z5499 u56 56) u120 120),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨Z2382,(R Z6452 u88 88),Z2382,Z2382⟩⟩,⟨⟨Z247,Z3793,(R Z7654 u88 88),Z247⟩,⟨(R Z1037 u88 88),(R (R Z4693 u56 56) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1844 u44 44),Z5886,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2575,Z6624,Z2575,Z2575⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4051,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1322,Z4985,Z1322,Z1322⟩,⟨(R u39 Z1998 39),Z6106,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2934 113),Z6858,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z561,Z4215,Z561,Z561⟩,⟨(R u124 Z1446 124),Z5249,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2219 108),Z6280,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3326,Z7238,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R (R Z7448 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z934,Z4526,Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5632,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2424 109),Z6496,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z285,Z3847,Z7736,Z285⟩,⟨Z1107,Z4753,Z1107,Z1107⟩,⟨Z1860,Z5988,Z1860,Z1860⟩,⟨(R u113 Z2614 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z465,Z4082,Z465,Z465⟩,⟨Z1354,(R (R Z5043 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2067,Z6146,Z2067,Z2067⟩,⟨Z3012,(R (R Z6944 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R u108 Z595 108),Z4256,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1474 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z6316 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3384,Z7278,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,Z7353,(R u65 Z20 65)⟩,⟨Z715,Z4328,Z715,Z715⟩,⟨(R u29 Z1501 29),Z5373,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2316 109),Z6368,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z164,Z3680,(R Z7489 u88 88),Z164⟩,⟨Z993,(R (R Z4576 u56 56) u120 120),Z993,Z993⟩,⟨Z1759,(R (R Z5704 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2515 113),Z6552,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,Z3974,Z328,Z328⟩,⟨(R u87 Z1190 87),Z4859,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1948,Z6040,Z1948,Z1948⟩,⟨(R u113 Z2708 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,⟨Z1402,Z5127,Z1402,Z1402⟩,⟨Z2145,Z6198,Z2145,Z2145⟩,⟨(R u124 Z3093 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R (R Z7403 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),Z4430,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1552 u126 126),Z5436,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2334 45),Z6420,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z188,Z3737,Z7582,Z188⟩,⟨Z1009,(R (R Z4657 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1819,(R (R Z5779 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2532 49),Z6592,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z366,Z4022,Z366,Z366⟩,⟨(R Z1227 u56 56),Z4939,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1972,Z6072,Z1972,Z1972⟩,⟨Z2787,Z6839,Z2787,Z2787⟩⟩,⟨⟨Z531,(R (R Z4174 u56 56) u120 120),Z531,Z531⟩,⟨Z1425,(R (R Z5183 u56 56) u120 120),Z1425,Z1425⟩,⟨Z2189,(R Z6246 u88 88),Z2189,Z2189⟩,⟨(R Z3261 u128 128),(R (R Z7191 u16 16) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z69 65)⟩,⟨Z921,Z4491,Z921,Z921⟩,⟨(R u93 (R u87 Z1594 87) 93),Z5592,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u45 Z2386 45),(R Z6460 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z261,Z3799,Z7688,Z261⟩,⟨(R Z1041 u88 88),Z4707,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1848,Z5956,Z1848,Z1848⟩,⟨(R u49 Z2579 49),Z6660,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4058,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1329,(R (R Z4998 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u39 Z2002 39),Z6118,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u62 Z2952 62),(R (R Z6886 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z565,Z4226,Z565,Z565⟩,⟨Z1451,Z5263,Z1451,Z1451⟩,⟨(R u108 Z2225 108),(R (R Z6298 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3337,Z7249,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R (R Z7455 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z958 u23 23),Z4531,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5643 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2472 108),Z6504,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z289,Z3854,Z7743,Z289⟩,⟨Z1116,Z4769,Z1116,Z1116⟩,⟨(R u108 Z1864 108),Z5996,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2628,Z6755,Z2628,Z2628⟩⟩,⟨⟨Z476,Z4087,Z476,Z476⟩,⟨Z1358,Z5067,Z1358,Z1358⟩,⟨(R (R Z2077 u103 103) u120 120),Z6156,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3026 124),(R Z6974 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4266,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1485 93),Z5320,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2281 108),(R (R Z6328 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3395,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,Z7362,(R u65 Z24 65)⟩,⟨(R Z721 u80 80),Z4334,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5378 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),Z6386,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z173,Z3708,(R Z7506 u88 88),Z173⟩,⟨Z997,Z4595,Z997,Z997⟩,⟨Z1763,(R (R Z5721 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3983,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z4890 u56 56) u120 120),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1957,Z6048,Z1957,Z1957⟩,⟨Z2734,Z6797,Z2734,Z2734⟩⟩,⟨⟨Z508,Z4146,Z508,Z508⟩,⟨Z1409,Z5137,Z1409,Z1409⟩,⟨(R Z2158 u44 44),Z6210,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7158,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R (R Z7409 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4447,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),Z6432,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z192,Z3758,(R Z7634 u88 88),Z192⟩,⟨Z1023,Z4671,Z1023,Z1023⟩,⟨Z1825,(R (R Z5807 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2552 113),Z6608,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4031,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1286 93),Z4943,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1983 39),Z6084,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u87 Z2831 87),Z6845,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z543,Z4192,Z543,Z543⟩,⟨(R Z1438 u60 60),Z5211,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2209,Z6256,Z2209,Z2209⟩,⟨(R u64 Z3274 64),(R (R Z7196 u16 16) u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R (R Z7435 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z925,(R (R Z4498 u56 56) u120 120),Z925,Z925⟩,⟨(R Z1627 u16 16),Z5601,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6472 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z268,Z3813,Z7697,Z268⟩,⟨(R u93 Z1076 93),(R (R Z4720 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1852 108),(R (R Z5970 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2590 49),Z6674,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4071,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z5014,Z1336,Z1336⟩,⟨(R u39 Z2032 39),Z6126,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2975 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z579,Z4232,Z579,Z579⟩,⟨(R u124 Z1455 124),Z5279,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2241,(R (R Z6305 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3353,Z7259,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R (R Z7459 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u87 Z967 87),Z4536,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1723,Z5656,Z1723,Z1723⟩,⟨(R u49 Z2497 49),Z6518,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z293,Z3866,Z7756,Z293⟩,⟨Z1128,Z4789,Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z6008,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2651 u56 56),Z6769,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z488,Z4099,Z488,Z488⟩,⟨Z1369,Z5078,Z1369,Z1369⟩,⟨Z2083,Z6170,Z2083,Z2083⟩,⟨(R u124 Z3032 124),Z7022,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z618,Z4286,Z618,Z618⟩,⟨(R u93 Z1489 93),Z5342,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6336 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3427,(R (R Z7299 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,Z7374,(R u65 Z28 65)⟩,⟨(R Z745 u16 16),(R (R Z4354 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5386 u56 56) u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2325 109),(R Z6404 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z179,Z3715,Z7520,Z179⟩,⟨Z1001,Z4603,Z1001,Z1001⟩,⟨(R u39 Z1783 39),Z5738,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2523 49),Z6572,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z353,Z3991,Z353,Z353⟩,⟨(R u87 Z1200 87),Z4910,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1963,(R Z6056 u88 88),Z1963,Z1963⟩,⟨Z2770,(R Z6819 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,⟨Z1413,Z5148,Z1413,Z1413⟩,⟨(R u108 Z2166 108),Z6222,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7178,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3551,(R (R Z7415 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z883,(R (R Z4454 u56 56) u120 120),Z883,Z883⟩,⟨(R u93 Z1580 93),Z5475,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),Z6440,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R Z7640 u88 88),(R u65 Z221 65)⟩,⟨Z1030,(R (R Z4680 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1834,(R (R Z5849 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6616,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z380,(R (R Z4036 u56 56) u120 120),Z380,Z380⟩,⟨(R u93 Z1299 93),(R (R Z4962 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1990 39),Z6092,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2921 113),Z6851,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4207,Z555,Z555⟩,⟨Z1442,(R (R Z5243 u56 56) u120 120),Z1442,Z1442⟩,⟨(R Z2214 u44 44),Z6270,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3318,Z7204,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R (R Z7442 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z930,Z4511,Z930,Z930⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5610,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2411 109),(R Z6480 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z277,Z3823,Z7709,Z277⟩,⟨Z1095,Z4738,Z1095,Z1095⟩,⟨Z1856,Z5980,Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z6692,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4076,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5020,Z1347,Z1347⟩,⟨(R u39 Z2039 39),Z6134,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2988 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4250,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u124 Z1459 124),Z5298,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u108 Z2272 108),(R (R Z6310 u16 16) u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3373,Z7266,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3652,(R (R Z7466 u16 16) u80 80),Z141⟩,⟨(R u87 Z979 87),Z4551,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1733,Z5666,Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z6528,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z297,Z3875,Z7774,Z297⟩,⟨(R Z1142 u88 88),Z4803,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨(R u124 Z2662 124),(R (R Z6779 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z495,(R (R Z4108 u56 56) u120 120),Z495,Z495⟩,⟨Z1382,Z5089,Z1382,Z1382⟩,⟨(R u109 Z2110 109),Z6178,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3044,(R (R Z7068 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4294,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),Z5352,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2290 108),(R (R Z6342 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3437,(R (R Z7304 u16 16) u80 80),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35410 ok35410)
