import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s22093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362894422) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 9371810766343270563868) (lf 1433647) (lf 1433647)) (node (lf 16174915729) (lf 8560181053094384680996) (lf 16174915729) (lf 16174915729)) (lf 140204310421719)) (node (node (lf 9731907719) (lf 878307492667850806) (lf 9731907719) (lf 9731907719)) (node (lf 65424633258023) (lf 1130512367248523272) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728715) (lf 1153049061109858372) (lf 1728715) (lf 1728715)) (lf 1157564759124345024)) (node (node (lf 3288473609) (lf 95667175669776) (lf 3288473609) (lf 3288473609)) (node (lf 16980091037) (lf 1130537658029604902) (lf 16980091037) (lf 16980091037)) (lf 15906676933) (lf 3350935)) (node (node (lf 10773348923200854310916) (lf 138550143057966) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 7969633025762309292040) (lf 48933166948361) (lf 48933166948361)) (lf 62129856929839) (lf 3539321))) (node (node (node (lf 1597587) (lf 783715955829489692) (lf 1597587) (lf 1597587)) (node (lf 1071952929991475342) (lf 1135001672419541036) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400518164) (lf 8560181054193896308774) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986683961)) (node (node (lf 81000833945388945089052676) (lf 1080969474624847936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737953558581) (lf 1130533258238197772) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 1153051261475323992) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 46732801187861) (lf 7379472327789397770256) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325167) (lf 1130531062167699512) (lf 17114325167) (lf 17114325167)) (lf 16577798375) (lf 3457353)) (node (node (lf 15503581351) (lf 123157516910646) (lf 15503581351) (lf 15503581351)) (node (lf 119310502109321) (lf 8707502790911056789516) (lf 119310502109321) (lf 119310502109321)) (lf 62129856946281) (lf 3539327))) (node (node (node (lf 10000375941) (lf 1144000075715338268) (lf 10000375941) (lf 10000375941)) (node (lf 11216124835161333678096) (lf 9371954891426951331886) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804116164759) (lf 140750776483888) (lf 135804116164759) (lf 135804116164759)) (lf 14020088513050675347548)) (node (node (lf 7526974222789667537028) (lf 1144024267454660680) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 417835) (lf 1130512368053829652) (lf 417835) (lf 417835)) (lf 106994141370981130044981282) (lf 3277089)) (node (node (lf 237595) (lf 98966515908636) (lf 237595) (lf 237595)) (node (lf 614467) (lf 140754334285892) (lf 614467) (lf 614467)) (lf 15638257865) (lf 3359067)) (node (node (lf 101166211170440) (lf 131954818023496) (lf 101166211170440) (lf 101166211170440)) (node (lf 112713566560397) (lf 9076861010750892507148) (lf 112713566560397) (lf 112713566560397)) (lf 17248952553) (lf 1134996725959720976))) (node (node (node (lf 9597689991) (lf 864786796906020910) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337364) (lf 9371909865326282195008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385289) (lf 8560181064089500958776) (lf 5973385289) (lf 5973385289)) (lf 141304358953199)) (node (node (lf 11745222795) (lf 1008923970718318659) (lf 11745222795) (lf 11745222795)) (node (lf 4362575901) (lf 1130512369127571492) (lf 4362575901) (lf 4362575901)) (lf 8929278100447367282850) (lf 3522861)) (node (node (lf 12751913102) (lf 112161729380396) (lf 12751913102) (lf 12751913102)) (node (lf 1630279) (lf 1130537662458789992) (lf 1630279) (lf 1630279)) (lf 132507057873069) (lf 3391851)) (node (node (lf 24741897609229) (lf 138552827412566) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624729743) (lf 9002749779680795328532) (lf 13624729743) (lf 13624729743)) (lf 139104664576181) (lf 12080144436)))) (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (node (lf 61026184060967) (lf 8855220876281263800364) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 9076861023945032040484) (lf 1728595) (lf 1728595)) (lf 140204310192311)) (node (node (lf 1006739467) (lf 1135007169977540662) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 1130534357481406472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 8707836089169320017990) (lf 1810525) (lf 1810525)) (lf 1157563658807279808)) (node (node (lf 9731956873) (lf 109960827043856) (lf 9731956873) (lf 9731956873)) (node (lf 4362592303) (lf 138001863180336) (lf 4362592303) (lf 4362592303)) (lf 15369543845) (lf 3522881)) (node (node (lf 15369347237) (lf 112162266251316) (lf 15369347237) (lf 15369347237)) (node (lf 12101532526851584983048) (lf 972852292208689160) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 140203907735787) (lf 3391869))) (node (node (node (lf 1409359877) (lf 864780749122306076) (lf 1409359877) (lf 1409359877)) (node (lf 26941189365777) (lf 7896026214343152943150) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426780905495) (lf 9076770953051996094502) (lf 65426780905495) (lf 65426780905495)) (lf 1693418338862825560)) (node (node (lf 95118293049483) (lf 1135012667535679552) (lf 95118293049483) (lf 95118293049483)) (node (lf 106115288719541) (lf 1130494775464869902) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 9076870070726705397868) (lf 6510338135) (lf 6510338135)) (lf 3178765)) (node (node (lf 85771907383428) (lf 7084333429808762830864) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543153) (lf 1130538758749208632) (lf 4362543153) (lf 4362543153)) (lf 16040911047) (lf 3457357)) (node (node (lf 127005875364007) (lf 109964048269376) (lf 127005875364007) (lf 127005875364007)) (node (lf 7181279307) (lf 972854491231944716) (lf 7181279307) (lf 7181279307)) (lf 13577312605488510992432) (lf 734172510832263184))) (node (node (node (lf 13221666949) (lf 819749701120606252) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 9298077846437966217268) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 1098997064119550000) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 114852565098911132447113276)) (node (node (lf 7527046286980976582788) (lf 1008918473160097859) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1548459) (lf 140754333892628) (lf 1548459) (lf 1548459)) (lf 1876163) (lf 3309861)) (node (node (lf 1946329101) (lf 112160655638556) (lf 1946329101) (lf 1946329101)) (node (lf 1663171) (lf 1130534361642156102) (lf 1663171) (lf 1663171)) (lf 109412288176133265261412394) (lf 3375457)) (node (node (lf 127555698213000) (lf 117661435084876) (lf 127555698213000) (lf 127555698213000)) (node (lf 15906611405) (lf 972855590743572494) (lf 15906611405) (lf 15906611405)) (lf 16443662515) (lf 1144021517400522768))) (node (node (node (lf 10134610055) (lf 1008901984982138926) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025301) (lf 9298122893429356281928) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159866687688) (lf 9076861034940148318264) (lf 123159866687688) (lf 123159866687688)) (lf 1153061709118554302)) (node (node (lf 1171591) (lf 1144031961552699459) (lf 1171591) (lf 1171591)) (node (lf 8389107765) (lf 1130534359360454692) (lf 8389107765) (lf 8389107765)) (lf 7047258181) (lf 3211569)) (node (node (lf 6510092305) (lf 131952938975276) (lf 6510092305) (lf 6510092305)) (node (lf 12027736550504384708614) (lf 1130537662727225452) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104396091597) (lf 3244399)) (node (node (lf 59926403915789) (lf 139653010145376) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843405) (lf 7969885233938512265236) (lf 1843405) (lf 1843405)) (lf 138554908754100) (lf 12885450816)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (node (lf 34637770711055) (lf 8855247897879028072492) (lf 34637770711055) (lf 34637770711055)) (node (lf 1089988771729391762) (lf 972868784883105830) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1112522164304265398)) (node (node (lf 11476787339) (lf 918839888039215168) (lf 11476787339) (lf 11476787339)) (node (lf 135801968320663) (lf 1130493675819008012) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 9076861042636729712710) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 12013707411) (lf 123154966773776) (lf 12013707411) (lf 12013707411)) (node (lf 8523341871) (lf 129749620228123) (lf 8523341871) (lf 8523341871)) (lf 7047274567) (lf 3293509)) (node (node (lf 8412526040113556504708) (lf 131953475846196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270279) (lf 1153029265873731592) (lf 14564270279) (lf 14564270279)) (lf 17114734831) (lf 3506557))) (node (node (node (lf 4630618117) (lf 918820090991370268) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688721) (lf 7379562416274619760686) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038389123694614) (lf 891813885987192880) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1024123)) (node (node (lf 95118293082253) (lf 109962102210632) (lf 95118293082253) (lf 95118293082253)) (node (lf 105565532897460) (lf 1130522263255973902) (lf 105565532897460) (lf 105565532897460)) (node (lf 1585320401457348696) (lf 1153056760375722092) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162383)) (node (node (lf 1237015) (lf 7379562399781945344016) (lf 1237015) (lf 1237015)) (node (lf 106115624304824) (lf 972885277557686299) (lf 106115624304824) (lf 106115624304824)) (lf 15503777959) (lf 3391829)) (node (node (lf 15637733541) (lf 123158187999296) (lf 15637733541) (lf 15637733541)) (node (lf 59928551710789) (lf 140746883989516) (lf 59928551710789) (lf 59928551710789)) (lf 141303419363565) (lf 864770297789153296))) (node (node (node (lf 1543577607) (lf 963864884029186092) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 9298059833138968330294) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287348821) (lf 1108015258624950320) (lf 53332287348821) (lf 53332287348821)) (lf 9445872513900345000124)) (node (node (lf 9961448974183116652550) (lf 1135019269370642508) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 2056383) (lf 1130531059885998102) (lf 2056383) (lf 2056383)) (lf 1892547) (lf 3227943)) (node (node (lf 120956816359564) (lf 131951865233436) (lf 120956816359564) (lf 120956816359564)) (node (lf 97926681115943860034904130) (lf 1130531064315183192) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1941613) (lf 3514795)) (node (node (lf 3154468875) (lf 139651667968076) (lf 3154468875) (lf 3154468875)) (node (lf 130305886822541) (lf 7969885230639977381902) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056519836713138) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 1135002771931029550) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 9372026971011221946454) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 9076689904751377694788) (lf 761931) (lf 761931)) (lf 141304359002305)) (node (node (lf 1140973581) (lf 1144037461594194016) (lf 1140973581) (lf 1140973581)) (node (lf 12953559213) (lf 137999849750566) (lf 12953559213) (lf 12953559213)) (lf 7852564549) (lf 3424565)) (node (node (lf 319523) (lf 100067235512366) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 140754334613612) (lf 1646665) (lf 1646665)) (lf 139104127393965) (lf 3408241)) (node (node (lf 90673421238059478307602444) (lf 8264916049926136627228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1974473) (lf 9076861016248450646038) (lf 1974473) (lf 1974473)) (lf 2023543) (lf 13691543628)))) (node (node (node (node (lf 1204363) (lf 17046683715) (lf 1204363) (lf 1204363)) (node (lf 131403384971407) (lf 8265006130714777223212) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632900) (lf 7305793449980110340134) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986913369)) (node (node (lf 42333143965709) (lf 963875879145463872) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076626847213796245654) (lf 1130511268005314572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 8781695132953935151192) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 945853788350218387) (lf 6346382602065745772560) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 17114341567) (lf 17181925424) (lf 17114341567) (lf 17114341567)) (lf 7986798663) (lf 3293511)) (node (node (lf 10846928735012479320070) (lf 109963377180726) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564270277) (lf 8560262102494514708488) (lf 14564270277) (lf 14564270277)) (lf 17114718439) (lf 3408255))) (node (node (node (lf 9463472261) (lf 1080949679992627228) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446929) (lf 900815588623450158) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804250415303) (lf 972885277557686320) (lf 135804250415303) (lf 135804250415303)) (lf 2089211)) (node (node (lf 112710479093893) (lf 1008916278633300040) (lf 112710479093893) (lf 112710479093893)) (node (lf 499739) (lf 140754333843470) (lf 499739) (lf 499739)) (lf 17248821465) (lf 3375389)) (node (node (lf 14429642887) (lf 8855337954478412857360) (lf 14429642887) (lf 14429642887)) (node (lf 140750441922744) (lf 1130534361507938372) (lf 140750441922744) (lf 140750441922744)) (lf 7584161893) (lf 3359063)) (node (node (lf 12416491657) (lf 112163608428616) (lf 12416491657) (lf 12416491657)) (node (lf 12249124496039062568972) (lf 8560181039900245147660) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17248952559) (lf 963877532305375248))) (node (node (node (lf 4764852231) (lf 1080971124496269356) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 9371954895824997842998) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288983) (lf 140753863868464) (lf 6510288983) (lf 6510288983)) (lf 14093884496544902529118)) (node (node (lf 9731956871) (lf 123158389325908) (lf 9731956871) (lf 9731956871)) (node (lf 1126004373065187498) (lf 1130494776941264932) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1925283) (lf 3391789)) (node (node (lf 12751913102) (lf 98967589650476) (lf 12751913102) (lf 12751913102)) (node (lf 918844288368394372) (lf 1130538760896692312) (lf 918844288368394372) (lf 918844288368394372)) (lf 62129722466349) (lf 3178857)) (node (node (lf 15772016811) (lf 16912449620) (lf 15772016811) (lf 15772016811)) (node (lf 1663119) (lf 9002983963562884136974) (lf 1663119) (lf 1663119)) (lf 8389566549) (lf 11678277678))) (node (node (node (lf 9740205138888510980100) (lf 107214463991860) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 1130494775062216712) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 8781623064364780814404) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304224686273)) (node (node (lf 3288473615) (lf 1144052854756982908) (lf 3288473615) (lf 3288473615)) (node (lf 12685058205) (lf 1130522264866586662) (lf 12685058205) (lf 12685058205)) (lf 16443580645) (lf 3522871)) (node (node (lf 1466531) (lf 11677630510) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 1130538762775740532) (lf 57730333745223) (lf 57730333745223)) (lf 9298240007368015970476) (lf 3506545)) (node (node (lf 1062952877763674276) (lf 7084360458003596869660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1974417) (lf 7305793448880598712356) (lf 1974417) (lf 1974417)) (lf 8523800663) (lf 688195))))) (node (node (node (node (node (lf 90117) (lf 15033172003) (lf 90117) (lf 90117)) (node (lf 26941189349415) (lf 918820091528314908) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174882961) (lf 1153030367264423972) (lf 16174882961) (lf 16174882961)) (lf 140204310421687)) (node (node (lf 13490004101) (lf 900827140072210486) (lf 13490004101) (lf 13490004101)) (node (lf 65424633159703) (lf 1130522262853320712) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 9076861041537218084932) (lf 2056403) (lf 2056403)) (lf 1157564759124213952)) (node (node (lf 10035244958226898321416) (lf 98965710602256) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9298023808193998979228) (lf 1130538757541249062) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15906676901) (lf 3375425)) (node (node (lf 10773348927598900822020) (lf 139649654702126) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 6124994647185017716744) (lf 57729259970569) (lf 57729259970569)) (lf 62129856897071) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 783712101566103580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 8855446056262632734764) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1153030367398641702) (lf 1761367) (lf 1761367)) (lf 7852597337)) (node (node (lf 81000834017446539126980612) (lf 1080969471201927232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825655861) (lf 1130534357749841932) (lf 3825655861) (lf 3825655861)) (node (lf 16980353229) (lf 1153052360986968152) (lf 16980353229) (lf 16980353229)) (lf 3227913)) (node (node (lf 99516339626131) (lf 774698306382430224) (lf 99516339626131) (lf 99516339626131)) (node (lf 2089151) (lf 1130533261190987832) (lf 2089151) (lf 2089151)) (lf 15638257863) (lf 3375437)) (node (node (lf 12282290311) (lf 131953610063926) (lf 12282290311) (lf 12282290311)) (node (lf 128106595131529) (lf 1153002877862707212) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946225) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 783720904101576748) (lf 11074117765) (lf 11074117765)) (node (lf 11216124835161333661712) (lf 9298239972726016966702) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 135804116066455) (lf 1044953867785797680) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675347516)) (node (node (lf 7527046280383705464964) (lf 1144024264971190339) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 94905178124558540946620442) (lf 1130522263658627092) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1892581) (lf 3178789)) (node (node (lf 221203) (lf 100066027552796) (lf 221203) (lf 221203)) (node (lf 680003) (lf 1130522267014070342) (lf 680003) (lf 680003)) (lf 16175145161) (lf 3391835)) (node (node (lf 127555698213028) (lf 138551887888456) (lf 127555698213028) (lf 127555698213028)) (node (lf 14832738501) (lf 1153051256375050252) (lf 14832738501) (lf 14832738501)) (lf 1153054011731837160) (lf 1134986279256612880))) (node (node (node (lf 10134560903) (lf 864786790463569966) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573461) (lf 8855446067257749012544) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288969) (lf 1153030368606601272) (lf 6510288969) (lf 6510288969)) (lf 1153061709118619886)) (node (node (lf 1171595) (lf 1080981565829988419) (lf 1171595) (lf 1171595)) (node (lf 8389140541) (lf 1130522264732368932) (lf 8389140541) (lf 8389140541)) (lf 1876069) (lf 3359023)) (node (node (lf 4362313745) (lf 11543412780) (lf 4362313745) (lf 4362313745)) (node (lf 12027664485213765386246) (lf 1130538761970434152) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 139104127639757) (lf 3195245)) (node (node (lf 26941055082509) (lf 139652339056726) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040648847) (lf 1062930883168043028) (lf 16040648847) (lf 16040648847)) (lf 139104664461493) (lf 12215148598)))) (node (node (node (node (lf 1138821) (lf 16107462768) (lf 1138821) (lf 1138821)) (node (lf 61026184060943) (lf 9371729710346070769708) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 1153051257985663012) (lf 5839167571) (lf 5839167571)) (lf 1144050111280365782)) (node (node (lf 9597722763) (lf 1144014371850010678) (lf 9597722763) (lf 9597722763)) (node (lf 101717107859607) (lf 1130537656016338952) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 8781623065464292442182) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 9731940489) (lf 112159850332176) (lf 9731940489) (lf 9731940489)) (node (lf 8523358271) (lf 138001997414448) (lf 8523358271) (lf 8523358271)) (lf 1892455) (lf 3547567)) (node (node (lf 12148056197) (lf 12080283700) (lf 12148056197) (lf 12148056197)) (node (lf 13490512069) (lf 7305793433487435923464) (lf 13490512069) (lf 13490512069)) (lf 132507192090799) (lf 3416479))) (node (node (node (lf 2483101701) (lf 864776894858919964) (lf 2483101701) (lf 2483101701)) (node (lf 62125695688749) (lf 8264961095818015064110) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 1153040263003439142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1693418338862694456)) (node (node (lf 112710479093899) (lf 1144019869408149568) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639157) (lf 1130504671069667342) (lf 12416639157) (lf 12416639157)) (node (lf 8523620447) (lf 1153052362329145452) (lf 8523620447) (lf 8523620447)) (lf 3195149)) (node (node (lf 98966516703378) (lf 8264925050528321617936) (lf 98966516703378) (lf 98966516703378)) (node (lf 11806208975238779568176) (lf 140754334187576) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040911015) (lf 3490125)) (node (node (lf 8486322024707295297670) (lf 112163071557696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679563) (lf 1062926485121531916) (lf 1679563) (lf 1679563)) (lf 1657386792662171696) (lf 774708755769425936))) (node (node (node (lf 13221798021) (lf 864785697394393132) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 9298239976024551850036) (lf 16308936883) (lf 16308936883)) (node (lf 1108004270018969750) (lf 1108004263508508720) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304224719085)) (node (node (lf 1171471) (lf 1080976071694614604) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 1130494776001740822) (lf 2056381) (lf 2056381)) (lf 1876131) (lf 3326245)) (node (node (lf 85837127663780156267462668) (lf 10469670940) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 1130537660177088582) (lf 1728707) (lf 1728707)) (lf 16040960235) (lf 3408225)) (node (node (lf 127555698196616) (lf 123158993305676) (lf 127555698196616) (lf 127555698196616)) (node (lf 14832738445) (lf 1107963581577953294) (lf 14832738445) (lf 14832738445)) (lf 16577880275) (lf 10469269532))) (node (node (node (lf 11208351879) (lf 1080959579020197934) (lf 11208351879) (lf 11208351879)) (node (lf 134702322458773) (lf 9371909869724328706120) (lf 134702322458773) (lf 134702322458773)) (node (lf 15034163400) (lf 1153056756886061112) (lf 15034163400) (lf 15034163400)) (lf 1148555360443678910)) (node (node (lf 1433743) (lf 1080987066810892384) (lf 1433743) (lf 1433743)) (node (lf 8389107757) (lf 1130537657895387172) (lf 8389107757) (lf 8389107757)) (lf 7047258149) (lf 3244337)) (node (node (lf 158333969596432) (lf 138550008840236) (lf 158333969596432) (lf 158333969596432)) (node (lf 14430052551) (lf 1108015258624950299) (lf 14430052551) (lf 14430052551)) (lf 139104396091565) (lf 3285391)) (node (node (lf 90673421238059478307651620) (lf 138554572243056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1974477) (lf 8560262109091584475156) (lf 1974477) (lf 1974477)) (lf 134706416615604) (lf 13087801408)))) (node (node (node (node (lf 1138823) (lf 16912449603) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 9297969755648862617644) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 1107976775717486630) (lf 64327403610181) (lf 64327403610181)) (lf 1144050110474928310)) (node (node (lf 909820592747806859) (lf 918839882200670272) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7010591510958326464662) (lf 1130494775330652172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 1153051260267364422) (lf 6241820749) (lf 6241820749)) (lf 3416479)) (node (node (lf 14161191059) (lf 131951059927056) (lf 14161191059) (lf 14161191059)) (node (lf 12953575607) (lf 129750627352624) (lf 12953575607) (lf 12953575607)) (lf 7047274535) (lf 3342661)) (node (node (lf 1368103) (lf 138550545711156) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 7969885227341442498568) (lf 13490512009) (lf 13490512009)) (lf 140203907735727) (lf 3539325))) (node (node (node (lf 2483200005) (lf 918841536836894748) (lf 2483200005) (lf 2483200005)) (node (lf 35737416605713) (lf 7896071250339426730030) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311441748167) (lf 972878680487821360) (lf 119311441748167) (lf 119311441748167)) (lf 1040507)) (node (node (lf 112710479126669) (lf 109964249694280) (lf 112710479126669) (lf 112710479126669)) (node (lf 516157) (lf 1130531059349127182) (lf 516157) (lf 516157)) (lf 15101305049) (lf 3211535)) (node (node (lf 12282159251) (lf 8265006115321614434320) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231151800) (lf 1130522266879852612) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9076870068535266164902) (lf 3424597)) (node (node (lf 12416508041) (lf 131954281152576) (lf 12416508041) (lf 12416508041)) (node (lf 59928551661581) (lf 7305793435686459179020) (lf 59928551661581) (lf 59928551661581)) (lf 16175194349) (lf 900827137522073616))) (node (node (node (lf 2617319431) (lf 1008900885470511148) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 9371846809433940754486) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 140753326932016) (lf 48934106603593) (lf 48934106603593)) (lf 9445872513899808129212)) (node (node (lf 1215997189231337482) (lf 117653516222531) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 1466539) (lf 1130534358420930582) (lf 1466539) (lf 1466539)) (lf 1892515) (lf 3309863)) (node (node (lf 120958896808084) (lf 138548935098396) (lf 120958896808084) (lf 120958896808084)) (node (lf 97926681079912863791333380) (lf 1130533263338471512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68726792478765) (lf 3195235)) (node (node (lf 7181033515) (lf 14362001492) (lf 7181033515) (lf 7181033515)) (node (lf 8707854107422429315212) (lf 8560181040999756775438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007157) (lf 11544059948))) (node (node (node (lf 13356032135) (lf 864790095440904244) (lf 13356032135) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 1130480481410842632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778323) (lf 1153030369411907652) (lf 778323) (lf 778323)) (lf 141304358904001)) (node (node (lf 26939175854093) (lf 1144037459110920259) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953559197) (lf 1130504672680280102) (lf 12953559197) (lf 12953559197)) (lf 7852564517) (lf 3359031)) (node (node (lf 1351843) (lf 105564793733166) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 1130537662861443182) (lf 48933166964805) (lf 48933166964805)) (lf 9298240007368016167116) (lf 3441009)) (node (node (lf 95119232770189) (lf 7084333436405832597532) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646737) (lf 972867685371478052) (lf 1646737) (lf 1646737)) (lf 8523800691) (lf 13690830915)))) (node (node (node (node (lf 1335435) (lf 17047249022) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 8855301941074556616748) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 7969876236634862157862) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986913337)) (node (node (lf 42334217707533) (lf 963877535526600768) (lf 42334217707533) (lf 42334217707533)) (node (lf 9076653869361651826838) (lf 1130512367516958732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 1153049062452035672) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 1220629) (lf 6420241635954756255760) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 1130511270958104632) (lf 1564855) (lf 1564855)) (lf 7986798631) (lf 3342663)) (node (node (lf 10847144912193109418018) (lf 112162400469046) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15638012101) (lf 1153040260990173192) (lf 15638012101) (lf 15638012101)) (lf 17114718383) (lf 3441023))) (node (node (node (lf 10000343173) (lf 1080971123422527516) (lf 10000343173) (lf 10000343173)) (node (lf 11215908654132681342992) (lf 8855337970971087274030) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311441649815) (lf 140750642249776) (lf 119311441649815) (lf 119311441649815)) (lf 2056435)) (node (node (lf 112711552835717) (lf 1080973872671359048) (lf 112711552835717) (lf 112711552835717)) (node (lf 516147) (lf 1130494775867523092) (lf 516147) (lf 516147)) (lf 140752589652184) (lf 3490077)) (node (node (lf 14429905047) (lf 9371954874934276915216) (lf 14429905047) (lf 14429905047)) (node (lf 140750441906360) (lf 1130537660042870852) (lf 140750441906360) (lf 140750441906360)) (lf 7584161865) (lf 3408215)) (node (node (lf 15637880997) (lf 13422461000) (lf 15637880997) (lf 15637880997)) (node (lf 12249124504285601153036) (lf 8560262104693537964044) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 141303419347177) (lf 1008895936393117712))) (node (node (node (lf 2617434119) (lf 1135001675037114412) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 9371846814931498893376) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401673) (lf 7969876246530466807864) (lf 5973401673) (lf 5973401673)) (lf 14093884496544902529086)) (node (node (lf 11745239183) (lf 138546787287107) (lf 11745239183) (lf 11745239183)) (node (lf 1548349) (lf 137999715532836) (lf 1548349) (lf 1548349)) (lf 1990851) (lf 3440941)) (node (node (lf 1228942) (lf 100067101294636) (lf 1228942) (lf 1228942)) (node (lf 8412634141899923931268) (lf 140754334449752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792233005) (lf 3211625)) (node (node (lf 8633859947400709554314) (lf 17046683732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1958087) (lf 9076770939857856561166) (lf 1958087) (lf 1958087)) (lf 8389566517) (lf 11677491246))) (node (node (node (lf 1188989884648439812) (lf 963869282075697204) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 31339772698647) (lf 137997836484616) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 9002983993249698086980) (lf 1810643) (lf 1810643)) (lf 141304224555201)) (node (node (lf 1140957193) (lf 1144052852273938499) (lf 1140957193) (lf 1140957193)) (node (lf 16980091061) (lf 1130531060959739942) (lf 16980091061) (lf 16980091061)) (lf 15638241477) (lf 3359035)) (node (node (lf 1351717) (lf 117659421818926) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 140754334679156) (lf 48933166964745) (lf 48933166964745)) (lf 9298226494919463764140) (lf 3252619)) (node (node (lf 1062944631225090188) (lf 7379562406379015110684) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101173961) (lf 7969876235535350530084) (lf 15101173961) (lf 15101173961)) (lf 8523800631) (lf 1597524))))) (node (node (node (node (node (lf 90119) (lf 15033720928) (lf 90119) (lf 90119)) (node (lf 34637904994343) (lf 7084333445201925619756) (lf 34637904994343) (lf 34637904994343)) (node (lf 16175079569) (lf 8560262117887677497380) (lf 16175079569) (lf 16175079569)) (lf 140204310323415)) (node (node (lf 13490069641) (lf 963877534855512118) (lf 13490069641) (lf 13490069641)) (node (lf 93694038668630720082395158) (lf 1130531058946473992) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 1153051260133146692) (lf 2056395) (lf 2056395)) (lf 9482770506746634698944)) (node (node (lf 79724190736521) (lf 100065222246416) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564735) (lf 140754334040102) (lf 1564735) (lf 1564735)) (lf 16443547845) (lf 3408193)) (node (node (lf 12148121765) (lf 100067638165556) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745161) (lf 7305586267904576503816) (lf 57730333745161) (lf 57730333745161)) (lf 69826572574767) (lf 3219847))) (node (node (node (lf 1089541) (lf 810737553593761820) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 7379517380278345973806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 8560262118987189125158) (lf 65426915254343) (lf 65426915254343)) (lf 7852597305)) (node (node (lf 86321394720907) (lf 1080971125838446656) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362543159) (lf 1130537656284774412) (lf 4362543159) (lf 4362543159)) (node (lf 14832738461) (lf 1153056759033544792) (lf 14832738461) (lf 14832738461)) (lf 3293449)) (node (node (lf 99516339626117) (lf 8264916043329066860560) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581121) (lf 1130534360702631992) (lf 1581121) (lf 1581121)) (lf 15638257831) (lf 3391821)) (node (node (lf 15503515783) (lf 138550679928886) (lf 15503515783) (lf 15503515783)) (node (lf 14564270217) (lf 9002749775282748817420) (lf 14564270217) (lf 14564270217)) (lf 62129856913457) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 783720897659125804) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 9372026949020989390894) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068102) (lf 1062968266563715120) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 14020088513050675216444)) (node (node (lf 7527046286980976582794) (lf 1144024269602144328) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1564861) (lf 1130531059751780372) (lf 1564861) (lf 1564861)) (lf 1925349) (lf 3195173)) (node (node (lf 221195) (lf 105563585773596) (lf 221195) (lf 221195)) (node (lf 1614019) (lf 1130531063107223622) (lf 1614019) (lf 1614019)) (lf 1080992019110461640) (lf 3440987)) (node (node (lf 127554490237064) (lf 139651399532616) (lf 127554490237064) (lf 127554490237064)) (node (lf 15906480325) (lf 7969741115451901263886) (lf 15906480325) (lf 15906480325)) (lf 16577896691) (lf 1144003925214478352))) (node (node (node (lf 11208302727) (lf 878307492130979886) (lf 11208302727) (lf 11208302727)) (node (lf 101716973625493) (lf 9371954901322555981888) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034163414) (lf 9002983986652628320312) (lf 15034163414) (lf 15034163414)) (lf 9445881521099734106302)) (node (node (lf 11745222795) (lf 1135024762163740739) (lf 11745222795) (lf 11745222795)) (node (lf 4094074925) (lf 1130531060825522212) (lf 4094074925) (lf 4094074925)) (lf 7315726437) (lf 3457327)) (node (node (lf 6509797393) (lf 117659287601196) (lf 6509797393) (lf 6509797393)) (node (lf 12027736542807803314182) (lf 140754334580840) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 139104396091621) (lf 3162479)) (node (node (lf 59926672416805) (lf 131956428636256) (lf 59926672416805) (lf 59926672416805)) (node (lf 130855441318030) (lf 9002839851673342902292) (lf 130855441318030) (lf 130855441318030)) (lf 138554908754148) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 16107044931) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 7379508371979579588652) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 1153055656032239652) (lf 16309215443) (lf 16309215443)) (lf 1144050111280365750)) (node (node (lf 11476770955) (lf 1144021519950659638) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669479) (lf 1130538755527983112) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 1153040265150922822) (lf 6510321741) (lf 6510321741)) (lf 3187075)) (node (node (lf 79724123619464) (lf 9664364560) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228309039) (lf 138003205521456) (lf 4228309039) (lf 4228309039)) (lf 7449944167) (lf 3178821)) (node (node (lf 15369412773) (lf 117659824472116) (lf 15369412773) (lf 15369412773)) (node (lf 128106595147973) (lf 7969876220142187741192) (lf 128106595147973) (lf 128106595147973)) (lf 140203907735783) (lf 3441021))) (node (node (node (lf 4630585349) (lf 900805692213452828) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622097) (lf 8855256906177794457646) (lf 35737416622097) (lf 35737416622097)) (node (lf 103366625961301253300994070) (lf 9076861025044543668262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1693418338057388088)) (node (node (lf 86321394720901) (lf 1144021520621748288) (lf 86321394720901) (lf 86321394720901)) (node (lf 12953526455) (lf 1130511268139532302) (lf 12953526455) (lf 12953526455)) (node (lf 8523604055) (lf 9076897092324469669996) (lf 8523604055) (lf 8523604055)) (lf 3244301)) (node (node (lf 98966046916740) (lf 8855220860888101011472) (lf 98966046916740) (lf 98966046916740)) (node (lf 141300197744825) (lf 891820483057057819) (lf 141300197744825) (lf 141300197744825)) (lf 16577781959) (lf 3539277)) (node (node (lf 12416508069) (lf 12885590080) (lf 12416508069) (lf 12416508069)) (node (lf 1663115) (lf 1071933684510490636) (lf 1663115) (lf 1663115)) (lf 1657386792662138928) (lf 819744752043212816))) (node (node (node (lf 1105927) (lf 864785690951942188) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 9372080995515052818484) (lf 12282388627) (lf 12282388627)) (node (lf 1108003719927611542) (lf 140751984590896) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224653533)) (node (node (lf 9961448974183116652550) (lf 1135019267223158860) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564851) (lf 137998776008726) (lf 1564851) (lf 1564851)) (lf 1925351) (lf 3162407)) (node (node (lf 121506572181645) (lf 117658213859356) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 1130538759688732742) (lf 46734412161093) (lf 46734412161093)) (lf 16040943787) (lf 3440993)) (node (node (lf 1400875) (lf 131955086458956) (lf 1400875) (lf 1400875)) (node (lf 15906480269) (lf 7305793436785970806798) (lf 15906480269) (lf 15906480269)) (lf 16577880243) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 1080959575597277230) (lf 13355835527) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 9372081006510169096264) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 7969885260326791331908) (lf 778333) (lf 778333)) (lf 141304359002353)) (node (node (lf 1187857) (lf 1080987063388209219) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 1130538757407031332) (lf 8389107741) (lf 8389107741)) (lf 7315693637) (lf 3260721)) (node (node (lf 158336117374992) (lf 139649520484396) (lf 158336117374992) (lf 158336117374992)) (node (lf 14430036103) (lf 1108015258960576620) (lf 14430036103) (lf 14430036103)) (lf 132507057627309) (lf 3342703)) (node (node (lf 90673421184014633310388236) (lf 139654083887216) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679505) (lf 9076861015148939018260) (lf 1679505) (lf 1679505)) (lf 1135041812513980596) (lf 13422362691)))) (node (node (node (node (lf 1335431) (lf 16913031292) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 7379517379178834346028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 7969822193439333613606) (lf 48933972254741) (lf 48933972254741)) (lf 9372058511608756486326)) (node (node (lf 1155085) (lf 105558753960000) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925158) (lf 137998104920076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 1153052359779008582) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 12013723795) (lf 138548129792016) (lf 12013723795) (lf 12013723795)) (node (lf 12953575599) (lf 138005084799024) (lf 12953575599) (lf 12953575599)) (lf 7449927751) (lf 3162439)) (node (node (lf 30239724199943) (lf 139650057355316) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906183) (lf 8560181037701221892104) (lf 128107668906183) (lf 128107668906183)) (lf 16175194287) (lf 3359103))) (node (node (node (lf 4630683653) (lf 963856087936163868) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446957) (lf 8265006131814288850990) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415315) (lf 140749836845104) (lf 135804250415315) (lf 135804250415315)) (lf 1007723)) (node (node (lf 112711552868493) (lf 963880277192015939) (lf 112711552868493) (lf 112711552868493)) (node (lf 499763) (lf 1130537656418992142) (lf 499763) (lf 499763)) (lf 141302345474265) (lf 3244303)) (node (node (lf 14429642899) (lf 8855301925681393827856) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231151800) (lf 1130531062973005892) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1908841) (lf 3473749)) (node (node (lf 15637880999) (lf 138551351017536) (lf 15637880999) (lf 15637880999)) (node (lf 12249124504285601153092) (lf 7969876222341210996748) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 141303419363561) (lf 89619862028304))) (node (node (node (lf 4764803079) (lf 1008900880973979692) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579237) (lf 8855401025763917086774) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401685) (lf 1108016358136594480) (lf 5973401685) (lf 5973401685)) (lf 9335178535360133824700)) (node (node (lf 1215997189231337478) (lf 117660831105108) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 2056371) (lf 1130538756467507222) (lf 2056371) (lf 2056371)) (lf 1990891) (lf 3326247)) (node (node (lf 120958896808076) (lf 139648446742556) (lf 120958896808076) (lf 120958896808076)) (node (lf 97926681115941660810297348) (lf 1130534362850115672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727060930637) (lf 3309923)) (node (node (lf 11745468587) (lf 15033172052) (lf 11745468587) (lf 11745468587)) (node (lf 1663175) (lf 8560262105793049591822) (lf 1663175) (lf 1663175)) (lf 8389566579) (lf 11543273516))) (node (node (node (lf 1122313) (lf 864790088998453300) (lf 1122313) (lf 1122313)) (node (lf 9002857884217955877012) (lf 1130485978969063432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 8560262135479863541828) (lf 778315) (lf 778315)) (lf 141304358772929)) (node (node (lf 1140973577) (lf 1135039058432458864) (lf 1140973577) (lf 1140973577)) (node (lf 16980123837) (lf 1130511269750145062) (lf 16980123837) (lf 16980123837)) (lf 6778560549) (lf 3424567)) (node (node (lf 1368227) (lf 109962840309806) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 1130538762373087342) (lf 57729259987013) (lf 57729259987013)) (lf 9298240007368016167084) (lf 3457393)) (node (node (lf 130303739076749) (lf 7895990175650529263644) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974497) (lf 1062939679261065252) (lf 1974497) (lf 1974497)) (lf 7986896983) (lf 13691805772)))) (node (node (node (node (lf 1597579) (lf 774708756574732316) (lf 1597579) (lf 1597579)) (node (lf 855780147877691534) (lf 8265042159511796252716) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632852) (lf 1153029267886997542) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986815065)) (node (node (lf 42334217805837) (lf 1008911880586788928) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 1130522263121756172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 9003074076237361938520) (lf 8389369885) (lf 8389369885)) (lf 3383707)) (node (node (lf 29139004465171) (lf 6641602564839673528336) (lf 29139004465171) (lf 29139004465171)) (node (lf 17114325175) (lf 1130512370469748792) (lf 17114325175) (lf 17114325175)) (lf 6912794663) (lf 3408201)) (node (node (lf 10847144907794593103878) (lf 12214501430) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 9076861008551869251592) (lf 13490495625) (lf 13490495625)) (lf 9372026984762366017710) (lf 3473791))) (node (node (node (lf 11074084997) (lf 1134996726765027356) (lf 11074084997) (lf 11074084997)) (node (lf 11216124835161333678124) (lf 8855401021365870575662) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 135804250415255) (lf 972886377069330480) (lf 135804250415255) (lf 135804250415255)) (lf 2056427)) (node (node (lf 112711552966797) (lf 1080973874818842696) (lf 112711552966797) (lf 112711552966797)) (node (lf 516139) (lf 137998641790996) (lf 516139) (lf 516139)) (lf 843877) (lf 3522845)) (node (node (lf 118209782145159) (lf 94568469331996) (lf 118209782145159) (lf 118209782145159)) (node (lf 565315) (lf 1130538759554515012) (lf 565315) (lf 565315)) (lf 13282160193960349040712) (lf 3424599)) (node (node (lf 15637717129) (lf 117661166649416) (lf 15637717129) (lf 15637717129)) (node (lf 12249124504285601103884) (lf 8781713105571002810380) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16175177961) (lf 1080953530431176720))) (node (node (node (lf 4764917767) (lf 1135001672419401772) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 9298077853035035983936) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332425) (lf 1153029269094957112) (lf 53332287332425) (lf 53332287332425)) (lf 14093884496544902398014)) (node (node (lf 1187983) (lf 139648916504660) (lf 1187983) (lf 1187983)) (node (lf 4362575925) (lf 1130504672546062372) (lf 4362575925) (lf 4362575925)) (lf 1990819) (lf 3457325)) (node (node (lf 1556630) (lf 105564659515436) (lf 1556630) (lf 1556630)) (node (lf 1026930679425286276) (lf 1130533264412213352) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 110016382146554406048989228) (lf 3309929)) (node (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (node (lf 1630351) (lf 1153040261392826382) (lf 1630351) (lf 1630351)) (lf 7852433461) (lf 13087653934))) (node (node (node (lf 1188989885118226438) (lf 1080962877555081268) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 65424767508519) (lf 1130504670667014152) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 9076770969544670511172) (lf 1810635) (lf 1810635)) (lf 141303419248833)) (node (node (lf 26939175837705) (lf 85771570872336) (lf 26939175837705) (lf 26939175837705)) (node (lf 12684992669) (lf 1130533259983028262) (lf 12684992669) (lf 12684992669)) (lf 15638241445) (lf 3473723)) (node (node (lf 10773132750418740527108) (lf 123156980039726) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 140754334695542) (lf 57729259986953) (lf 57729259986953)) (lf 9298240007367613317292) (lf 3424633)) (node (node (lf 1062952877763674252) (lf 7527136358968959959068) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16175079629) (lf 1153029267752779812) (lf 16175079629) (lf 16175079629)) (lf 7986667575) (lf 14362632278))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15033172035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 8264925065921484406828) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080987069563076752) (lf 1153040262869221412) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 140204310323383)) (node (node (lf 900799099506311300) (lf 1008906383028650038) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93696104730989123407855654) (lf 1130533257969762312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 137453719142602) (lf 8560262136579375169606) (lf 137453719142602) (lf 137453719142602)) (lf 1157564758318907584)) (node (node (lf 9731956877) (lf 105562780467216) (lf 9731956877) (lf 9731956877)) (node (lf 4362592311) (lf 138001057775664) (lf 4362592311) (lf 4362592311)) (lf 16443547813) (lf 3440961)) (node (node (lf 11611185285) (lf 105565196386356) (lf 11611185285) (lf 11611185285)) (node (lf 12101532535098123534404) (lf 7305658325498614562824) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 13503521126143666995246) (lf 3375485))) (node (node (node (lf 872488965) (lf 819740898585133084) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 7527091332868290822190) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 8781623047872106397734) (lf 48934106488855) (lf 48934106488855)) (lf 7047159865)) (node (node (lf 95117487743115) (lf 1135012670153392192) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362543157) (lf 140754333827084) (lf 4362543157) (lf 4362543157)) (node (lf 16980353181) (lf 9076861061328427384936) (lf 16980353181) (lf 16980353181)) (lf 3326217)) (node (node (lf 810733704834072708) (lf 8855211853688846254096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575929) (lf 1130537659237564472) (lf 4362575929) (lf 4362575929)) (lf 16577847527) (lf 3440973)) (node (node (lf 100617059360903) (lf 139650191573046) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262138234951729288) (lf 8707610877302113878028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129722695729) (lf 13087408144))) (node (node (node (lf 11074183301) (lf 810742501865848876) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 8855355988668131672116) (lf 12282405043) (lf 12282405043)) (node (lf 972895731106496662) (lf 1071975465952673840) (lf 972895731106496662) (lf 972895731106496662)) (lf 14020088513050138345532)) (node (node (lf 7527046286980775231620) (lf 963882476215304259) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1548467) (lf 1130537656821645332) (lf 1548467) (lf 1548467)) (lf 1990885) (lf 3227941)) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 1130533262130511942) (lf 1630403) (lf 1630403)) (lf 7449976939) (lf 3318163)) (node (node (lf 1044936279761125512) (lf 13690896460) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13758931085) (lf 9076545759876487626766) (lf 13758931085) (lf 13758931085)) (lf 16443662547) (lf 1143993478645571600))) (node (node (node (lf 13355786375) (lf 900815587818102830) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025317) (lf 9372081002112122585152) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564376776) (lf 9003074058645175894072) (lf 14564376776) (lf 14564376776)) (lf 1153061709118619838)) (node (node (lf 11745222791) (lf 1144031964036055126) (lf 11745222791) (lf 11745222791)) (node (lf 4094074909) (lf 1130533259848810532) (lf 4094074909) (lf 4094074909)) (lf 7852597349) (lf 3178801)) (node (node (lf 6510092317) (lf 123156845821996) (lf 6510092317) (lf 6510092317)) (node (lf 98531217821732469624815622) (lf 1130534364192292972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507057823917) (lf 3211631)) (node (node (lf 59926672416781) (lf 138553498501216) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679561) (lf 9002893894868871446548) (lf 1679561) (lf 1679561)) (lf 1135041812513980596) (lf 12886237248)))) (node (node (node (node (lf 1335429) (lf 16107724912) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 7527082324569524437036) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 1153056755543883812) (lf 14430134419) (lf 14430134419)) (lf 1144050111280234678)) (node (node (lf 13624254603) (lf 900825483422752832) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669463) (lf 140754333794312) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 1153049061244076102) (lf 8389402717) (lf 8389402717)) (lf 3293443)) (node (node (lf 10134659219) (lf 117657408552976) (lf 10134659219) (lf 10134659219)) (node (lf 8523341879) (lf 138004279394352) (lf 8523341879) (lf 8523341879)) (lf 7986815079) (lf 3195205)) (node (node (lf 99517413499013) (lf 123157382692916) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 8560172030501967134728) (lf 110514274869385) (lf 110514274869385)) (lf 132507192058031) (lf 3473789))) (node (node (node (lf 2483134469) (lf 918823944650850332) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446959) (lf 9371765740242601426990) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151126) (lf 1153051258119880742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693417238545760312)) (node (node (lf 95117487743109) (lf 918844280247222339) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953526453) (lf 1130512367651176462) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 1153055660864077932) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 98966516703364) (lf 8264961079325340647440) (lf 98966516703364) (lf 98966516703364)) (node (lf 141300197728441) (lf 1130512371275055172) (lf 141300197728441) (lf 141300197728441)) (lf 16577781927) (lf 3375445)) (node (node (lf 11208532105) (lf 117660629778496) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 1098955282677366796) (lf 1679437) (lf 1679437)) (lf 1657386792527921200) (lf 864780748316999696))) (node (node (node (lf 1006706695) (lf 918828892922937388) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 7896107283534492270646) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 1099008059235991600) (lf 1777753) (lf 1777753)) (lf 9445872513900345131196)) (node (node (lf 1215980696489771014) (lf 1135019264605519939) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1564843) (lf 1130504671606538262) (lf 1564843) (lf 1564843)) (lf 1990887) (lf 3211559)) (node (node (lf 103364630315148) (lf 123155772080156) (lf 103364630315148) (lf 103364630315148)) (node (lf 42336097181701) (lf 140754334302278) (lf 42336097181701) (lf 42336097181701)) (lf 9224444023324234301610) (lf 3490145)) (node (node (lf 3154485291) (lf 138552156323916) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 7969876223440722624526) (lf 121509793800333) (lf 121509793800333)) (lf 16309182643) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 1080971124630487086) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 1135019264605585484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 8560181070686570725444) (lf 761939) (lf 761939)) (lf 141304359002337)) (node (node (lf 9346855575561) (lf 1080987068958376032) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953559221) (lf 140754334023716) (lf 12953559221) (lf 12953559221)) (lf 7315693605) (lf 3391797)) (node (node (lf 303139) (lf 98967723868206) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 1130538762238869612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127590605) (lf 3375473)) (node (node (lf 90673421238059478307651596) (lf 139654889193596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1843401) (lf 7305658333195195957270) (lf 1843401) (lf 1843401)) (lf 138554908639412) (lf 13423370312)))) (node (node (node (node (lf 1597575) (lf 17046986878) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 7896026213243641315372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135043605) (lf 9076626837863919976486) (lf 64327135043605) (lf 64327135043605)) (lf 7986913385)) (node (node (lf 24740957921293) (lf 107215269298240) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651925142) (lf 1130504670935449612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 8707908156658962727000) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 14161207443) (lf 139647641436176) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 138005219033136) (lf 1581247) (lf 1581247)) (lf 7449927719) (lf 3211591)) (node (node (lf 56628540203047) (lf 105565330604086) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502125705) (lf 1153030365385375752) (lf 119310502125705) (lf 119310502125705)) (lf 17114718443) (lf 3383707))) (node (node (node (lf 4630814725) (lf 1080953531236483100) (lf 4630814725) (lf 4630814725)) (node (lf 62125695672337) (lf 8855301942174068244526) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 891820483057057840) (lf 119311441748119) (lf 119311441748119)) (lf 2072827)) (node (node (lf 95118293049477) (lf 963880284506996808) (lf 95118293049477) (lf 95118293049477)) (node (lf 499755) (lf 1130538755930636302) (lf 499755) (lf 499755)) (lf 17248821469) (lf 3457297)) (node (node (lf 12282159239) (lf 9298023783451228373008) (lf 12282159239) (lf 12282159239)) (node (lf 140750441922748) (lf 1130533261996294212) (lf 140750441922748) (lf 140750441922748)) (lf 7584161895) (lf 3539285)) (node (node (lf 15637733513) (lf 139650862661696) (lf 15637733513) (lf 15637733513)) (node (lf 12249052438445024641036) (lf 7969885229540465754124) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16175194345) (lf 107212048072720))) (node (node (node (lf 2617368583) (lf 1080958479508570156) (lf 2617368583) (lf 2617368583)) (node (lf 29140480991253) (lf 9371909859828724056118) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 140753461166128) (lf 53332287348809) (lf 53332287348809)) (lf 2089087)) (node (node (lf 9731956875) (lf 123151745450051) (lf 9731956875) (lf 9731956875)) (node (lf 2056363) (lf 140754333909014) (lf 2056363) (lf 2056363)) (lf 1925315) (lf 3375405)) (node (node (lf 990895282651824268) (lf 95669054717996) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1026932878649893058) (lf 1130537661385048152) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 68727060930605) (lf 3342691)) (node (node (lf 11611234443) (lf 16107044948) (lf 11611234443) (lf 11611234443)) (node (lf 1958091) (lf 8781623034677966864398) (lf 1958091) (lf 1958091)) (lf 7852679253) (lf 13087637548))) (node (node (node (lf 1188959098322862084) (lf 900818886352986164) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9002857885867424645268) (lf 1130493675550572552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778267) (lf 8707836088069808390212) (lf 778267) (lf 778267)) (lf 141304224686305)) (node (node (lf 26939175854089) (lf 1144046255204073539) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058221) (lf 1130512369261789222) (lf 12685058221) (lf 12685058221)) (lf 15906709733) (lf 3506487)) (node (node (lf 1400995) (lf 112161863598126) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 140754334629998) (lf 40136939708425) (lf 40136939708425)) (lf 8855504637150434525356) (lf 3482023)) (node (node (lf 846771849111306380) (lf 8855220867485170778140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843345) (lf 1098968476816900132) (lf 1843345) (lf 1843345)) (lf 7986896951) (lf 1335380)))) (node (node (node (node (lf 1335443) (lf 774704902311346204) (lf 1335443) (lf 1335443)) (node (lf 1071961176664260774) (lf 9371846803936382615596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974708232082422267924) (lf 7969885243834116915238) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986815033)) (node (node (lf 80999653353768227677749252) (lf 1008911876090257472) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515577) (lf 1130531059214909452) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 9076861052532334362712) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 29139004465157) (lf 7084324422609508073488) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564847) (lf 1130522266074546232) (lf 1564847) (lf 1564847)) (lf 16040927463) (lf 3424585)) (node (node (lf 10847144912192639614982) (lf 117659958689846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906181) (lf 7969633027961332547596) (lf 128107668906181) (lf 128107668906181)) (lf 1974385) (lf 3506559))) (node (node (node (lf 13221568645) (lf 1134992876326379548) (lf 13221568645) (lf 13221568645)) (node (lf 11216124826914795126800) (lf 8855446057362144362542) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 118211661586583) (lf 1044943972181000240) (lf 118211661586583) (lf 118211661586583)) (lf 2072701)) (node (node (lf 6346382602072256233604) (lf 1135017065582231619) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516123) (lf 1130511268542185492) (lf 516123) (lf 516123)) (lf 876645) (lf 3244321)) (node (node (lf 963870385950048390) (lf 95667980976156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 140750642249755) (lf 581699) (lf 581699)) (lf 16175145191) (lf 3490135)) (node (node (lf 15637880969) (lf 123158724870216) (lf 15637880969) (lf 15637880969)) (node (lf 13758980237) (lf 9003074034455920082956) (lf 13758980237) (lf 13758980237)) (lf 17248952557) (lf 1080971122617221136))) (node (node (node (lf 4765048839) (lf 1144008874291871788) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337380) (lf 8855401031261475225664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288981) (lf 7969885253729721565240) (lf 6510288981) (lf 6510288981)) (lf 14093884496544365527102)) (node (node (lf 11745239183) (lf 139646433132611) (lf 11745239183) (lf 11745239183)) (node (lf 4362575917) (lf 1130511269615927332) (lf 4362575917) (lf 4362575917)) (lf 1597603) (lf 3506477)) (node (node (lf 1556622) (lf 109962706092076) (lf 1556622) (lf 1556622)) (node (lf 1026932878448541828) (lf 1130534363923857512) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 139104396091627) (lf 3342697)) (node (node (lf 26941055131685) (lf 131955757547606) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958031) (lf 9076861011850404134926) (lf 1958031) (lf 1958031)) (lf 68727329169461) (lf 12080930868))) (node (node (node (lf 1188989885118226436) (lf 864791194952532022) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 65424767508503) (lf 1130511267736879112) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056413) (lf 1153040265016705092) (lf 2056413) (lf 2056413)) (lf 1157564759124345056)) (node (node (lf 3288473613) (lf 94567664025616) (lf 3288473613) (lf 3288473613)) (node (lf 16980091053) (lf 1130534359494672422) (lf 16980091053) (lf 16980091053)) (lf 16443613413) (lf 3522875)) (node (node (lf 10773348927599370608674) (lf 131953073193006) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57730333745221) (lf 7969624018563054534664) (lf 57730333745221) (lf 57730333745221)) (lf 1957999) (lf 3449251)) (node (node (lf 1062952877763625100) (lf 8855301932278463594524) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101173905) (lf 7969885242734605287460) (lf 15101173905) (lf 15101173905)) (lf 69826975031351) (lf 14362001475))))))
set_option maxRecDepth 524288 in
private def p22093 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e353875f0a7934c62cd8d309bfb169c29e4dfb8daa130438087569bf303dc03b4df7868e01c4221836e8ec71e143b14df58756121a6f9c0d10d631e0c35847698ef61da26f8c1e709da0ecc2ae4def8d9a08fa120c17104811db62c386d50e021db21cfc4fb073d1bee3cb86fb058534ae2918d2a9bdb0c6433983369bd70bdc13a4dcb82e2372a6f4c5c50c150d8e19f83629bcf09ec6e64de5863232d26e4c05f1b9a372436a4de385e207da1aec34506b93786179814e9ac3022435a4241833a0904366cd610d99377e13d819e9ba70d140228dd29ae705c46b9455d8a8e15726eec33f050636bc6e68dc19b821c626edc05300f5374e1e8835a9a5713ec6e94395868e14841ca8d2a9bb301541b24dc780aa371a3a9c7850ea613026ebc2690bd537560b880531ae7146c6b9407f8a9615da03ec07d000201fa6e9c38d0a89374619e802d06a90e7e1a2839e9b7736ec2b94dcf805a36e21cfc049073d37360b8851d033d0e7e1cf835c9b97081c0ce4dc98e021c6c6b54dc7867e146421283669b8b0c8c0ae4cc98012005c6644db79b6e1b526e1c269025937063a386d2886f10dc2434dbf9a8e1d626dec209033936ee26a85e49b730cf4278841306a936de380871b06c936d62e2850509c136ce20a8354874314141d04db1868a33226d7c51908520d9a6d6c75d00f61a963a386a4853714b4033836e85330a64166829a9b5700e40828d8e84ef05c413b4da9827e00346d3c0dd010d1ad60b88207033a033606686d10ef61ad26b2c171033a359403d42778a26016c0cf427384ee0b1c139436b86d611126d2c39b09f61512667c47f063a199a2f7c10f024d17a62f784c70bd115f600c80ab199d15e62be84c50af1368e318849901360ef42ad81ef1b431e3c36ec7770db91b8638586e09b3f14240c84d9d8a9616726cdc5c50a0a179a08ac133022a09d41584d99898613142ce4d97862e057a661c2170c66330a6cac45f12951d7e380875e8d1b1a343ac418182de00bc0f481809b270c5c65a815d1b23043c0964d8f8116030a6c6c6390c6e1a0a309c08b02bd183e30784cf0c2506ae0ba852f0355362e087815c9b130bc46c3c317066d1bfe161870b0dfd3616144879b0deb1dfc37a4d838bfa17e44d34d818a4e19843064117822e121a6bfc3170661343e18f8d0e9afb18343058291088d35ee14784468ca7194c0b48165128935e604580c09aef05dc0eb80229abf01546af4d75996a049a6b9c27d033d35c618a83309adf01540158d5e8e2b1a7c346c68d0e2a0d926b6c01509c135ae28e8365867e0d921abc34506ad35a619f805f06cd359e0ba852b09c13596662869e8d8b01e436287850d411bae3bd86ea9ac714f40ce8cc50eb135863c186e69abf0cfc1b28d5d80f21c543c1869e9ab7185c58b4d5983aa08726abc4191aab1e34399c77f0e6532f63188cbc9aa703a4071802287430d141d0803f06b93546270863b0b96121a6a7c309065535363c6877d8c561a5634a877c9a97123c3204353867a0d4a6a4c6c31a8f1e0c38a4d4592fa350e0b2893e9a8305bc0c046438c62190a498ccd1126134fe03180868c8318c432044718c7611c269ec4ff0bc911c62e3848681930c8c33440c5818a002c06443bd85d6156c32343b9877211c41de4d3b8932155465e4d398c7219d469bc3190cd1194e4a7816313610cee2518652825f18dc32886530b8a13fc270412b82560034097433986760b1419c4d3580920d621dfc08f077e030a699ccb70e9134c6190866a9a5f13ec1ab4d2d89d6060268fc3471a3d199618e86649a5710e41b74c17849e0b6260acc150c3a305a614c6270c3e30a2694c0490259349e087813e8cd718e43354d25868a0d7c1f3835c8ecb1e0c3b24d238a12012c1ad47118e8e1c42690c7850d89347e21d839106dd1b2e087804704d604b2348c6910d9534760c3802284470f741ed82229a3718e40d5852b0a5e19aa68cc1750355345e25086ba9a2b03ac1114d13830e07da688c4d50bcd343e075815e9a1b05d429881aa8d5b1dec3564d0b85ea0cda684c5c50bc9341e31b86528e1f1e1438747398f2e1ce236cc78b0db1341665c874a9a071ce43cb87868e7f1d4439f4d018d2a1cf267fc4a519fb0bcc0aa4cfb8e221d1c36440bd894a02f267cc4a719f1199631c86648c5f1c3c3c2875a8c5318bc13e862899f30c040aa4cf78bb60ba43224cf58a9615d23bac7750b5533ce0ea821e8f2b130c30647898a4e1832349c7890aae1a4c3b885ae8eeb1e543cb876e8d2f1a5c3ba4cf1996e1e1a677c2f1066133961738ce499db02e40aa4ceb82ee05e416c4ce983aa07f2673c63705fe15c432a4ccb8c62332a672c631093a176c3224ccd860e3332671ccd3065533860c282f703ed045e08b815c99bf1c14377c78b0ddd33761a4834b090d336e22a840b08393366205842e997732ec2d74cd78aae07ba66ac631054e176c195864319a732e4382469d8d3a1ce42174cd19212058c4a34ccf82aa054417c812c999b09141444ccb893a1912664c50506b9331e3618cc58f061b32384c7a106561a6e34d87089987197c3ce86e58eee1b92660c2170ede1b8e3cb86e2997f043c0114cbd8b56191c65dc77119731e2c3c44cb78f2e1e5265ac2af05de0cc2659c2f703f102f605e86bb85fa055234cc6990d75) (q (ReplayFast.packedGroup 6 0x1d3c36186c7198a1bac6f38243185a0ca420a46af873a0fb471046a997be07fc0858bc1011231440f1802f02f607ec14c839d01da327c02c8923194e38841d780a30d521abc66286c91a8212f46e5892092470de44af4415836631a214ccc83006e13d40bd81ff18a2042c5e081fb03c6350436180850d620a644af43a38e261a440c1429983fe03b464f8c5106e638e46488bdf07b632a4105800483ff327c6288923192238f460481ff004a00fc01d803919062fb45e08373082a078c72741ff993e0a644918c911c7a07fc65383a306e20dcc70c8c828747327c14c8923192238f40ff8ca71812385c27a84f3190632b41d18db09c2f07fc6538c091c9638fc70b8c83021e00dc5f68e530e261a440c182591c8d392e0ff8ca71812094c7254e5580be14746de4e53882a0d52725c063010e06dc1d18c2d190600dc0c18e2f9c4e1b0a70bc0631c5e1b3c38b81b7185a017c28e8dcd1c2e0d9a717c0630e1e392c7178c829c9700dc1aa8415025a2fb271fc0631c5f0e8c04341ff981238fc0ff8e2e9c7f3144012803f007600e46418bed178210540f18e3e83ff0de4288806318a2021c0d98c2d00be188c65681ff073a320a0ffce4b082a07fc5f64e4b806e13ac71f83550e1a1c3c662875b033a08ac29e4e3d9ca6327a491cc9f18a238f4012803f007a00ec01c8c8318122fb45e081fb082a078c7278e3917be03cc4914e3f86fe393a71ec299072634fa120c057040e144c12044278b4a38fa14cc299084d38c664184fb0efd109e71d8bf085332fc464f8299084e30b40d981b71c79109e1b88e4b00b6064c7298c0918a2109c0df8ca709d630a41ef8ca885330a647188bc09c8700e40434921836e30b214ccc9f1c862f7c14c89211ca706e40de8e3c92433924030809518a230240fd81e3124238e46418e51807e021a727c4f51a8233ec1aa4e4d81fe2482724c0ff18a10a6662880ff06e22fc46288e49185a0a6463481b9037e3024653802f03c61d3c3618e271c970e4c6484299853e09ec14c89049c93025462881af181207ec0f188fe9c8f06fc6344e45844e23fa721c0cb02b5390616781fc9c7f0f6c6544427889e04c41b0844b084e30b4634829904f6267a71ece2f194d38ee098815a9c730dcc71a4e37878e0d6271ac3dd192138ce01b84eb0a7a1d6c3878d2106a635041d781dd1b5538c601c8061010d38be3138c689c13147402f82091af9086e10d852b1a310766099802281ab017470440d383b21382002c0d5000a034a716c20b0b0d38ae687897c9bbf016c6ef4e2988b2243a713cd471ad5389627883549c47067c6e083669c4300fc27d835a9c3f0bcc0a94e1d849204626f4c5211bd1386e2528150819f1aa435880ce9c3313ec1ae4e05863605826fecae1090d37c622c89bc9bcf015c7024ddd8a2606726e1c4e90a7936d66e08dcc9b4701646d14d7d9afa35aa6d9c10f1ac536be05280229b5319f419c4da39ad614741038d7d8e361b540ce4d658646057a6b1c13f0636057a69dc53106dd34b6291836e822b043c08a4d1b8a5e35f267bc0570d6933b60348da899af014c6b24ccd8c6234ea614c5131ac530562728dfc8f2f0bac6d1478b985230523c2c1751a351e0e1758cd68eff0d146e1477b809e38123bbc5a31be11dae0298dca8ec30d146da475780be37723aac33f1b5d1d4602f8de68e9f05bc69643bd8c620ef23a3c4a519d91926318864882ff05bc0bf417d82de05f20c1c16f0305052e0a0814a86a30cf41a84745854233320ccc17103310d9e19f8366833b05c40ce419b82e2066a32dc6330cb51976319865c8cb318cc32c47438c6233da322c6310c890da619f83688c8f18c4323465f8c66197a385c37f1b651be638586f88d7b1c2c35e472b8ea21d3a380c7510e551a9e38086a68d1f1d1c34747198e8e1c62357c7470d5d1ca63bb87288e431ddc39046b78eee1ada38fc77f0e3d1bc63bf86f08a931e2c2a4468b8f161a2a392c78b0e491bf63cb86fc8de71e5c37946c18ed61b0235fc77b0d7d1aae3c286aa800f1e0c00345498ec21522260c75709811d063aa84c088f31d1423c46fd8e8211e2345c74308f10b0e37e82c2800f1a2c003468f8d1e001a6e6c05f1b99371e1bd8dc69b3f05cc6cf418189de06026b5c05f1ad50cee31b833a9a6b0d1469a4cef862a33ba69bc6391a6d34be1a28d2e9a3f01c468f45d18c7617420edc17703b5198e31c86628ccf18e433346698c7219a20c8c17303210d661a2835886bf0d141af454f8c7a153a328c6370ca1193e31b864e86df0d1c1b7425182f20942208c34b0821195631b865499970bb4665435b868a0d6a6fbc52d1bed032631c80c89a1b01cc6864d23868a348a673c4a319cd370e1e3835a83ff043c6e141fb83f60b240ff4db3806a36ca14dc397068e10e414d4dd38a02374a36ac7010da9385e13c8423027d383e2938e0e9ac705c410485a51ac536de2888db69c2b14443464dbf9b7e14f22bec4a50af9384e21d84668e631e2c3984db3867a13a46d94e11805a01ea704c33f1c110d5619e8354833f05c40cf4ddf82e2144c6ef4e0f8cc2182a706c0ef00f1382e001807881cb03940114e09884e0d9a6dec1711b79381e215873d88f21cf43bf87449c0b144c6e54e0389d214342d2853c9c0303f403c4dff80d2057a6ebc5051bad) (ReplayFast.packedGroup 6 0x177c5f74417882e0ed264ec24517df0ba464e4737893e2fba35ec6bd0e6d2fbe33b8bee994f17e432e4c9f8f0e1d0a64ec2610de21e343224c9199761902641c18504dd1d7e178875e98fb02c467c4c698bba18aa628c0b1029d30b60c281f8981316143ba4bef8ad6341a5f6c7910e5612c25efc4950e851dd63ba865e97831c941dd44d5863e13525cec4710bd52e1e3cc8cb90e852e1604a814a970712542ec864496df17646654b6d8c562dae34a879a8ef70d342298c7c8ebf0c5419b47158942387a362c5ff0cb91afe18785fb0cb91aae12286fa8d4704840a544d581b6057a25fc73f0f3d105e3808790879f176464e43c3894233f21c6c4a102a90d761ae838d00be01745c1438d86ba2e1c02d8b8486bb0144029805517dd0b0e27a802e809f013c6fc421b80d232fa108c51d033901de035821a800701dc1ef8002841b00ac07e86c51c1907fe10b86e5058505ae20b8e248257108c13c8e2281eb14241cc877e814313542f5407783fe2e7403b8c83005a02845ef804f0d4601e434f8d4702d630b400183db0719028600181ff173a01dc6418377078501de03b816b185a07fc5ce8bdf009e2dac5b680a1178204ac64f839f194e0d74604802b041a03d403c8371078e34d2106c4eb0056144c02786a10d3e3484662874f03061dec6ee819f048a0b94106821107831bec36b81ee86bb02845e083c71add04ae0508bc102560e6c653412b81422f0403b80490c4e188c6348cad0a0a375c1af83cf078211c2050c6bf194e01dc02487151b6232b427381ff173a2f7c0778089004e013c001835d06b214241d78c0901421a8425f8078814307fc5ce80270d5634840508183028e094c095471586e205ac61681ff173a2f7c35f8ca70a262dbc34f8cc50ed6314235fcbdf03fe2e74077802700ee05ac616839f193e1afc648851d06f6357a35fc07709f601246de407798a22fb40ff8b9d02d630b40148bdf009e000c07b80770d3e33146e5851d07851a8e07a8bde8b9316dc6d2438d9ad6324207ac1ff01ea2e720b5c715194e36fc38a8ca7196207fc5ce8bdf18a203dc001852b009e1724604802b1c321a8c35f838d04a609645f6816b0255172638a81b1194d05ae0a3832902d512f62e48250871b07fc5ce802b01ee013c03b86a11a421ac465684f90d3e351c0c184bd09ea320c2a281ff173a013c1c683710ebd1c5600183c303fe2e741be851117be013c62880f70e2a07fc03e8b9c9c1b13ac0174d6f8a12012c1af4cb1800616e4658423f8dd608fa654c1db05b112fe1be83c387b63242066c4d5098a17aa001cca90006329c25f8bc1019a0f0c6048c5117e313ac28685a5082a00ba5b7c027009e38321e1cca90006329c6b78bf1193e2dbc352875d07852fc65b7869f198a32a40ff8b9d17e230b4029800518a12fc60018ca70c4e38c25b7c0cd097e2f040ff8b9d124303ec03e43c3819a32a40018ca70a1a14f46e184e319060e641e1475f86ca32421abc75f00f103360018ca7019a2fc44908c0909d60d5a490c1ff173a0dc40018ca70706320c219c5090787012c1ae40cd897e2f040018ca703fe2e741be8c91070a327c7248ca91a3e14c41ee8c2d17be014c1098089019a38821abc4bf178207fc5ce8e49004e014403b81ff173a000c653838319060e1464f837d19220dc425f8bc1004e2dbc350869f1a4233140c189211c2e0d5c1ea843286af0f0c1ab8d350a0a2fb412e8cac9243000c6538ca900e601b44904e1783fe2e740018ca706fa32441b88ca91a760f74490cc2d1c422f7a219c433090d12fe0018ca703fe2e7425f83710706320c0228e36897f385c0ff8b9d12422f7c027807b12422f7c6548003194e143434f86a50eca1d7462885a50a7a12fc7164921924238d2718c1ad18d138861098ddc9c2f248464881ff173a00ac0168c09190614246b0c38b0efd24860ff8b9d00aa32a40018ca70a1a35840228c8309d224840018ca7195235be2d28c509ac332a40ff8b9d00aa000c653850d06ca07fc5ce80550e361a9c03d81ff173a00ac0168c09190614241e3835e800707fc5ce8c510202000a1cdc4fb07361dfa001cc51195207fc5ce8003192201546b78d6106f60ddc5e08c9f1906009c1cf8bed1c2e1a8434f8d21198a001461681b11812078c0be82591b7d385e0ff8b9d1782009c03b4d6f9952000c6488c511ade38246164d6f9952000c648851503fe2e740d88d6f181137ce0248db08eff01143bf400387ba000a6dfc1b518d136f61c6835c804b0f8424340058a2e36f2001cbdf03fe2e7462880f7195236fc5e08005004a000c015802d1812320c27e8df30d3e01f41b8877e9be707fc5ce80f70416013c6f946b184b6385a002cc511952082c0ff8b9d01ee013c70c869f0d6200126dfc1ff173a314407b8ca90416013c01380891b7e38660ff80771739385e27981829ac307fc5ce8d6106ee01146414dbf9be61a7a6b0c1ff173a0dc41bb8e3092470c4c65a43a5897211aa0ffccb103fe12e41d2846a924336fc1b2462f86a618bc29e46b580ae3582213c057084d1abe0828086805f00bc0f18d408d53108c1b4447980b609ec0cf4427811203cc35a42998e6611e20ffc1ff1c7a30220ffc1ff02120a6220acd210eb614f214cc29903fe03b46288bdf02162f0401781e30d5232443578ca7084e))) (q (ReplayFast.packedGroup 6 0x161462a4e31861a38c2295c52b0b393c862cc8e709e3f02a404942218b2a088278ecd5302b53c6e0e185bb0671112e1f1844a9d9f018c767456d8ada07da6ffcdff02b93c6617b8125016e053a78bc787196e1b1278acd5302b13c4e6aa86409e2311f41f24f0f87560f92786c5210c193c2e1888ca69dff16142aa8ccd0b560adc3b7815f0dc63bfa0c7c2f7031e04941364f09801a04fa783c1a9043d2e2618b8cb481df2ea45c480ef179106ae0e581c300ca06aa658c13719613c162568d349a2b0c7c68a4f03816e07da780c31d0c123be2035c32300d50926124810f04d93bfe06582169dfb0b8c3224efb8c1219aa77cc5910cd53bde23b865c9a2b165468a4ef5859a0924779cd5302bd38c62fd8e309de307c432d4eef830a07ea2a6c54d01213bb666e812e8b03074c2c082169dd71644334433b8ad20cea1e9c47b09020f4a140c281042907ae2ab81cf03d50b062e98c8283e30b04107828681cb039c07241c7824a07c2041c083038d3ba62f2826e9dcf17941384ee5824604940114ee38bca09ca770c2a513413b7e28385e4947f39e40ae406b8f0a01ac0af48ef845a08e451f40d385a60b2406945d182ba045c09f424b84961742475c8eb11de138276ec24900453aae3038eaa9db7048c0114ed782a63b5c0aa40d399d6034c16c4ed9845a08cc5034ed78082030a76ac15502a601046c74ed3830a0712263c4c709861842768c019027d3b3e0308eac9d9b04c414440918122076a765c2390466288a764c3230cd53aae30184e09d4f15fc2d64ea1851e0572743c0cb02bd39ee18d82d89977155465d8e478aaa391a734c18d0395163e17c81528b17162c2c784e09c7f0c4471f4e4f86ea3a9a06ac51d01a935762898d5c8f730dec743457d86f61ee220ec48b0839002e005857c9a6b0c4469a4cd989523362279c4f31d41249e11689269be305a473d4c8385ee320a6e5c4631be118d602b8dca8a9318d42a446c5861e1b12330c5270cc1084602f82109b9f0bd4727416b8702373a01ac03502d538661758e188eab01743aa4cd585c63352724c5a30a2a082c2a38586897b140c755426384c612f26e0c5051b81367e17a8e489a77129c734456f80e634ea2b1c04b1b3d103631b83010caa15bc2b18487081a1382763c1551cfa030a362c4ad0d893b1618f80eb02c13b0e3398d369d832a742434e0582763812140ccb70cbe196c23b82810df53afe1178d4e9d7b19e46854ebb81ba057a66cc45119b11dd61858585045e1dd275cc3230ccd3ade2c880c89d6b0b8c5c14eb380d606aa758c4a502a93abe2b8833a9d5b0c8c0b04eab808607d40c84ea989fe3a32753c02d09d2144403d86a10d3e1c3c6a3835508aa3a3a25ec111097937760298ddc9b8301241af40d581aa370423c4ea58872183a6ddc4ff1b75192e3258ea3897219fa750c25d03053a7e1e2857299f713d467d4e9989ea00dc74c4e9d816a15ca74dc2971a1908fe07c823e9afb017c6be4cfb806e33ea74cc16b04ba0e8a74bc03709ea35022b6c56d018135b600b8d6c99f70d4c67d8d409afb14746be4e958a0201141e8835e9d2713a41a946618a9619842d8859c9d130e2c6f7c3c51a451c4e38986a700f9371e02980789abb139429e4935893a0bb4323492d841237bc00249298a26109a1cec501007e0e74744491f87c6087a48dc91b124e247c1158934924f089c11789269237246c496823512511ee602a8d5d1b8d1ede3dc84510f6d3a4602f8c289d1f01541b34e8d8a96359a745c50107323a261e2835a9d0f015403d4e8584f23732741c4cd0af5028e04480f301450d5e02a85a709ca0df428883568dd334843744e81810a071220ac4150e9d39fe0bb8175043939f667c80411cb939ee0b388fc9cf304d409c80229cef12ac319814109221a2a73ac46b089539ce2b2855f09c139c62f085e309c139be18d813b02b9298625484ab14c139b618d813702b107c605c815683db07c415b81ec9cd70c5c19186869cd30c043284435886a121a6ebc4a71bad39762538e5c85770a9c15d4d1185be089c734422589fe34442ba4221844a0b3c11043bd891a2fb41de4e69839e07ba733c3f50d0111c623884109cc7164c7314b6b8cba2dac634c2a718d139962fc842e9cc70c843344e618e7632e45b74e5f816633e272ec30102a5396e1808cf9079a0cea72cc0b302a1392624f8e489caf123c3a14797839e08a43cb4e538bb2102c6dfcdbf0f19393e18c86710669392e1d68092814313fc05085769c9319ec6834e478932191a2e5c1130b9610424ddc45f137538fe1158c089c7b0bbc19a4e399a9a332a71ac0951c6938de1dd8475096138d608d814e9c63161432d4e258f1e1b747104e238916117c2584cff816633fa20ec45f083938860e7822b03dd38662ad84990c91375e1808d068db712641de42bb85be375c382832b057a0aec0f782610de21b6a6ebc6d90dde375a70bc4550bb218aa6fcc131085f102c22a842e9baf07bc160826080ff13fc03f4dbf8e661072347c68f0e8115862b3856109c1329e2568ca69b7b17e46d8c30b0cb9037e06f821c97831dd42d5847517821dc26d2c3131adf0ab41984d5f848a0a8c5f7473789561afa057c2ff0e6d029e05780a69a6b161432f40a7814e008a671c185038132fe67186449963068c1494cad848a) (q (ReplayFast.packedGroup 6 0x34e5c48f6d0d1e063c2578edd0d060bec6c685c10396062c73485b907d6129c32a85e104d6034c0ab8d991ed60efc70284709edb3db43478d971db93db6347818f095e0be40af8f25062e1a0a7b5c019001a030a7b0c1731ec13da63d381690fd53d9e25386549ae30bbc6b84f658696136c268860d088930b61678c2c9ec73b940a9468f97121a3a7aecf5d18ea0ddc643468f8d1e12bc0c786830ad6363407180e91dba0bdc2538e5d0caa3374772826b1ec305dc0fc4f5f9eba2e345c9c37517253d761be838318d91a3e347818f07d617040e5818b1b1e3d7433c8cf91db92a765a18a9d15062d4c39f8b509ebb12bc5c486829eb7129c67c808b1d8d3d6627c84fd04dd1a3e257818f055e1a3a781cf0306b11a3e3418edd05f633e473e8e5d1b1e09a43474f57855e1a0a7a3c9ad08a226ba79dc9d908a22782501c491091a122c501462d8d2a18b2781c2f9024a01140a744718d063c0425384710ca93c063418d8d094e121a339c1730ce50d6e1ad800f09c13ba626584d90af53a0e2618e82831f0fe40c74ee788c622c622f88b08ce705d40e0427388b209ca0c7c18f0ce63b762578df10ca6241a768c5050bc92976247848d14b93ac617c8ceb1dba0b626ccc2f9039607240c58d0d07ca11f41df8156984f082c1038c26988f084c62344cf899e130c2f24a6f82e605e45374d0381663ac2537c4dd09963ba239fc02701fa0d5a37bc48f091a122c53744c588be26b2138c48107c9092613885c5049109ce22f89d284933664773401380263b420c7c5911d9217c4757866d0ce6063c1248169120a24544868eb50bb2117c1528d4c849319cc336818f1aca038c17c863906461d1c6ff815d1a1e164476485f119d63abc1398f19132e131414f87eb0046061412444c58262131415a86f705660a2237bc6f70e7e04c43f589ad1cf233644d744c5936a1fac4d68b831cf217643c689af0d2a18aa139c66d0ce625744b989b5120e1e5c4d5418f864605740988d6501c637fc68785911d9217c417c863919d63abc78082470c060a3c09982d91a0609cc0ed818f0fd6354a139c4d7098a09cc0ec4d0382d22454487890d1d6a340c66c470986161c246534eff89b613242f54a6594ca3882776c31b1d753abe06e8d6480ff34ec03f8dd694cb299436b4e3d9a6a33c47234cf58bb63cea64fc3171d75315e28385e684a30ab415782508a9b15342c180c894c7061c7814a2b864618e41808ceb1dd9286614782b08dff0c647a7454d93d2286437f854d0ca6279469d8dd719f208e427f8551012a343c4be8a2b1d5e272c5e0846d0ee928ae4f2858518ae152c1e685768d470b9c3514a198dfe26c2351c4970d451bfe2a682f51b0d190e23d836a88ef11dc64f454d93ce2794515854d046238aa2a6c6430ca6286405e89cb1a1e155424c897d0a9a161437f4a2b93ca190c3298a19017a272c18d8d0f12fa298c5158efe9433343c3218a1912ce33d44be4cd385c60a845ef89f199a6353a37fcbc1199a16ac07882b71981190e6c483170c86263c1578e3c8c873d544f289e70dfe0ce414f86431c551bfe15683388c870ba44d08f4713e21bfc3214ef79e7e1d0a37fc4770f0d095618b815c83c30b940f0825b04aa1bfa321c5570c85098616e82609bf705c46fd819a9de332dc3198ef71de13d16171864688ef0ba465b8f4508ee1afa6a8c52d1aa13d561798d868c87176c3214f538602361a3a3cceb094a1d1c1d581171de53abe17f8eae9e9b061c7a64f5185fe0b622c1c3df1ac914de2c185370b5918ae2fe84550c553d3e17883368d570c343554f4d817607da2e7c5cf081e094273fc24504bd03ae18f80eb1cfd0f2e1e58cdc9e8b09147a24f4b85d2391a7a4c17302ea070a531c8ef0462298a7a3c2e7028226841228ce50f0e3d1631985fb1de13bee2e2860c863b0c7477d4f438a461382532ccb71a6929060658e0494570c241888a648a9b2964515830f1481086610c854c9e830c3c2ff8d850d891bfe37f87930c853cfe6788ca69e7b13e42f34f3b893a2fba79cc01b001e0302784cf0f1e12030a110c4eb0305034e66e80d283430b7c0f740d3863e345411081a101a53c3e0098009018531ae3078c6a9d8b007400880be84e7179413949bf93aa11844df4d319dc226c23b2c7650b0d1ace69086b28b3703ac762859b1a623c3c1f38df69d970f342bc422181d6088250ccecb143208dc53147818aae192237cc62b0df21e0279bc2eb046e155c3c18da10c8504de09b81d89e433c8469d4eed894e375c776854b01913b3e7678086838f129417c81c68f2b17143ca85e49e6b12fc2154ef399ba3bca76dc2f9094a1d1c0058edb0b1d3cbe6788f0a9db3121c21f85b907c93666136850704e109ce17c812504e6010c0a74cf58b0a33d46cc8c5699eb155c2c28c5319ea315a324c2eb03de36843244cb1863632c273dc2471cf528d676c8f2f14693cce08d8e5c9e63026c2ad81ec8d1f128c3474f2f845a08a450c468f8ad21952140c3110dc60a020cbc197032a1a3a778c30d196e1bcc77886fa9dd70c647754f2d8622161410b4f2b8a7616ba794c52d0c192966186831114b13c9e297860c9dd719cc7754f2184d23972766cecd02b92f0611883110b0a2f022cbc5971e413c962538e5d04d21952776c6371d7203242938eec9e47) (ReplayFast.packedGroup 6 0x113416a82d1052618e444188b7118a17fc5948b0304f62b52325c64b15062d0c1bb8b328c97192c53f837b165d192e1b983811501104e31d86391e190e5e58f837916390e4e1048a288003000401a438f9656187c5be41899ee606221b3c3fd1b1a170a000c001007a0dc469f82d1033304240af41899ee22c7a02dc05b06ea0de4599405b96860dfc5974001837a00040c4805b1689062600081bd031206bc7138afa80b700040de8189198a06e459081af15f62c3c02d8ad10c7618e41ee8ab3040e015c31a81991ae6142c13c841316c5016e02d875104f600145a281991ede2d7a000c001006b0b440ae4001835e06e40c4838f0c961d6c38780010a16144c01a8660800306bc0dc8189071e331431d863900020e4c6f3819f04f20e5c1b3852d0827110c30a43679a8e3314002819f04f2104c31d863906ce18542938d6b16910d9e211843d06ce189c5a144138c7618e459285270c2a108c221836716390e5e0c48cc5000a06e41cb8aab164a0f8c7138b1c872f062466280051a8e35cc55b8b7507c635ac5a64393800206bc0c48d4707260d9457b4393835e06e457983931ee900d60d78347007a18f431d817306a2138457a8507031a2c0401a8d91157500061cb800107270e4c6fb4001872e00040d781b903120e3c325875b0e1e33143c5805f123e1b2c209820907be2d22209c41305960b44198832912e51b2e16b863b05a218e4100821f0336149c13c83510c2a2cbc21e8b430e1636e456086cb16951e2e0d781b903120e3c16b82d115ee0164554878b07be087a3c5c41305960b44198832912e626a4042890704620fc44d94397835e06e41cb878a923f379c02f8aae8f17104c7ba805f09c7187c5a64413963a017c5794397835e06e4271870d05a20b5414a83970f160e5c48f84131651247e1cb827d0c4e2d62386c2d102bd138e0d781b903120e3c66284e31eee379c55b861f1555138e16a82d1035e06e414a82d709c6247c1c98a2489c706bc0dc8189071e138c581820907c62dd2271c2d505a206bc0dc8295072e104e30f861d163d0e3e662838f15e10e5e1cb843b19d90e3e5838ddf159a18e430f8b170c4e2c3414d843d16163a143074189837206f431b8189161e2c1c3128b150a0e187c6848b1683131d640dc81af037a0b4416a864b16422bec0c485f104fa0a5459082cb05a20cc41948996831306f40d781b90eb2192c3868189168a0e3c6be8afa871f06f45b18189168a06bc57d863b0c7208245af8dc904f21e221a8c63d0c7605cc1a2850909c106260de81af15f606e431e82d7090a0b4423f8173068e0e3c59a8e6916c6354414d84e30a0e06245a88b61082636e41a88031075e2a7c6d58393043a2acc1038a389cd306f40d781b9068e2c8431e863b05a20b540b985f1052a39a427085070c362d827b7c20707c62aca734cafb04fa0b5c1688529043e2d7c1048970871f0d1c57d8b210c7a0b5c242863b05a211fc16a81730a120e3c6a884e116c60a54294827d043e2d7c1048a248c9718f4242847f02e6192c1a38e690a1235447b74e698c7a0b5c16886391cd22bcc58d85131c06370c592859f0a52088c2ce4e69868e18f4242863b08fe05cc7348d5109c214a47bc861f16793de6701861f16e939a628185071cd2144c3128b009cd330543128b688c970b5c1688e691ef2192c1ef821c8c9719843258b1d15e60f7c6d18aaa8cc314442898af68c9718f431c8c150c96149c2ce859f1b862cdc3308b408c97189460a86390c3e000c5bc862716b2192c5be4f798c7a18ec0b983450a1213842938f6e9eef2bcc7bac61f16053dbe7b78f738c4e18745944f6f9ede2c7c59483a10c2e2c9a7b7c6251ede3dc630f8b589edf0e8430f8b789cd339a458e8b491c0618943138b2f16960e845a14e698a2239a45928c150c4a2d9c5b986390c4e2d543258b769cd314442d28e030a7a139c7348e0915e939a67048e689edb0e745a94e6995e62c0431383a115f1393e5a28b3506ee2a12700c4e909ce2cea6dfc51d0c6a331c74b4c2d85ea30b26d8c6e9047936b60f28d409b3336641ba8379176936665d9837f176d090607c8240973735041b4c6e90485017602e842906d12e5e01685111b5a370a5c8cb9117362e5a6b4c3df1945324e31a80a30d5a1b42620cc4d18820dcc61d4b9b98e60e046464b9197222e6c1bb8c7e97230dcc1bd8b908d9b017c10480050d9a08f2642c0271c01318e28e8d6898bb318c1b98c5c988f32141b98c929847351c1b44c1d98460dcc60e4c0393ae279422e89c097fb300c1b98bfc947f0c5c51f4c2d8cf61942613c2f50cf60cda1d8cd4d1df90ae622f85d9093218c420584a91c461d243a5873119721064322864105720ec437e4bd7846a0caa5e2c2f50cf20cea5cfc2a106552e4e153870897032f7c2ef8dbe8c9716fc3254b7f80aa393a3dcc02b0f7113ce01984f2881b129c20641d980d207625b5c30b16d503f621d80fc91ab063c34148b386160c241838a2e8d1f17845e28bd704122f222f0cc27188e3042238c2eb0c890dbe1b788b708a222ca1b7c45708ba2352069c3f901a503f6038836e81e714c427040ef81de03cc5c080fd173d034e3478d9701a50efe5c68b931731034e06984af031e1a0c2b5868f05ee30b40af40f381e603dc5bf40d38b7e034a0c5c4ab1b61)))) (q (q (ReplayFast.packedGroup 6 0x18e40298a7f04ce2a2c3118a83151e12e47ab84e680a7000402e804b14f6013c28980531516188c541863b0c72185c5468a8f01ee0dd454080fb8a5a10e430540f78c7618dc31c8dc31c06167c5448681055a1e22029c26700b9012e02780fb00960df40298db6809703ec66287590da61a94027805d009603dc1338053144a2cec3118b3281ef18ec31b80f703ea10cc0cf838b161507d67448b4b0c462d0a0cfc43306e20e2c29f8b46809703ec367804f00ba06ec14f82cb08fe05cc2278267033e0d14025850906a20ea427383991d1603d41558265055e348c0ab853303ea0d9c1ed85271696185c5a643678b4e144c0b882d705a218dc31c821f06ce1504104854710da29144fb8a43145a1d4c2fd85d51c7107d631e848508fe2da45a38d510c2e000a0cfc05d04ce03ec66287590da61a94367870f00a6013c31e8637033e0dc41c88b0b165e321429f802d1d262a6c5a383af0a0607d42bd419f833e00b41c1807908d612e40808b18833f18dc31c8b2f1676185c5a08b3d09723a94156868281f7014c027805d01f60e141c1837d033e099c294818d0a922c2459780050a2d15261a2805302e614cc6f380050a820f6c44245418c7a121423f8b731692354430b8b748a6718f4242847f16162c546a88d5a8a5314a42738b088a5300142738b2f0a2f0f6c59c44e78ac6012c16b82cb0a810ea627284e716d23a245a5419f961a001451c40fb80ba18ec31b80f700ba013c07d8517033e1d7435283a900a6017402780fb0a2e1d640028de716722ab41f18e27165d0ea601681011b8d067e7008053000a379c289819f04f214fc29e85290c2e14cc016833d1bba08c4117820300a60014289819f02e2371c35086a50e1e3a4c1d48dd08a6718ec31c8b3d0f122ce2294cb7307be2ad21d4c6370c7217742ec85d70e820ea42a487991c62299c1578a4c8a2f144c0298b0904ce2c5452b852884cf18ec31b80f681f7013c02e851701f6144c2948267162914a631b863909ce188c29e8b0d0b3e3a8c58c42678a1218ec31b82670bd903ee3ae86a50eb201f429480fb152914a62848d611c4e2c2a28bc053000a013c6f383510a2e1d643ae86a5190a14cc2948883110b0f7c5574883809e014c70a85168a6714245518d611c4e2d2228bc053000a0d44284804b009e01740dd80010c7a18ec31b853f0a2e149c5b38e8b078a2d542bd86231da6315c5b945178a7e014c0028de706a2142431e86370a6614a428b80030b663a7a299c3510a663a245b3453f8b4e357228bc61706a218ec31b853307be2ad407bc26718ad013e027805d037600045428afb161e014c29f8b4507b60f745af8ab30a2e001407b86d319ee1a94705453f9c12368c29f8b5e809f01740dd8001150a2bec0298b0f145e2cd4727802d07b62d7c00286d30d4a0f740278ab28a8303d474581fc8a7f0f7c559405d80ba00040e44393800201e41bbc3710725017655b800105960b4416a805d0a7e14842a0829506ee22dc19984fc8f1717e45be44fd93320a944d4437782e613f456a8433116e1c2c5a7405d82e613f456a8885156e017431e863b06a213841bb8b2f005a1e2c1b885450b822d3a3c5c63b0c721e2c305813b0c191e2e57b8b4d1baa1b4c3528dda86ef2bcc01683770f162b0416a82d1052a18e44468cd70a8623142fd888299af22dc582488d84fa22342fc8d6a95832c5c581851d19ae150c5608e0916e9335e2a28cd716fa08242da8b748f172bcc1bb863b05960b4431b86390c16183421182791ad61fbc2a1878b160935ae6da8c6295e72d04554c5c1116d22165548ab700ba00040b98a8509fa2b54540888506a22bca442ca790a3a017c53d82d705a218e416a85210a3e0a54546821f151235cc13e82090da6221438c86a895e72b545408a790c7618e45798a8d0256192c676c43d0c1504ae28e805f0c7618e4305812b0c192bce5408a7904fa37241b885450b822a3a56ac63d0c760d1c7a14ad38c4e18945ab4ad18a1218ec31b85e4959f18945454acd8a4e2a22267c6370c2e133c5934ab7956e2c6c1a88aa9164214fc565c8b716552ade00081c9000229f455b8b1d06ee2bcc5838acb0a3e2b32565cb0715e62b2c566ce0916492b2e56085b516552b0631e86390b3a08046be4ab78c7a18ec0b9834715522c8427e8f429553000429a81c894af1d743528a2494732d0c5998b550a520d42517c371086528961c18e10923f0df41c18b2e8d970dc41c18433165d0e4e2198e4e86bb2d441be8a8280bb0b5416882930002120c0e484130d96142c29f851f0a46113402e88b716f901761ae82d105aa0a4c1c9805d05ae0b4410f863916162bdc5a4827d0412221202ec2d705a2087c31c805d15962bfc13f8429110a295c2c28a5480bb18e46b9827d0da61c6402e8ad3110a08245664885945217e4517439385ae0b4410f82d505262c1c5798acf163a2c94141842907251c2e5a08377151d1b2e0b982d505a20a4c00081c909fa104c31e863b06a213840e48483068e113416a82d105261c2c365891f110a2a345a683771679221631c888504fa0a0c567491f94f22bdc1bb8af48e170d1c16a82d105260dc42a1870b116e2c142418347089a18e45be827d110b22342fc8884916f0b2c16886370c721e2e19886808e172bcc5678b1d0eae2ca2365c483068e) (q (ReplayFast.packedGroup 6 0x13d401b85b70b7a322c644820903ca36c46d64367868e2d0c1c2837109ae134426484db06ce12dc08487bf191a0e2c20388eb02ca3374252883a896f0d1c1a28c6d00f62ffc01b8385002200745e884b718be06fc61e8c871bce1b3c6908e0d0e9e2edc0ee81e5097b042c06183cd191112de1a38c3d068e2f441b3807b17fe0e14103886f096e03e43df44b7853e0d1c0858bb70652078c4528cef10b110ce374823a86cf0d1c29d8367190d109e6638e0c80f70d1c1c281bd190e30f4289807b0212042c5e88427176d01ee03d8347070a06f46438c3d0372317c5a18371065208f43df88a501fe0ce45db838b0796101a11ec3471686169c6468c890716101c1e48cdc80f70d1c1c281bd190e30f40dc8c5f0b3e01ec1a38c870a2608f41a38c3d0b3e0d146368011003a32342dc85bf19163224104854707d6161c0618767176e1d8c3bb423d868e167c62f8c3d190e0ca428981dd191a16e42df8c8b191208242a3823d0eca1b9a03dc10900f62f421e2cc4306ea30e21dfc2f11bd90ea660281e5192d0e161a2834707520e141b884d1099215141a2834707520e142e08b90870b3d741bd8385070231ba1d4c3a9086617041e283be88670d141a38b90878b0d1c1a283c506e60de45c743bf868e0d141df43a9899213441b883a9068a0d1c7af854517310ea626484d106e20d1c2198373075110ce1a2834706e213442648b8b171a0de42a28b8e878f004400e84bb094203021e2cb8b06fe2e521d4c37f0a8a2e521ccc4d7099212ec24f85728727132426d85e487170d241a584b7090d0d8e1a28362870717042a2437780be08243b6800486cf0dc426884c90a890d9624e841712690d8e5998cdc86c318e466e43578b4a24b2120c4c3099a15da0cdc27d0412066a03dc32904810146028807a86ab0d540858bb486ab30e40d78c1b0a2203b408486b5179d0d46275853c80f700ac03d428d84a6179a13bc2eb0aae123c323426b806e0d52133c49f18590996296876083eb2cac3138b6483772d245ba842516a906c61c78b64835b185c5a54145821605520a1c63b0c7214bc146860c800f050c0a28006831b2d9430b8b7a81f718dc31c8ea280072da45a98619000501f631e86370b7a15ca027c4b90c6e18e42e0867e8097247c540837514fd00b63298edd122100a630b8a8a804f03b45aa810915622c3457c85a500ae24b2000c2d705a20b54000804b036206b40148371004e14c42b78351009e01f45428381005a2d4203ec3710ade14c416b82d105aa0e0c1bf802d1505013e1b8856f0a620b5c16882d514fe2cd41c28b33005b088c07e84391d35009e0148027009606c40008a810d962d12014c027009606b40d8802d163a2d14014818d01f500a60fa81bb009e012c0d88027005a2d14585802904ca2d2403e8e0284cb18f431d8d6704ca1efc1f988bc84cb16e45a741f58376009c016804b161606c45a2863d0c7618dc2cf85a70b4a2d1c5a485030ae63a341f683e70f6506ee01680271616040401440fb8c7618dc3128c57169500b6014804b035a06c40b980f30a0e00b407d8101161d03ee0808b070c4a2c52016c04b036206b4014817301e6141c0278531006a347c07b802d16c22d443898db881ef2b4c5938623163d013e07b8027009606b40d88173165e2c6c59a80f30a0e013a07bc027009606b40d881730a120d44079852f163a138c5a240f5938626e42ad895e80fb1d74352807c81e718f431d834701e5013e3128b3a8053009c02581ad0362000431e863b02e62a1453e8a81068e14c401484e0804f009c000804b03622a140d68a7d0c7618dc02786250bca2a2a027c04b036200040138a85035a29f4014c507159d009e1b0804b036200040148377009606c401481ad164201541b0804f06a214bc5b180fb0e361a9c07b8027153e03d43108b5081f7013c1a8850b1bb1013e02581b1005201541b08b35005a013c07bc04b03622c3c0808392809f015434f8d47009e2d8c28c836480bb0b2c16884b906623632027c055009e108c1b14029809600a41a8852f00ba189430f8ad116f10176025802906a214bc0d684cf165100a602e804b035a00a407b837d00aa2e5c2cf88b716f503de31d86371dbd00a602e8b3b16120df4288805506ca1c6c38c86a70eba01ec4908c1500522a6459b8abf04d612f202ec04b035a01743128b1a80bb012c0d6837d0a220154346805c809f18ec31c804e80bb14446e186250b3e2b2a027c52f0c15012e000805d009e012c53c80f715ea0e0c07d866115ee2dfc57c81bb0c6e18e46e1859f1d462c120ddc04b009e000453c80f715ea017407d8af700aa295a07dc1bb15f2099c58080fb0c2e2c0a07dc63b0c7203ea0ddc3470c7a121423f81730c3a2c0c6a88507037503de025805d009e03dc57b834502e6142423f863d090a35445818267033f185c58040f78096013c578800114f203dc57c819f004e00a45498abb078e37040ddc6231601067e0258af1000229e4080804b00ba013c578800114f203dc57c8351037618ec31b835715fa0f143118e8316023b4c62b40f78a120e643bf8def15261cfc57e40538c7618e4794404b80a61d64662800100ba012c53d804f04ce2a2c30b8623151a2a0c07b8279051e09dc53a40f78c7618e4752878915023954544405380020174025804f0c6e) (ReplayFast.packedGroup 6 0xea63388d0a8147389c36180a284a3094416c41918fa2064440443a3800207e21ccccb90c810e2e00082d7059607e21c2c4d109ae160c687859c8707117c1e7437785e60cc21b4c2e31c8d00c61b8803086cf0d9c75781690f4d0d9e2c88ec30fd50d8e247848d11a10d56248848d10650d3e1798d6e84eb340c63e82748697125c1a4c5dd19b50d1617f856b0c9d00c6235803084eb15dc6eb41578602055a12ec4a51cb108fe343854c847b0b8c65f423b8c6e129c66e41b9859a0572063c4d70992004400e87f503721f440a4823b018e15ec5e187d70ab620520dcc7d10fea004400e823b018e06e45d1423b9012059c6c487ea837302743eb414599ba051431b85d9102905161a28b4109e2000416582d5004200440dc887904ea04a411d8371028908ee1a28b4100022bbc01b83a304d506f6305878a828b0d1c5a783450596005c008870b028a021a0dcc00115de0084008825304ba04b456441af86920d2c5bd8486832305943d340d18e9612c204fcd330961022624f863719b901ee1f780578fde00c6044805706e213442648031047e01ea018c03101a20dcc1a2837901122cd41c5809e80af015c0188461112d03461c280d106e2132426881b7037a15142db85bd0b82167c0c8805700620d1c1a28bfd1882311c64a8c1d03ca028c1048db0832303441b884d109920d1c1a285450b8231ca068c0d100220dc400b838500ae021c1a3834502162ecc0848bcd186e03b463784d1002e06445fc8e0d03c61b0c3638cc50dd6379c11d8c1904023bb468c4191868a0d1c5e68c3718de06bc4948c1881a3015c018838506e213241a3801700220dfc04380ed0212042c61f8bd3177203446108207047a30040dc87eb0fba33bc6b88190847b078c21982c281a30d1c5dc8c3f036606bc60081e30fd61f5c1788331059e07da067c3151ab101ee6d4854480af00c411e837900ae01ec1a280cf166a0342067c371019e01ea11ec34500ae0d1c03d8b2f01a30e2c044c03108c6118446c405780ae00441b88017010e0e1202bc07b00620dcc1bf837109a213241a3805706520e0c61f405780ae00c41bf8373068e30c411f8c3e80af0e14085810901da00c41bf837300f60d1c11e823f17722f4c04481b90366300461082c300ae081c068423f837e0e1211ec37f06e60dc426884c9068e0e0c630407b80620e1403d81bf013f0d1404f407b80620d1c1a2807b0652310204fc09f06e60de4640409f868e0d14639837f191d01ee1a3834518b9016625084ba806308f41c28031037a301c03d834f00be08fc11e809f068a31fc65080a300b21b0c5ee8cc5000a35a21a7c23d070a00c40db8c2a847f0e1401881bf036e01ec6198c1100be08fc3618cc51a8e37346b982791896304428e805f09a2136c3548610847f0d141c28031187206f45f98037013e311427681bf186608f426484db1d2e0604358818303ba2ea4624825302163b146eb85ec847b00c41b880cf89a213241c140a383ca3a5a02cc1e51b7d00c604f807b070a0d141b180310b3e016463a8bd5192e13b41b485b91932310c28a85470416392411e83670ece30941a78d21035e36b4602405980620d8c04f807b068a0dd45e78c77187201641a2807b06ea0e14018851106c62f3c04f8c7709ca028c5fd80cf047e306c0d98c5b0d8e05fc129825b1dfe31ea11fc59f068a30e41038635047e1b42067c07b06ea0d141c2803106c62f3c04f8c7701462fec0f283c4814714440d78c39183618d436880598ed2392463c85b918fd00c61c28371002e00440438363013e01ec1c2834501da042c1e2835518ea2f5464b8bbb00b200c40f383b30112033c051435580f60e141a3834506ea366463b835503ce169c0fd885886cf325c2a3823d0b0e30943b381af0ec60ea42ae436380220dc400b8da7070908f628a8376813f0e141b8809f02160f3411e409f86c6027c2de85bf1935027e1a4809f07920d2c24384d7099218dc16582d7000207dc2ba4363813e0f2403d837506c5027e03d8385068e0d141b380ed0212027c2de85b30b7e0f1464d83751b320d5463c8bcf17f60164044820b1c1a034635980d086cf0dc411ec23d06ce16fc1b4cc9b00f60dd41a28c7e86cf135c26485730c6e0e6211ec4c90b7a01f41cc409f847a135c26485730aee31f417f836703ee0b3c04f8c0686cf0e1403d802100220d140de8185024e0d9c1ba835486cf2eec5f581490fa108f626b84c90aee15cc17f817b03ee0b3c75d409f89ae13242b9863709be0084008864d1de501ee1c28347004200441a28c6d00f6307c0d781b7187a2ffc643803706d21b1c356823d01da04240858bd1176e02240f1809f028e05240948be8847b0e141a3807b183e30f40d78bff036e321c1b38b4306e208f42138c8903ca21640fd83cb080e0e2c1e343cb868e2d0c1e5442786e20d1c1c2807b183e30f40db8c8706ce08f43df8b4307320f3407f8bb68733101c1c5839886d30d1c1a28c6d09ea00dc008801d1c1a1d3c6d68bb703ba12f21b3c347070a01ec60f81b318be30f40d78bff036e321c0088371002e167c04380ed02162edc19481e306d2383203dc347070a0dc400b801100f62ffc1b38c5f037e30f46438513010e04240858bd1176e109c31a436786ce0d1c03d8c3d053e0d1c5ff8193068a31b40e183290b3e))) (q (ReplayFast.packedGroup 6 0x3f60288b4f009a0a2c58c801106fa14440008aef0a6a18ec07e8351031a16942d38b771d522dc207ec37d00022bbc02a820d154e00ac288875b0eb21d746908d470d4a1d3c747807903ba079421180ed16e2004c1e68f0880fb2df402680fd036601445a78b0500c600045778b19027a01f45a08069154e38bc161407d8a6a01f209ec051169e14d41ba807d168103f65be8051169e000457782d705960b4416a848315ae113421480fd160a0a743ab828306ea2d041ce8b1903f22dc40f28a1681fb06cc026407d87420632028c2d102ba01447098b5a80db0f740af40698216390a028c06d168201445be804d0c3a2d94034838100e706fc5474069802201445be861d16ca148c31e863b00e6138403483e916320f6c1fa807d16ee22ec2d18b7080e713e430c8b7a80db0144036852300e5035630e8b7c80e701cc5be406d80a22df403680738c3a2d92036c0110c7a18ec27d835b07d634aa034c8b1117101466fb8034809b0134595805108262df430d823b16f5014659586370c722d94312838f0f2a2dea026c06900a22d3c2b7804d16ca07d41c7843916b50136034817500a22d3c0798531009a2cac0008aef01aa2a3c01582d105aa13e427d8b7b16821ac4364871102d62d6c1ca80fd052d0146008806902ea0354595800115de18f416b863b05960b540288b650a4a138427c84fb09ee3d645bd870b16e22c640fc825b03ca2832028cb2b00022bbc06a8a8f00560df4275806d15ae01443508d210336060a036c06905220e3a034c2791656000457780d5151e00ac168863905aa2c1414a82931bee2d3c6e686cf0da6348435286b10f722dec5ad819b087a060c6f484eb16c90136595800115de0354547802b05a218e416a804d04f201a40368b05052604f40388b4f1b9a1b3c69086b116f637a40cd822116c901b60d1804c80d30b4416a829500de0a5a026cb2b01aa2a3c31e863b09060134039806f169e2b5c0348b7d089a09fc2148a4f034a1c2c1be8d6d09f62d92034c63b0c723c9a026c04d16fa01a40298b4e80d32c1459580d5151e147403686d308f22b5c0348ab90ed62c62036cb050a3a01345be8b2b00022bbc06a8a8f005618ec31c86a50f722d6c0368b7b0d621b0c662821108f22b5c034843d15721854109852716ed01b631b86390f290136582804d1656000457780d5151e00ac13e8d730d9e34843588b7b00da01c45a781811b9101b6595800115de0354547802b160a01346b986cf1a421ac45bd86d30d4a2b5c028818100da2d3a0c0ccc90e1501b6168806d02c1035659582d705a20b542418b1901aa0184032806700c62ae410e8b05169e2b5c149820704f606ac5be844d085228a206ac0d5030206c40db863b05a218e416a829505261484676423b8c7618dc11d41b1830218ec31b81b1047713e42f241b188262df4595861b16f50606595818103370004577863704a6096c2f48b7a83032d9406a81b105362d3c288800115de13ac58c863703020e845a0803706ea060c3648d210e221d6c1a9853d182a0ebc2cf8dbb16e106065b28b2b0c4a2dea06ac0d5160a06dc0fa8b5a81ab2d6c595819b15ae08ec5a7875101aa1b3c690818084770b4416a81930526014c0c980010906112469681c283372d6c595819b1bee0b220cdcb2b16322d6c0cd86cf1a42064c16582d106660b5c5a782d304762ddc10f820903020ca4518418180022bbc1bc837316ca2d041cd839d154e06045b841ab800218ec31c8f0d03550b4e5ad8b2b059318845be423b8a4e04ac293837906e62d942e48b408337066c5a7851d00be18d40028ab907be2dda0cdcdf716fa146c0cd863516ee0f8c55c41fd807634fa0d7c5270255044e0898117058a054a0a2c0111cfa39e2063c01103fa07e40458d1c81130c64335407b85a60b241364031802202b46d7401d8e661c9a008c011035e2022008c01d00223da200ec01d101202241fc84c9003a202403d84db0bca00c203dc07b002212d41b08680806301ec2598144803b12bc01883f30fdd004664f8010802f08c41888c088023007400b8011035e202406384d7099202f418b880f0fea343c3ee823b02ba15cc40a83930aaa0f2476487fb05720e0c21e88008793005c40781af018e206c33f858519550d9e2558d34868f0c5467940579796304c1098c54804302c40fb4017802e06bc73783f108d2015a00bc1af10120d9c1a38021002e0c5c0ae813f07e211ac7b24363813e1cda0c8c6711a6d004664f8011003b06bc0c84011847606bc018801107e21fba008c1af00223d5433f83611aca129400e8362878b123c1d9c74308b22fb21d1c5591c7d0076008801d020e030a0d7c07b097206ba1c2c2d7074506be03d84b3011206ba1b7ccf10db506be26484db0bca0512063c0c710120fd41c24145828a06ba1b1cd931bc10d5618b8ebc818f0e141b380c706aa22b41fc81690f910d5625580c7078a0e142dc85b306aa0d9c2bf834706c639bc1b7865f0f3e1cac258844f1ec90dbe185830f11010d8e25580c7078a0e142dc85b306aa0d8c25883b302d21edc201836e8767116444d4363870a15fc3a48cb707650d561b18dd706a9031e1c285b9078a12bc010801107920b1417a80c687930e142dc8d86818f0bcc6ba80c6878f13a401b862e878b0fac1c243b38cbe0c2c188859510c9) (q (ReplayFast.packedGroup 6 0x12e42cf85b91b1a01dc19286cd15d101f6165838500fa16fc07d805a8147120c0f28079009f03ec25c85bf08d2013c226806300d101e67b6805a80ef0dd41bc804d00a6012c03386610a76185c03980fb097216e46c683250d9a2dcc07a8b3880e71214165847f0906016c5ab803f0a0a37cc1ac877f02a62b0c1d78ec10066324c07f81491562042448c406795ee0dd457a80f5033d00be029804b0006013400082d705960b44017805500ee019c56c815d02be018c084806903ee01cc549407780020b5c16582d115c205740af8063021201a40fb8a9b00e7078c726406780be17c4025866100a6013400086390906019c2fd85fd18c629ac38d8719088a1b543ae80fb000a167c2dc835115d1019e2f8804d00960b2c168847f0c6e18e416a81a51ad60a742fc806300d20ab40aa8d8d0d02296c2028cd0805f00040178a7914ee2a3454084eb02563a44566402f8002019c039802f09d613a42728adf073a2b9a039c0010c760b4456c815d00c60a3c0348d8115262fc457f402f8002121423f8483005e37f40958e910a4e2ba2017c63b05a200bc0ae8063051e01a46c08a9b17e22d22017c2d102563a44293815d02be018c03c8aa31c5e00ba033c00105a22c0c5768b4d00be13ac0af8c2907be2dd2025c053009a050c0d9806f00962a340148143151a000453b82d102ba057c1458077151216945f88a7300ce01cc6e98a7e80cf000416b82cb0c7207e4051816a8097013403781b30286012c033406f82860b5c16884830ade088c686828b055a112425c8d8c80cf01340a18067074a120c22289bc80cf0b2c23f82d102ba0a2c03784231a4e054c0af807700a6040402680030366050c00082d70c6e18e4033867f08d216fc0fc8909020e2a740278dcb1439019e31b8639097206ec2d2806707ee19f449c40678d021014498404b86fa012c5a680f5035900a602580f50051014e001804d00a62bc406a8143162e143c07e82d705a2019c07d84b90b3e363409e837d1616088c1568d0c827b0b440ae83510eb211a46a3842308763a3c5854067962e187458640538002064c0e280fd027a05bc033805308d62c32029c63706f20dfc30e862316162c2458b8b1500a60aa46cd406789720fdc586837906fe2c2c58480671ca105be31b86391cce363209ec2cb05a211fc31b815f00c204240348087152a055401d803f19a22af458481491d3227ec58a82af0bd103f60008ada81eb18ec31b8ed081ab06cc53d40a3800229dc0f28a86809f0004051804f15cd028e0f281e3154101f600082d7059607dc6e9838480f300e435740739512000453b803709d218f431b850d1c060f1c3ad83af0e1e34841358e97030607742bd84ff0bba2a2a02ac001038901462d384ed006e079420a404f83ce2a42001c2d100da0134027800105ae013402882cb0c7218dc31e805503f206fc31d85c10cfe1a041f482af1e7a34bc32580f50005015627b85bb0aea15cc1e681f680a3104c01ac28f0069013602a8b6500a22d3c026848301aa01cc0a1841300fa2c14147851d00f2111a039c0d500aa2d940288b4f009a120c5be851900e606d42228b0500f301445a7805f00f201545b2804d00022bbc0df8a8f0e162c6401584fb073e1dfc5648aa703c6028c61186c281470004577863b0c6e13cc0be828d16f501ce03c805516ca01445a7804d01460dec03940d580aa2d940288b4f084601f45be84250147119c5ad407d8c7618e4290860a80f301545b2804d00fa00440288b4f00aa2d9403c863d0c7618e406a8b770a3e2c6405184e11182108c31d86390379028e0008aef09f613dc5a080a316e103560288b4f1c122c6203cc05516ca01445a7804d00f22ddc06a871b0daa06d4582805f000a2c6206acc6300fb06d4582407980aa2d940288b4f009a147c31e8639036a2c1428e805f18c61c6c36a819d040216dc2ce405580aa2d6c06a804d02862c140288b4f00f22ddc02a8b5b06f2000457784eb00f901e60288b4f00aa2d6c31d8639090601e45828d1b00aa03545ad407981aa0de40d7405580a22d3c0008aef09d614d402682d70c760b2c31b863900aa050c5828079151e03f41ba8b4107420e745bd8b1916e207e42d381e5027a1e2413c8dcd0d9e34840bf85db0bba288209ec00115de2c645b881e505ae0b2c0fc8b0505a22ddc10f85c30412282207ec04d00aa050c582800115de13ac0288b4f0256149c5bb807d9d222c6203cc04d00aa050c5828051169e14440008aef05a218e4015837d0256130c2938b7700f23a3c2118ea10c1d01e60008aef0c7a18dc38b87191a421d743a7835103ba167c2d0857516e101560288b4f0a220004577863709062df403e8a8f005601541be80fd15ae1134214875514d21c5c38d87191a421a9c3ae8b191c1a1d3c03c861706a2077c79b40fd80a22d3c03e8a8f06fa0004577802b16fa14442758535067e05bc31b863901fa2c140c6818104f204f46e68d6b16e21b3c36a85f90bea34842608a6d0aa61d3a0c0c051169e0df40008aef005614442758639030206942fe819b1d1e35246a041a59ad617e4529419b83ba14d40c6837d00022bbc015851109d60cfc0b786370bfa17dc74787170e3234843a9875d0306154c1a8825316e2167c11241818c6e18e453685fb14a105ae50f85fb142904f631d86371a79) (ReplayFast.packedGroup 6 0x2cec28983c6821702fc165833701fe32d426580bf0c6e136433e857502160fa40de4183831a2c52085c4cb09ba18dc2f3818d16d103fe65a84cb09ba02fc31b85e709b2216c0c98b7b01fe19f42ba885716d215541f4884e81ff32d426584dd017e18dc2f3819310b618e442f8b7b0002211c429867f091e12ac2a187431e921e1c1568cb70d7e212207cc1bd10b6215c2aa884e817f06dc26584dd01f203fc3e98ceb05de0bcc2f3800f02e6006c0c68183021602fa0dec1bd11ea156446641bd8ab6155c4654183830607a40f38bf683072e940f28bae81ff03e407f81bd05de132c26e85e7031a05cc62c8183181906f607f8336830707943e940ff82ee05e416c832f0ce503e607c8c9f0f4503e667582f3001e006c07680bf01f203fc0c18baa81ff136426580fe81f333ac17782f3037a003c00d80ed017e136426580f901ff15d41f58ee881f303e407f8ba107be05d407f8ba702ee087c5de820910d2059441041bd801e006c07680bf099613742f381d903ea077c07f8bbf07ea06f20fac4d909960fd42ba41df83b2132c26e85e7001e006c07680bf1756313c0de81930136025c1fe882e83b3132c26e85e7001e006c07680bf09b2167c2ba81d91756313c0c98097104a176c41e41d989b2132c2cf857509ba179c07f823703262efa0dfc17702f20bc416c41bd90fa176c47a41bb862e06de17a8cea836b1f7c09087cc83670bc4007817702e6006c2b68f6083431e3c3c986dd0d36068415e832a83631f9c0d7c1630f9906b643988a11e9622420d5c1311e81069626c84cb017a0bf42b98f60833f08cc11c8856833b1f7c15087e6833718dc1808cea83331a1c6834193908e176c42d418d8fbe176c4084189861233520c1c7cd012e1f4a0c0c55f0cd20b141678d0708fa153a0bfc05d0cc905f6302866282df164c335416b862e309a0a4c0dd02b5050e18f80db02b104f618f8010826f0b745c9412f844e353a095cd051c4500d601a866682130bcc250838d020e054a017c6050c0200ba083c25501ca365a07ec3170e8d03ee1ef80c881ef19d418c86668023057c008815c81eb127c33380350cd103ce2ed82a7076103960458041002103560af82c502a9029e24f830102a60e3473e815f02ba022c00840358a4e341c2a580348147041c6c74045808a3a541af85050ca90046008821a80fb004451f407980223d8a03bc0111d6101ce0088ee480df004409b406d80223c72034c0110b2d019e0088eda80cb004478a406380223bd2030c0111aa5017e00880e480bb0044755405b8022158202ac0110819014e008858a80a3004473c404f802239ca026c0111ce1012e00880a6807f00440ec4037802235da01ac011025d00be00884e080470044011402799a226a2001cf3f1d690006026800300ba0002002c40b092a2e02000c027000618f401a81750002062407b82650095000601f803502ea009c00180051666012c07980010eb62c3470183db16a900060008ae3006e13ac6908e97030600bc27f8b5303ca2c32002c035004e000c002804b8c7618e42418d1b031100160138003000200143138adc800b00d401f80270006013431e863900962c1c002804f00a2167c2d2852b164901465838b1b00a616e4592850d0b7e014459140538c7a18e42958a3b164a082c2868bf1155638cc54b404f85ae0b4411140058a6a0012025c627004d00fe0018027006a00fc2e980f6807f05d401f8b1f072e2c9c1bf80f30a0a2c6a01fc62702ea00045718b5709d600fc02d8b3301e60f6c01b83dd09fe2d545588b530a1a16842a3804b0ece34846d68b0c809738b4586403f802205d431e863b0a0a13842978188806b000c00080270a6a070a017cb1f04b62d5a015c02b005e283c2aa8a10805f156c2ab8a468057292450985591495009e02680031552009a014c4f70b7615d2013c003004e00a400082d5059609b45878b2105a20cc419489868053001400081c305a200ec0328199010d009e0008ae5164200147a481c300ca094c12c8ac500760b2c168847f02ba043c2f7808700620552002c0010395000e0268003004e00a45a2802b150a2c3c386810900c200045728069010e06cc54f803f15f6078c59a805f1d2e1b0c662800507be2d7a015cb0f00022b94015802f02862d8c0378b45006a2d4407d84b90b3e16fc6c6810116ba0c940f284ef173500d60008ae5005604042be402f80ea0152013c0030002012c01380750389009e013802985a201b2013c04d00a600bc03e804b00020b5c1688029009e0de4033821f004e2a345818aed16b22dd4051805f041212e42d28357140e05a43664027809a00a40178053009601f4027837900ce000c31c80350c1e01cc21e835d00b601dc01380631ca101ce24183a5088d019e31d8639090616e407d8b590f1235ec707404f8c7618e42418b4d009e16e43c48e0f01f635ea027c07315ee0b5c168821f169208244ab4029809a014c017807d0096198400082d705a218e40148067009e2b84275807300f216e42df821f16922d1c2a38209141621142fd85f31bf501e607d861d168501ce0008ae10c6e07940f18b47153616fc765404f8be2014c026848306f201cc027807780022b8c0f2807880e70de402680530096019c03e8661000201dc571861700e501de02680530096019c03e800101f6))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac72e82131a7616c408284d309ba1834093812983b22272093c1751dce1f642f08bd917aa185c5ed40ff8b7a0306132819a8053132c01480eb09ba069406082af0bce077400080ff0217063462c40ff899613742f38029065a060c10440c180520bc47b0817502e63c6a00fc0ff003e030407580290f5e09a42028242803f03fc0bb8173021606c4014822505e206cc0ee81f91e720ebc1e88129055e06d41b884cb09ba179c007801f024e05cc0ce818d17c233ec5f3412981fe042c0d8802905e235fa085c17502e6042c0148225062e06fc1788d89071609bc6cb85bb04c1042e3f380ff821603ac13681ad01fe037c757831b1cde1f4c3ec8227025103fe0d68eaf035a037c19280eb09b2134c26e860d03ca101407f859d0fb2205c405820d1e4506b60d7832504b606b213cc18f1d6d09d611980008487099475d422582ee05cc6f18028844720443e9855b0fe1087e17c8d028417073c79640b38166129406e80d484130bf46754179891e2fb45ef4129902e1ff4269817509ba05e430581290e110816153823c819f0c7c0674201891e176c6a68742827f0c047b34009801a002409f41a581d606920f4c4ab1b79079e090834a83c308ac0f341818cda0602053c19b014d05be190816e832f07a40f0417182e2065a0fbcdff0ba107c6319828083d7004c784407985f201e20f3c2eb03d5078e18681f080c705e403141bb85ea0c6401ac671006a06420a5c66d067503d633780f480031f4c00080eb8412082a000c14b01d600020d6c10b0f5d03ae07587d882db078c3f340eb82ee3452000c14b0fa606940b6826f01d61f640d2800082db069417880eb81d6042c430414b8fa605d40bb8173037607dc100802102da087c45088290282082c13788a705b60bdc318849d03ce088c0fd8095016a22440d685550f0e1e446178c0b0d32080c102814b04ae1bea111c20b114e05cc0bb80211052228426c84cb0aa215cc49a8787196e0ffc44e8eaf06ce22aa10fc20b021505b60b981770fa6080401081bb02da09a2104c2ff044905b63e9820102e605dc01080af021612bc2cf87d3040203b412186ed0d8205b2100c1bb0fce06ec10083f503c507de0dd81f70402087c11682090f52059c3dd80af0215087e0dd81f7040206c4104c2fd0b7e3d820d8c1b10f5d080610082231142087c3d741f783ee082c104826e841705dc0bc8265019d07de0fb8209858a3aea0fbc17302ee00840dd84d302ea13747b081f7033e08942a885bb04ea0c1418d810b105222ac453887f0c1a24d42fd8787196e196c104820b01ba2f1a13ac17502e6057c130c105038906ee1788f6103760c5c2df833683770bc47b0855104f606ec13781a504f209d449a8787196e09fc6d2826084ff08c440542618f7a09843e2427b82ee05e431c831905b109e60d987c1046223d213ac7a9036608c441b4223845a08bc3de40cf8c6e3d42000c20102ea003c0bb8173068e088c17880cf071600040fb8d7906e20ebc1e883e302ea05cc13a8d7d15b233ec57a427595c233ec597402185fa0082137c4d9099605dc0b981f71d3a3d82136c2df05c22072132c2650376096c191826c84d7129c32a84cb09ba09aa136c3f70d0d099616282650376096c1fb826884d73c942f5426983ca1f9a0dfc1bf0051099612d84d9099609d2130ce310f59096e06087a283bf15443438dd6818306ec3f380c103bd09662fd8ef084770a841228260844b15ac7b04223862a06fa110c4ab002d087e11c823110c10306076801b093e0304180821f015e19dc19d8ec6843f03b410dc3ef0369084e13482b08423026c68840c1818206c40bb817305ea07dc01441bb8c6e06ea02bc5fb00ad0306076800f00360fa406041e7821621ca094c29f0529042e109810b0996003c00f84dd02e604a4771410b83ce084c19284cb001e007c26e85e7024e0c0c10d810b031a0674563831b19d5079e0f383250422087c737810a843f084c17b8a6e8423204410987cd0422086e265800f003e13742f38127031a086a109c29f03ce1f3419284cb001e007c26e81631cde20443f187a3093a0c1c26a87d9056204a42f287f7042617643e982270479079e0f387cd02c63abc3d1421b833a2f92109c17902e637aa108c49d05c205dc0bc817305ee09bc13685d3023619143c88699170a07da0f3c7cd03ce1374269860b02ea05e4108829f06360a52108c811102e1ff418582e102ee05cc3848ca70f3232e449a8ccb0aa2058c0c687a3196613543e98207844e1f620f3c1e7054a1f8a0f3c20711f2239c44585fd03ce2372103c30b040e329c3fe420d8bf61f8a103c7cd0f3232e40b1820701ba1f045b787b4840f005400f813f02b507d62f8836a83cf12542ec8455076107963e681671009078e3d181df82d220120ecc853044e21a206fc17502ee0c7c06f41bd8956197a0dbc633039e161414041b589a6132c0ba800f002a05cc04385450389067e31c832319d506760da87f682af129c0ab41938326067c3d582350f79064e3d788a1046e212a085c19d0fc503fe07f884310c208d443540ff81fe212c117885681ff089c11588a0817f07943234029862e132c26e80bf0c7218dc1658cb50bce03fc08583370cfe167c0c6800106e218dc26c817502e62bac5808b1503c607945528b691dd200a41d783d116c2) (q (ReplayFast.packedGroup 6 0x114c24a8174831b05b40b98071092e06320b9c13d0cea19ec038801d07de23a446188fb108206fc2298b6f02e604020cfc079107d063622a817582ea0afc0c64183906a06ec472417399721c72038c071112a05cc46f81779a720f7c6cb417382ee067c0c1801d04aa01e4098883502e634043cd8d0f1e16208a0cfc0711129060e00e84ad00f220d20bbc071112a05dc0a082550262060c24e816b1025064e0988254830718cc1a18341095a1cf40b94177803a234a0bac63306860cfc1a084ad0bf2381a083c633095a041a00ec13d193e00743d24101867a0cfc0cf401d82ea1fcc3fc813d0202113c19e8343003a124c0c187350836046c38a81a502ee064a0d2c127107d060e09e833d06821ca41db809501320f0c3e7401d892604f4080844f067a0d0c1a08d9f04ce15442e9801c82eb1fe4080844f030605d40c1819310261cd4390813d0202113c1f78bc5067a0cfc3f6819f1019064e24b813d0202113c19e83430832174c1338812830705b43e74127867a0d0c093416d80f204f603887e88203040403c8071036a0fd403883e911260fbc44781011146343c4318231027a22a472e811b0326225209ec0711a1e218c250849903061e5c09e82db109a21d41c681531e3202a4091803f00c104f61748182820301c43f483e9036604041fa880d102604f43f94101834a0fa40b683ef105a20c41fa8839020215442aa8d9f107d040629d833d067e0d041da87270e4a1c7c3b8838902023caa0dfc67d0cea23da0ddc46102e906d61fb87b08367127c33d84ba82db122425d807102da19ec415849b112505b60b6883f0936233a083c343067e041a0d8c3ef08cd064e29d833d067e11841c3871d0e3e1cc43b98113032616ba038c07107d21fca0d7c03f02b502fe17e8d170152054c05b80be835b0cf41a18bdf0bbe355a038c07107ea20320c9c5510ba604fa00ec3b5003a1062038c193035a0fbc038882d01f621046878823045e161429d85ad0ede32dc7188f05104e39bc41a40fb81f63592038c193014e0c8c40c819319f20254053831f093e0ebc1f78071035e08bc1fb8e7d1cba33e41808637067a0cfc7878f6b006a3b5c0308db3075a121c21f8045186d06be19e8867035e2112038c193014e0c7c1d787db19f202a4053831b064639f472e849f07de1f9419e833f0362048c0348f0300c204e4038860f0bf631c20d8c585045e0a94718879d0f421a5c34d85ad1d7e14ec16e88768327064c0d6883f036606c424988da8367064c0d6883f09421c8c3968cb70dc206cc42e855905be06d406a8d0f01ba21c410887c2836b217404a8e211a1e21c20d9c4a105fa345c0548153016e02fc008887106460c6c47d8e31111106c619e8341076a0edc2ac80951a2e21720d7c559046a0ee479587010ef103ee33780fa835b058c0d2c3f70f49067e29d8386833b0fbc3f6419b89420bf468b80c702a5064e1718499030506361a1833f0bf2329c2568f3483070cf41a08555082e391a083c1070e7610b20bfc8c71c3221420bbc49d067a0d0c2ec841882eb127419e834316de17646ab413d867a0d0409e417386860cfc2fc843082db127424c8830828b155449a413d8aaa0d92094c33d0686176424a8d571d69049e2ec84950831044e20f846f0841042e0ea82c7049a07e46748043002904262b5866d1bad041e1a083430d150416237846d0bf210aa07fc2a50546261a07ec06502b903e616f8bd681eb123c5c3873681d7044c24340e585e603f201ac3011eb5000618c82f50946000401a40df800206ea063c00101c90306000817e805f000401740bf800204f2008c0010021021600080f480fb0004083407980020422039c001028901be00080c680630004018406d800201f2034c00100f1019e000807280cb00040374061800201b202fc00100d10176000806680b70004032405780023bca02ac00100c1014e000805e80a3000402e404f8002016a026c00100a9012e0008052807f000402840298002013a011c00100990086000804a803f000401f40158002008a007c163127d000600f800f002a015c0108eaf0052037c0008207095e1a0c00088a71dda0bac24788ab09a613740b9860d10fe1cdc2fd8799181e32e405f402180ae0054007801f02ee05cc01084d90996021406082f91a0615ec1118c528183132c26e85e7021502162578029099613743418689033e021417c85e7031a17047a482b11cde11a46e58c4880af0054257801f005205b200dc3111985005600f8029002a006c44e805704ea1eea02bc17702e6008406f81288037007c00d802900ad02160ba81730a863a0202bc00101be03fa00dc01f00520fd40d28192802b20141fa801f001e00a40d280150d023abc10d4015899613642ba8c5301f20ffc1fd81b4801f007c0148175001e00540b980eb03360c0467c80c106460c6c18f801b1bae09ac33b81c30382150c2da808708d60414042812900ad02160148085000203fe10387e6810b1f6477381750305006e00f80c103360c7c18d83231cba33e4075802902ea003c0b9801b0ad2030c20280ff1e9207141098085020a34ec2d8846b024e015c77387d9030717845e4405789a61374306817510d223c402b8886824f03ac00d801f19f2003c0608569018605cc0ba819b06360c7c2028323005203fc0e280851e92) (ReplayFast.packedGroup 6 0x240c48685fb08be2daa08cce6f120a091417e85df17de046c0a9814f08f602a405b8055007e06e408c41d38bba1df20e8c11d02d239bc4cb81d31aca07444db41d39cde265c0e889b706460404262811f136a12bc4c380ff044a08020e8c4ab0e6e064e3cf872b1c4626b20b8c1731e32018402a8139007e00dc0fc411f82e6064a08ecd0f1cde077476e82f11b2e0c5c0658dff02ba32d41988131026a0a7c08e81650f9624fc4a18941061a091412e8955077e06ec4a889530462123c3a185db05d21e1c3c6878f17de1b8c37986f10d2a1a5c2c08289050a097c29b85f704ca18a401985390e9e1a44111411d91fa0bc4481890512020914186825d122e06ec48a811d077e244a08ec24519ea047408f8631061a0b9c0a08ce50f0e1e3c37986fb0d2e0a2414281cd03a2074c10782030bee01bc0b885510a7216a212ec5fb1b0a1cda109c585045e084c75f41118afe09c200cc019022232a205dc1f5094e02bc31b83171c3e39f402bcd8b00ad02be487825d03ea02ec0578cf907d200d47b58f0f1ac6056a057c90f015e09764d78163129902be0fa80bb05fe243c0808041015e09a412e89df12f6267c4f185851c621e7434b85ad0a760fbc4de4269863e029a133c0b7002902ee05d890e83df026c2ac81ee840b09cc2328c4c817708144ee400d81760032132c5f10c3a3a9c764426194e217ec52a425d84ba28cc11c8a3c84bb08b41188a5e84b733c4718424d9b421e0a121c555044108962f8818c84270adc00d41f593c20794487821103ea0fa44e441f58932058c4a681f512ca0bf400e804112f6084c4cf822d054a08f42ec89d283eb1e5c0fa40bf8c76305a00ec4a1017d001e00e800682e300740b84223803a130210dc0cb1c75084e184830713ea28a417e80408423343c0f283f503ca26bc4ef83e912f6243c4e48d970196081c104857f1a72278a106c555077508262c282078aaa08c466685ab056e0acc66041e593ba0794487820582d226ba0fcc3ad1e3d07d6687897a83cb277468789e1062e243c0f2897b1dd6277c11889d304e611942ec8cb50bd231220f2c9e113c612ac24781e5131a1d0c3c8872b04e612c20f2c4ab13a6388c3a48cb70d7e248c4cf41d99bfe01720e0c5db040903f638a84a10c7234e407b83d70b96121a020c4a1071a054c020831b0c2603f20dfc7450be23be20ddc319075106d6027810a835b0c4c1a741a59706067e6788736810b0bfc042400d8946339c1d58571090e171c1e985051a4a003420840e5862e18dc072803502bd05d6171822f1999007600e819f02ce1fa40d2801d033e059418b81751d761f1a0bac175033e0d0c1a0801d1cee1e6439b87e51cde1ffa0bac01d033e124422c8174834b3abc00e819f02ca1e920c0c5890301007600e819e833b00fc0b0416d99be08ea089c0ab01720052024c4f909ee04fa00ec049003904160fa865c8093117c3fc401d82261f3c082819f034a1ffc00e87a5095605a43f483171b2e37fc0ae87f9026a05b43f0805d0fe60ef40ce401d803a01243ea813d85fa3142024c01d04ba1fcc25583bc803b12ac32b8633193e007402487f902da1f840b980d702b6057c09c803f059e00c4725401d82361fe431f801d067a04f43418b3e834b1f3c0d2817f102506964098105033e1f3c0d287e9035a05a472f87a4835b12ac319801d067a0d0c19f83410fe6123425887490e961bf439283b50aa204fc6e08b31165a0e4423541a59cba1f3a0cfc01d100d04f61a18341092a0a6419e8343092a106a082c1130f9e041409e881282ff365c18b8cf91cba031c0ae413d827a1f3a094c4a701ba056c06a8e7d014a00fa093c4a701bd041600e810511c223a4247812911320c646ff88d3024e17640d6873310f61e3402e8d4b02fe231c2aa83bf11c504a609488d2820b2064082819f02da1fe20cfc7f9091e049c2ec87330f1a11c46b28dc5026a1f840cec7d503273c6402a418d8cce19ac2c88688820b0074479818d020905be0b78688831b00740c68eeb11d9063600e818d092a235a0c6c01d11ae007409385d90e661e34238864110aa155405e88c883071b6c11389f082e7103c09a81231c39041608288d681b3056c06bc0d901ae00520b6c4950359044e00e88070226122c3fc413d82022062089c17510323714098801d100e12a41a1833f085a34043a684b0820f036473640458602129c0228157009237041af8501027d041600e8129113d04066e28cf91cba031c6b2401d803a20640bb813c80e30f7c69c401d827a01c400e81010282125c0ce84530326041a080c3e9020204f4089816d020a01e4418410582020074256813d02e61c8c39c8079027a01c41f78343067e20b4229810482e705cc09e833d06820ed41db85510ab602541e1881f05e239047a7416d833e04f2089c01d02e6127c089844f0975044e09e82670ba612b4038833d06860cfc20c872f0e7204160c9842c8203007409e8071067a0cfc2448493092a04041f48831119e387c133811b0ba6044c3978739020904060388495092605cc1f78453117e20b472d88ae803b0074080816d106904060388497003a0fbc45a813d067a0d0c23081bb11ca099c2e984190e6a1c8408083f511c505ce09e8071003a0fbc33d816d02e6060c45a417382da05cc09e867b00e20fbc0c6882d107e))) (q (ReplayFast.packedGroup 6 0x64618c815d026a365c31c82f50ce2373c0c88667043218041284237891a0bac2ad86470f2e1e3c47e86dd013a38847758236844b073c1158648841f092c36f8e20820b083c08289d0841f041401c81bf008e39bc485899b12c205944a4817f139e271c17581a4831f339465a8988820b063c4c1818f007212ac0df80471cde365c4b8890112ae0c3c0b2893f05e605fc76a898108f61b6c1de8787089e089465b8104841701b44bc418f831e00e4107817f1b2e032c12f89ef193e011c105425f82fe327c023825906ce1e7437281a711fe08244b5425993d6244c3cb8968849f01b44ed424b891a1cac3808e36841f00e4107818f095606fc02381b9074608de4a8816512250846711894a841f25540b28c9f122d063e01c8355031e06fc02389811306255c25583bd07e20892106cd43120107f64a081651205063e01c8355031d070e4aa8165122d06e647f81651279063e01c81c31cde327c0c7896d03fa27ba0c7c48d031e26944ec845f01a9063e246818f0f2e256c0dc80d4841725b40fec797122d07be4a981651229063e482818f11fd0726255809f0cb1070e02381bf993e00e20dcc45f12c506d62aa855912d506be23189ba835308dc0f740878932083201ec08701da00f20d3c22b0415068631f821081cb327c072419f861a09620cbc631032d067616f81a0805f0c241838a26804719b40c082fb0306008c23d864f0aca00a4017824a831f067c36d418385f6008c32840e98afe03a2094c93f130205144bf410d85f6178c32740e98ab204a201dc5590ee900e60c18e6f007205a401d80e91216123473789050202245c04980d48077037475d8149058a0b3c09a81390062392c0a7803f007604320c1c03902ce3b7475789551292123473789431b2a0352097c2df025d03a60238901120a23fc4858915054a0366171818281af1a6c75f40ad82e6036405680a501ae06ba06cc17302ae036401f80d7009100e673780e900723abc4db415785f204940a74129845616aa074c03901d212442468a5d025227f2074c0e9132d00e601c890681ab12ac1b14039807203544d589971d6e12344db80e989561cdc3cf872b098a12c206ac04702d225744d589731366156411089b71aca3b740b4803512ba034e4d589730f2e26d2043c087146e08dc5024087846208a450d4073854a25c2024c15f059e06fc06a403d8472249c1198a08807300e41f8803d095e011c34480351db900f601c84af07e2069a01cc1a9095e00f4024818f01a61a0c0ad80e9010e3b7401c81b8809300f40d4815700e616ec0ce866d1dba129c09f8049173a12041f0820f0899067601e84af1b8a1a0a039c15701d200f42578073033a3acc73a4157807a056a039cd0d06da067201ec1a9095e055c071803d031e01cc341403d82ae038c0d482b10b8201cc09c84af0d0601ac01e4157827206a425781b5031e034c341808703fa00e40ab8edc836b06a42578047036a1a0c2dc81c907ca3c440e141c9895e10fc1ea8f011db9070e1d68edd06023b5a0dac2b1027201ac2e0803c835312bc735815d095e1a240d380e300e701cc76e41a79aca1a1a0cec2b1007b070c0e4803d010d05660ea8158825b04b40294159834e0b6412781a9036900de0ac8135033a0eb401b425d863a1824225424382ba04d402a422592f211744ba42238906173c16c417d8b3205f2107c5211df5080e7378904819f075406741fb82021a22066c0cd027d07e6116823912fd03fe0fc80ff054e26120fcc0ff132d024e22f890c806f04e401f80370125071605481c4804b01542078025088d0746694803b074d071605b803e837f11f4049412d83aa04b20dcc03b02ad061e012844c825b0bf4531411f8152099a08ec45f13b5046617e847b081e1aec0a980b70259038669d813f0ad61a1a029c31f02be057409a805281132434036c45f091a17642aa8d4b0f1a1e3c3c887330e521cac258847508e60eec71a841c808f047417e8047063e07540af815d01c2298c01f4047823a06e40238d97017a05fc37b8317122a243408f890302320a7c1bb4047823a06e40bf8d9700da011c4f789d908be047c737817f134a260418689d9062e05740988d9713260a8c2ee824507be02242f886f90511011e08e81b9017a05fc37b806d062e057409a8d971cde047c18b80bd00aa02dc6f0811b008e00ec0c381bf131226544c589910bb201ac2aa81c512de08c464841c58a6a07120dfc2e90bb619143c687331abe267422f841d08e605e20c3c1871e9d01b60dc831702ba04c408e817f1cde022c14f81bf00da26044d289930622091412e41bf823e365a045c31706ed01b618b8d97037e3d3c0c3806d1b26022c6f04187816e061c2df81fa837f02f40df89891322090c4b741bf89560c5c0ae81351b2e39bc0df897112f20c3c5ef878702f232dc227845d0cba25d402a85f106d602dc23d8cfc837f02f40df89c70486275a0dfc31109560c5c0ae81351b2e12bc5ef8787196e0d9c32e85f100aa05e405b844f1806190c67e41b983a2047405e8e6f120e242c482848d03f206e448b81bf023e240a0dfc323121a37140988101122a24046698bdf045e1e1c48986f3037d07e6737890505fa057c0ad82cf026a04e448681f9002a39f405b8f19122a053c48185df023609141508bee837312ac7378905023e) (q (ReplayFast.packedGroup 6 0x25da019c017006a00cc4b688ff01e2343c4ab40338c7e15e40198d0f05c6391c3c786dd0aaa038431f85791202026c65d8f31033a2eac29a817b07de0a7c7878e43039500d600b82e30aaa038431f85791aca371401a88ff02c6333449e857f09423b5476482f912b228642ed82a70bd2319a01acd65019600cc68782e31c8e1e3c36e86b70aaa0384480809b1976040c798819d0a6a01d40bd829f039500ce1718e470f1e1b742aa80e106121e5c06c8d1103c202540608b11071a065c05f402187ee001a00bc017139a26cc4b489eb07ee244c0b1823312a2275c02283ef0042270200bc3f7002e26ac4b089cf1216038416f8163129209a4053810112ee0c1418d89d101ce00cc4cd401787ee00d44da896b036a24540b1809b12a6010c4f780170097343c4c0404389420fdc6b28ed505f20fdc4da80e11aca37144c98d0f136a25ac16f857913022c445898bab0612073c1e080c701462f8c021825717e900d601a895d120e156404d80fb136e343c00b8972806b343c070803511fe058c49e804512c60fbc010895e806b012c0708035001e01144bc83ef004225d201ac55901c200d406280c101b62eac2c282411b3a2eb201ac559093e18dc0538301006a33e40ad831b1dae02540f5808f1a22121c36c843f0ee203a4138404b81c219bc51580c501822ec2019c703054a03e2010c34d08c230ec25c8c38800f272c00380330096279c01083bf13d238ac18b82f106620a7c24c83110112268423b8cb5131d0226737892313ba3bdc4c740218096279c4e5896700420234488404b80660c5c75e80068067001c4e5803313ce1264010802d1222012c04689671362268418389111a62275475a85d90f1a08f434a822d0c5625f409689dc8097244424c89b11cde277405289e9011a259c025897d045a0222052ce6f13ba0c6c48884991b8a37fc099808d12ce0bf408f814f13aa046c75a85d91aaa336a046c7971c5502264d8830b05c61c2465381c1053e1e644c78cb9048e0b0477e40339362001c019856b07f200b448881091cfa397409f89e90ba602244d08ee104c6033c4be822d023602943818705196e1bbc362823b13ba05c44c7403392ce18dc4d88007139600840168911060200d467c8e7d094e397404d82331ed63c3c061811b011a023c0198dd71a7615442e982bb131e39ec7908ee1186900ce0ad8ed91ac500861fc80079396008407e80d7122215344f28e2b12220bc40ee8803046205644f38631093203c44f483191b4a32d419889a1131e0a7c18682e91e96176c1228ccd19761e1c3c68c9d0afe14e437986f10cd639fc2f880331a82078c14386c30df6065400340f18932155410480f11781056633889e906220bc46d289a11c6217ec3cd86f5062e0bc46d289a1066232d414f898f048a3b3207ecd0f13ca272c4b38559004225f406b89110a9a026c3cb89e70ce2005c4f440d7993e00866878021005a244404ec09d047d02966a782b505ba263c0b8812313ba06ac030409d83f61532010c9b113ca25f4117809d13963abc4f480fd129e0b8401080a50f261a6c6a78eed1a6100864d889e512fa27a407e89e513d225f44d8894f05c23bb40108d3101ae1e8207ec58518fa05d44f3409d9a1e26c44b382df13ca08d44e5897d039e02740ac89e90b0a03f40f889111dda26820acc97d12ce272c757802d122204043cb89e6813b26c416f89e50ab21b5c3c38e21014a025404e8cf9129d050e4a185ff129904e64d285ff13c104362fc8964821717e44a6403185f2163c091803102a903f604d855901fa2992010c9b10616329c4ee80211cde25f471889a0820b0f6421b4017802e03f62368bc081cf1b8c65b81cf0b0a07c465381a7133629044e440e1846a08e447f40db936e034e4aa8163122d01ce0398972801f25cc0078900819b03344b981f9120103361178231120d0306060809b013224f2060c8fd013a23fa02cc67501ee34e431c84a101fa01641eb8434817f0be448140b19a1e034a052c9e513ce0da44d840139d72004c30840918bfa0802040c48f1e89014633681810306130c04040298c060144014810c8103163406040198c6e31f400c407b8cf23d4a009c0c90b12398c75c83230c7217142e6834505b2076c048801280970c6c17e81d5009500f601e891a8027004c756404f81620aac0c28ce100f6075c03380810346338a025c0a5017e159c027804b1e0d02960ea831b05fa33a41c580a902b20b6410e80e70215022618d805680d3174c07040578c6e129c73e80571cb901960718064803333e473e8019014a01940a140379a1e27ca00cccf9014a397418084a70636041c01880690032157c0664021863e036c0b08139026a0754010803705fe344a041c8ff02d22572036c2df05ba247201ccd0f0072041418c806d037e011c0c8815d1b2e04d44bb890b139e1bdc4b08165039e08a417589491dd627344e385570bb232f464886490afe090c29a853b012a19ac0ab89b91bc210f422181d080db041401c81bf04320bcc0938eeb00da2604105897e80db00e46cb8e6f020a0c646ff8785037e0864775812705e6011c12c806d04561564044891513b2026c22f824b041e1de436f824305ca3cac2d781ed1326270c29a817b055e020a036c96300da25aa044c797011108660238191041a011c0dc823703dd) (ReplayFast.packedGroup 6 0x1b6c10a8d4f1336272402c89c68027254c05689d913c23bb40a489a5027204c4028400382d224040018024801b18dc006400382d2000c18483251be2004c02380af095224347118749196e329c08089168027004c19284af007a011402b8e6b0409011601e84af02e600e41f38093038e0eac235805500de3814343806b0d1e017c2cc804c80270c9400983eb007202bc48b84a903d21e6c6808e5d1cfa2434091806102623992001cdf102d212bc0018047017a079448a890d0572242a001c325095e020c48a890d00660114038891303ca09e4001891680e312bc03788d50d1101be01c84af07ce11ac0d78c4c80b309f466c40518d8a12fc66c404585f209dc2ab87870f1e32dc36e83671a22245c04a8dc51aca055c0a7810f00a9010624589d8806708b4722402582d2240a011c3ed000d004e336802505f60324011858d002500c672e8e7d1b220522015c2fb0331003e25381070062003a014c5f916da3c2a011c66d02fa008a012c1810cda014466786070051008635186bd03cd003e6eb80a11a75001e003800f00420fd40128033139a05dc4e88e6f133601e44a482551b2e0c5c687802b12ee273c71887991972063a019c02500f2365c73780331a1e09540158041026a0c5c6ff804500b2254404c89d716de1e4434c86a3196a264202cc0f1127e04a44b880990f0e1e3c18785fb196e1ca432e8475010d0116065895313d626944c0849b013238c4187858504622f043ce8551036a1b941788217039a01ba020c91311fa241448a89010aaa126c176825b0c8d00ce6cb825500f2343c038895513da245c4c1802b13de0bb41188cbb0a760fbc4e2402b8c6e127c08281b2803708c400d402587ea05ac01289cf03ea271c015807900e62522015c025138e05ac4e781f513a20c6407b867500b217c44a482ed170611542ec878d1c721ccc14f81e7066a0bbc4c4402582d607d403c80410056244c4eb895113d60954098802513da00be25685f91cc210ba012c9eb12a2275c22a80991a1e1bfc012402b82d601e402081f50056095409880450ebe15e406280c1036a2f0a015c16b00f20104017848903ea0c5c6cb8d0f0196021403a89db12aa00cc01540759a7203dc2bf85f100ea2434103897880eb15542ec8074810b01c44f740758c821e3434a8e17053e0ce2020c1f5008219d44f689d712a227ac039c4ad081611542ec85f9199609543c381310d39010602082551a1e04c4022c4ad0bf2011424c855500e610bc2ec83990e7501ce48680f112f101162fc84ad13b2260421784bf1a69010633a89db12aa00ac18b8033824232d44ca402f836212ea015c9ed13de276c24c85550bb23c4c66d40178bf2005a013c2e905da2502012c02513ae252c4b18979036a05141768e24804b03dc2f886750632176401285d90af238e45b7829f0f220cd434c82ef0d4617a40158cae804b24fc24c8951127a06d4112401d86de329a007c00f07ea001a001c30b0005005e2fd899e80233c5c36d400f800e005c00789cd135600944858163129226ac48582390942345c00e897705fa01044cd8153015202dc008832313a200bc04d4025939a13544bb8309045e3abc77689d10136266a007c007002e003c01089b3004a26dc6878973019a161401980af1cde265c0138e30806726dc18889b30b0a329c013c79d0d2e16b429d83ef135100964d98d651b8a0c8c0cd8085128a26d42aa81450f1e1a5c68780cd004d003e003801700ea0084007891313da058c4a884a1003a345c17e815312fe07e405b804113460a9401289df02e2264416e82451a9e067c3814025854a1c2415a82dd1e8201144c8400f9a1e033401980af1cde22cc0448983001e25c403984a11a2e05c42fd81c5016e25bc0ad815d05ba0b44195802512f21c1c227869518d102266878e6f11660224046808f01370a9471887a10d361e74372879b0dea17ec75f82b7056a3cb410d8288811b128468b81c5016e056c0ae806105a20f6407540899cde034c4d384a11a2e05c415281c5016e04644ca815b02ba0b741688ebf004a061c4ed8707089e17c40e940339a1e03340198983001e128468b82fd016e01040a9897100e61c2415a82dd1e8225bc022c13102460182019cd0f019a0c240228ca7095a1e8434d803301120234152808f920a058c4a1408d8612329c3d0869b095a1c2410982b505c2032c4a181ab02b502261848ca70f321cc42508d1705fa02a405b8153023600441668089053e0a9407f8c83133a174c2498cda81130c2465387a10d361e6c68084ad0bf21c2410982b50196056c0988f41085e2672019c5850636057c0ae80cb0336084c00d8327054e073471e80330c6e0bfc73d890302c62502022c4231a1e034c17e80410c1e269c2fe808905c627bc1f7804513b6119c3bd89c48113269c1528309019a0fbc044845b011214ec384832b134e1c1c2fe862c8113271427e870880eb001c00b8d651b8a066c1918ebb00ea244c0b1895080eb35946e2819b0646021475d803305c6343c06685551c8e1e3c34b80279e560fbc013403392a6058c48a4017800e005c0108033139a18fc12c8d0f12fd00ce00b863f00662574021c0b1120d00d668789728067005c31f857901c200cc4b0890b0aae058c4a480350d02314a01ac4a112c2155c0708d651daa0be44c481891a1e)))) (q (q (ReplayFast.packedGroup 6 0x10744d6401d800a26d40b48d6501ba2452002cd0f0376327c00180051dd6011c0fa84a9003a02f403b8273006212c43a5874d19721a540128f4b13b2019c0d689a4804b12a41d989ea803b0014023801d03ea000c254803b02ca022200ec003000a245402381f505e2018c6d28904800b3bac00180050116013c05d802b04e612a400e82e90bb62fb4322401d8116013c05d84a904e6000c4f5896b130224544ec82e5039e01ac711811b0e96387c36c84a5035200c2002c005127e05940464005993e000c0478085008a009c0dc822b003a030400281651292009429d83e7128d001613b8787039e18c447e81410d56241473781f5000a2432042c045004e18c4775896912a2073c0a08165122601d44ef8e6f13460214672408f993e07ba046cc9f1201022e67f8008810b1aac3c34081895212ac4f1407f9cde07d203ac009016601d4022807f193e261a03fc075008a059c4a040759d5e094c64f804d08460212038ce5f001101660598008809b1004004cc9f1a1e013475780088063271c02d89ce8013000c03a803900620fe40a48eed0262002402c8d91027900c603a8030809b3abc02640598af212bc34280390102016403882770aae1e1c6298cb7046a01fa038c9df136627b403889a281130ecc4a94087935e059c4a64085895e3bb434382b101fe360c635407f803201fa040c9a513de26d403889e080b325b44b2895d00e2256a026c3f3140600e402c8167135201fc530804d09621d2465b8eed00310166501803912aa25344a389450956115c2588749196e3bb402c407f807226ba03ec4951959013e179804e80f306bc4df40778dee001a03ac253000501ae24584a900d60342002c121000901ce0b68307173d01c612282a11e8101be7978e5680d71cc41a440678bba019a031c45900c5019e151862a80c70a8c048400588a2001202dc45102f101660b380590316255202cc16702862552026c457135d011612980419a1e000a01ec16f1d71006600c89b68077123c24889528057123c02040258d2609da00ec1cf0456093413b400f85f6052a001c003001e007464f8972803b003c4b7801d001e3794012803912ee25ec4808983091a116406a89710552022c6a140258022083200ec00f000625ca007c01d193e003c0018986803b003c001801d004a07f402380bb130e02f4093898913260ae44c54025801e07f4001800f003a261c4ac82f3009e049c77580bb132626444c584a9025609da00ec00f000600740fe8047017626540128991017a11642fc8585131212340e440258952261c03d80bd08b23c2c37b809e803b003c0fe801d001e000c0728986803b003c0fe800f0006261c179804f017626544ac8993062200744c4801185e600ea007c00f1d5e003c1918cb50021007e0b289528023003c00184af0022011c76e8d6501c60c8c6ff8dc505ee18e40808f1900ce0634031805500ee007c0a784c7049207cc6848114802309e401e80111dba12bc08086890409004676e8279064618e4257803902e60f9c26281c70756129402d846b1d9e015401f8487088202ac0c680ef0089003e0018025001e000c026802b062e004402b8954802300ac02684ab02fe016401c8949129a12347858011013d01662558bc512a201461b3879f0e560842015c04d095e251448389b7094e01441f589b3005615441104051895600e44d580af091a0162026c04d136a26dc24784ab00a207d402cc45900bd0146483804712ba08a4038404d85de01340288039008e00ec49e895305d6252c0d28e6f1285014618b81f500a209cc02c86f70956017e04f8f0a80b30c5c0ec405183ea0c442558ca70f3634040ae81311cca252a026c2ef095e25544f7811d009a0794027c03b007101364ed848f009a0ae44e8404d93b6176405e84a512da163c238811b1ca500ee2528e1f00fa0552007c00f0006009600984ab193e00941f58039135e17e4785879b1a020524098842f1359009625589b303260d9a00cc6c5132d004e64f89b6801f051c5c48edc8007000c007896e8007000c7578019001e000c0b38013007226244c689951322123422c80178bf2005a00cc03b001e000c1928167002600e44c48995128226340128f0b13261e8400c8c7d0d3603fc097895880773abc001402589560b8c71e83f91321004e0598940801f000c0078025007225ec4bc80131d5e260a009c4a90bf2004c0f44025843e059c49f400f801e000a008c4591299003e757801107f20fb401c8273001e31f40288a0302ce042c4a880178b0a0722007c4af00220c941fc868707da00e42328273009a059c01d800f00fe183c6518ca50b0a17e413040138f3634046fc814880230fe400882f700b2059c00989d112aa27bc12789ec802700440b38039064a12bc34184ab00260b8c012804f0c1e09cc2328017194901661fc8011017a02d40b3895312aa25442558d350f3232e404085511ddd004619284af0d060fb401c857902ce3bb4307846504e63284652801113a225b42ad89ee802300e40868011002501460b38954809b059c1f6803913a225b44aa89ed13c60b7c2ac8cf913b60254228820e807712ac4a4893d00762542012c9511c7a2522008c0391dda052409880250b0a0fe44ef89cd0022268a012c039039e089c16f8309037a1e643cd879d0f4232e468086e50d36) (q (ReplayFast.packedGroup 5 0xe0018022800f000c0034051800608fa027c0031a6101360018a588097000c4b34047800624ba022c0031255010e001897c8083000c499403d8006275201dc003136100e6001898e806f000c4ee403580062682019c00313d100c600189e48057000c4a740298006279a013c003124900960018a22803f000c488401d800624ea00dc01b000628d200dc00312662494113892a8033000c477401785ba01ca009c003013900260e78780800b073c00d400380060fb40044003802605a41928edd000602ec01c8e6f008a241448182a1000a240402980b91cfa386c48a811b00fa2432002c01302d20c9476e8003017600e402289031cde2414150804700da020c0028917006604bc38181b707d6244a001cd0f002605a4486801302d2005c48a801d0005005e00981691202000c2118005122e0c9476e84af1c5204dc153803300d200a2009c01309aa007a009c003003e004c0128c9f0032005c0a380871cde03d44cb402580ea007a009c01f000a004a00fcd0f002e05944808147000600140e1801900de03d410181a08033007c00b8c9f0031007e00b8019001205940154019828e07bc68781471dba0c5c75e8165120200140a381c312260d9c3ce86e50f321cc40018edd062e0064743803a80330594023890f03ce243200bc0170032007c6878c9f000600144aa893f0c7e03d4037807f1285007e00c803700323b740268017003201144fc8005140212ac24789ff170e34d200ccd0f0032005c008808b0006001401c80810c7e0f140fa4019800626b401284ab002e13140bc4017804e00c40768017003207bc0138031002e006425783550ca5006600c89b500960044076804f017612ac03b8f3b00bd006603d83eb007226ac07680bb095600142468057063600643cf872b1e8e12c200bc031004e00d400f89b513d6012c027801101da02ec03b8f3b002d00d601380351a1e25442558051127d00d60bf803101da009c76e80351366001425781df044100c6018803d193e23f201ec945006300c401e808b122900f60188059126d00c60bf80308077244c0d388fe806301c44834027804e00144aa402b87da241a013c005004a0c5c02b89ee804b26dc002c00500810076254805a800b3abc00e80051db900760808253000a12bc012801d091e0ba401380bd001200e405783231b8a04c42f4827308ca176c32287870e7206342f88a1919b2319415389ac804f00147578edc804b3abc00e848f000a12bc041802502d2395c15387930d3604bc480803d0be2024c0794025800a020c76e801d00860eac72b878d0e6612942ed83231bfe001431c848701d6102408981510236) (ReplayFast.packedGroup 4 0x4fc2e98f33002d00260038bc502c600ea000c00707ce00040088009003a0ac4011800b08d601e400d803b07d6166c00c8c32803b0004008800b1c0a04ec235825d00370fac02840019cde001c000801d05d2006c18b86310016343c021803d17be1e1c01a8d97048a0c34121802b0282015c355804b039a0bc47a6401d801200e2000c02b001603b40048141005a00a46878e6f1b2e0c5c17a8637000e00e402180350196128c1f5800105ce01341228df5006200cc11182310b0a18cc0e681fe8037194c005c003003d0026005801d0012006c0c8800a8013009c00d803f002201040148d0f1a8a00940158031093a012c01e80970bb20022020c03f193e007a01fc00b003b0c8c00e8eaf003d0076076801c804f002c1918eeb07f2007601681d9000d006e0b8801b00160c8c65a802c80373abc005c0031712343c0118059001600740228041005a39bc0b9812502e2011c0308055007e006c013815f075a012416f81cf025e0b440a68703090e07c421f8110801701643298173024a018401f800b000d016602c82f90059016600f865302a61294003405785ce05040e780970df61ae43514025846208a401240118022001a002c0430062007c01980050095014e05e802c8047013c776804f00760a7c00382a70072091c0168cb100b9))) (q (ReplayFast.packedGroup 3 0xc5c0ae8131000600bc775801a8007000c0038017006e0eac00e80230c6e128c06f8033095a0c5c687804302be37fc08b85850196038c00a800d0009008e00b8037062e32d40148011005600e4672878d0e66079c01e401d802e00c200dc00707d200ca00cc6791b110026001863f003e0064004859f0036004e0098652803718dc18b800700020eac25181f68033006473e89230059006618d815f00ca057200bc3e9000d003e1f58006801300c400580ed0052001c5e2803b0012003c029804f0066012c16f82330e12000401b4009800e2f1401d80ed001208cc029804a8013001c5e2803b007200d42b480090056) (q (ReplayFast.packedGroup 1 0x400b8005006e001c05e802b062e05740988003077e00640198029005e00f2002cc9f002e012c0088017007a007c01b802b012e008401c80090052) (ReplayFast.packedGroup 0 0xe0fa4005800f0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22093 : (runProg 6 (evenMask 217) (s22093,get4 s22093 0) p22093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h64 h76 h79 h80 h84 h88 h103 h104 h106 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s22093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4100 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,Z5147,Z1148,Z1148⟩,⟨(R u104 Z2072 104),Z7533,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3037⟩,⟨⟨(R u84 Z173 84),Z4472,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1375,Z5996,Z1375,Z1375⟩,⟨(R u109 Z2322 109),(R Z7758 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u16 Z370 16),(R (R Z4737 u12 12) u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u93 Z1536 93),Z6440,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2554 113),Z3613⟩,⟨⟨(R Z906 u20 20),(R (R Z4977 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1833,Z6741,Z1833,Z1833⟩,Z2791,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1197 u88 88),(R Z5492 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2162,Z7599,Z2162,Z2162⟩,(R u60 Z3062 60)⟩,⟨⟨Z269,Z4538,Z269,Z269⟩,⟨Z1414,Z6084,Z1414,Z1414⟩,⟨(R u109 Z2359 109),(R Z7826 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3352⟩,⟨⟨Z478,Z4803,Z478,Z478⟩,⟨(R u93 Z1594 93),Z6512,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2603 113),Z3656⟩,⟨⟨(R u84 Z969 84),(R (R Z4997 u12 12) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1859,Z6896,Z1859,Z1859⟩,Z2841,Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4187,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1226 u20 20),Z5580,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2231,(R (R Z7659 u64 64) u88 88),Z2231,Z2231⟩,(R Z3179 u64 64)⟩,⟨⟨Z295,Z4586,Z295,Z295⟩,⟨(R u29 Z1477 29),Z6200,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2505 49),Z3472⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4908 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6568 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u84 Z2664 84),Z3733⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5017 u12 12) u76 76),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1957,Z7029,Z1957,Z1957⟩,(R u104 Z2883 104),Z4042⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4378,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1330,Z5742,Z1330,Z1330⟩,⟨(R u60 Z2256 60),Z7699,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3242⟩,⟨⟨(R u79 Z340 79),Z4675,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1503 29),Z6368,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2521 113),Z3534⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4957 u12 12) u76 76),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1765,Z6664,Z1765,Z1765⟩,Z2764,Z3803⟩,⟨⟨Z1101,(R (R Z5045 u12 12) u76 76),Z1101,Z1101⟩,⟨(R u103 Z2016 103),Z7212,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2979,(R (R Z4071 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4104 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1155,Z5427,Z1155,Z1155⟩,⟨Z2083,Z7559,Z2083,Z2083⟩,Z3044⟩,⟨⟨(R u1 Z195 1),Z4507,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,Z6016,Z1383,Z1383⟩,⟨Z2329,Z7777,Z2329,Z2329⟩,(R Z3316 u124 124)⟩,⟨⟨(R u104 Z386 104),(R (R Z4741 u12 12) u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u29 Z1555 29),(R Z6456 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2558 113),Z3619⟩,⟨⟨(R u84 Z922 84),(R (R Z4982 u12 12) u76 76),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1841 u40 40),(R Z6822 u88 88),(R Z1841 u40 40),(R Z1841 u40 40)⟩,Z2815,Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4146,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1204,Z5526,Z1204,Z1204⟩,⟨Z2209,Z7616,Z2209,Z2209⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z281,Z4547,Z281,Z281⟩,⟨Z1440,Z6120,Z1440,Z1440⟩,⟨(R u45 Z2383 45),Z7844,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3372⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4815,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u16 Z1623 16),Z6528,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2613 113),Z3675⟩,⟨⟨Z980,(R (R Z5002 u12 12) u76 76),Z980,Z980⟩,⟨(R u45 Z1879 45),(R Z6975 u88 88),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R Z2862 u64 64),Z3978⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4322,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),Z5623,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2238 u111 111),(R Z7670 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3183⟩,⟨⟨Z299,Z4603,Z299,Z299⟩,⟨(R u93 Z1486 93),(R Z6232 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2509 113),Z3495⟩,⟨⟨(R u16 Z682 16),(R (R Z4912 u12 12) u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6588,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2705,Z3758⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z5023 u12 12) u76 76),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u104 Z1964 104),(R Z7111 u88 88),(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u113 Z2928 113),Z4048⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4402,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1349,Z5777,Z1349,Z1349⟩,⟨(R (R Z2293 u76 76) u124 124),Z7725,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4691,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u29 Z1507 29),Z6388,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2525 49),Z3546⟩,⟨⟨(R u16 Z797 16),(R (R Z4962 u12 12) u76 76),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1791 u39 39),Z6680,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2774,Z3821⟩,⟨⟨Z1114,(R (R Z5050 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u104 (R u103 Z2058 103) 104),Z7258,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R (R Z2995 u106 106) u124 124),(R (R Z4079 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4114 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1165,Z5439,Z1165,Z1165⟩,⟨(R Z2133 u106 106),(R Z7571 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z232 65),Z4518,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1406,Z6048,Z1406,Z1406⟩,⟨(R u45 Z2333 45),Z7789,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3328⟩,⟨⟨(R u65 Z440 65),(R (R Z4746 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1568 29),(R Z6473 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2578 49),Z3639⟩,⟨⟨Z934,(R (R Z4987 u12 12) u76 76),Z934,Z934⟩,⟨(R u104 Z1849 104),(R Z6847 u64 64),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u103 Z2821 103),Z3878⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4155,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1211,Z5532,Z1211,Z1211⟩,⟨Z2215,(R Z7634 u88 88),Z2215,Z2215⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z287,(R Z4562 u106 106),Z287,Z287⟩,⟨(R (R Z1462 u76 76) u124 124),Z6144,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7848 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3382⟩,⟨⟨Z512,Z4849,Z512,Z512⟩,⟨(R (R Z1653 u80 80) u88 88),Z6541,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2617 113),Z3708⟩,⟨⟨(R u84 Z1019 84),(R (R Z5007 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1930,(R (R Z6981 u64 64) u88 88),Z1930,Z1930⟩,Z2868,Z4007⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4347,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,Z5670,Z1304,Z1304⟩,⟨Z2243,(R Z7680 u88 88),Z2243,Z2243⟩,Z3207⟩,⟨⟨(R Z323 u39 39),Z4616,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1492 93),Z6272,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2513 113),Z3501⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4917 u12 12) u76 76),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1733,Z6632,Z1733,Z1733⟩,Z2734,Z3763⟩,⟨⟨(R u29 Z1056 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1969,Z7138,Z1969,Z1969⟩,Z2942,(R (R Z4052 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4415,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1356,Z5859,Z1356,Z1356⟩,⟨(R u45 Z2299 45),Z7739,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3294⟩,⟨⟨(R u16 Z355 16),Z4706,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1528 93),(R Z6404 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2530 49),Z3566⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4967 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,(R Z6688 u64 64),Z1818,Z1818⟩,Z2780,Z3827⟩,⟨⟨Z1121,Z5097,Z1121,Z1121⟩,⟨(R u104 (R u103 Z2062 103) 104),Z7390,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,Z2999,(R (R Z4086 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4119 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1190,Z5459,Z1190,Z1190⟩,⟨Z2157,Z7588,Z2157,Z2157⟩,(R u60 Z3055 60)⟩,⟨⟨Z262,Z4531,Z262,Z262⟩,⟨Z1410,Z6064,Z1410,Z1410⟩,⟨(R u45 Z2337 45),Z7819,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3337⟩,⟨⟨(R Z455 u77 77),Z4753,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1583 93),(R (R Z6492 u64 64) u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2589 49),Z3649⟩,⟨⟨(R Z957 u20 20),(R (R Z4992 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u104 Z1855 104),Z6863,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u103 Z2830 103),Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4175,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1221,(R Z5544 u106 106),Z1221,Z1221⟩,⟨Z2223,(R Z7645 u88 88),Z2223,Z2223⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z291,Z4570,Z291,Z291⟩,⟨(R u29 Z1471 29),(R Z6168 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u104 Z2478 104),Z3451⟩,⟨⟨(R u79 Z556 79),Z4864,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6556,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u60 Z2639 60),Z3716⟩,⟨⟨(R u84 Z1029 84),(R (R Z5012 u12 12) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1947 u40 40),Z7003,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u104 Z2874 104),Z4028⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4356,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1321,Z5701,Z1321,Z1321⟩,⟨(R u60 Z2248 60),(R (R Z7686 u64 64) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z331 79),(R Z4656 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6352,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u113 Z2517 113),Z3528⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4953 u12 12) u76 76),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R Z1760 u106 106),Z6648,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2750,Z3793⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z7155,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u60 Z2958 60),(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4444 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1360,Z5980,Z1360,Z1360⟩,⟨(R u45 Z2312 45),Z7750,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3305⟩,⟨⟨(R u16 Z361 16),Z4730,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u93 Z1532 93),Z6424,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2550 113),Z3579⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1826,Z6704,Z1826,Z1826⟩,Z2784,Z3831⟩,⟨⟨(R Z1143 u88 88),Z5116,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z7522,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,(R u60 Z3005 60),(R (R (R Z4095 u12 12) u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4101 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1149,(R Z5158 u106 106),Z1149,Z1149⟩,⟨(R u104 Z2075 104),(R Z7538 u64 64),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3038⟩,⟨⟨(R u84 Z183 84),Z4476,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1380,Z6004,Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z7761,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z376 u40 40),(R (R Z4738 u12 12) u76 76),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1552,Z6444,Z1552,Z1552⟩,(R u113 Z2555 113),Z3614⟩,⟨⟨(R Z907 u20 20),(R (R Z4978 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1834,Z6766,Z1834,Z1834⟩,Z2794,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4135,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1198 u88 88),Z5499,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,(R Z7604 u64 64),Z2189,Z2189⟩,(R u60 Z3066 60)⟩,⟨⟨Z270,Z4539,Z270,Z270⟩,⟨(R u60 Z1417 60),Z6088,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2363 109),(R Z7829 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3353⟩,⟨⟨Z491,(R Z4806 u106 106),Z491,Z491⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6516,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u113 Z2604 113),Z3671⟩,⟨⟨(R u84 Z970 84),(R (R Z4998 u12 12) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1860,(R Z6916 u64 64),Z1860,Z1860⟩,Z2844,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4314,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1227 u20 20),Z5582,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2235,(R Z7667 u88 88),Z2235,Z2235⟩,(R Z3180 u64 64)⟩,⟨⟨Z296,Z4587,Z296,Z296⟩,⟨(R u29 Z1483 29),Z6208,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2506 113),Z3488⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4909 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6576,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u84 Z2673 84),Z3735⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5019 u12 12) u76 76),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u104 Z1961 104),(R Z7030 u64 64),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R Z2888 u88 88),Z4043⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4379,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1343,Z5743,Z1343,Z1343⟩,⟨(R u60 Z2259 60),(R Z7704 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4679,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u29 Z1504 29),Z6376,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2522,Z3536⟩,⟨⟨(R u16 Z791 16),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1787 u39 39),Z6668,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2768,Z3811⟩,⟨⟨Z1107,(R (R Z5046 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u103 Z2022 103),(R Z7233 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2990,(R (R Z4074 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4106 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1158,Z5430,Z1158,Z1158⟩,⟨(R u45 Z2084 45),(R Z7560 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u65 Z221 65),Z4510,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1394,Z6020,Z1394,Z1394⟩,⟨(R u45 Z2330 45),Z7778,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3317⟩,⟨⟨(R u104 Z392 104),(R (R Z4742 u12 12) u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u29 Z1557 29),(R Z6460 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2575,Z3620⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u104 Z1845 104),Z6839,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2817,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4147,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1205,Z5527,Z1205,Z1205⟩,⟨Z2210,(R Z7617 u64 64),Z2210,Z2210⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z282,Z4550,Z282,Z282⟩,⟨(R u84 Z1441 84),Z6128,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2385 45),(R Z7845 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3373⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4821,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1628 u64 64),(R Z6532 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2614 113),Z3677⟩,⟨⟨Z988,(R (R Z5003 u12 12) u76 76),Z988,Z988⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6977 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z2864 u40 40) u64 64),Z3990⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4326,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),Z5648,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2240 u111 111),(R Z7671 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3195⟩,⟨⟨Z300,Z4606,Z300,Z300⟩,⟨(R u93 Z1488 93),Z6244,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2510 113),Z3496⟩,⟨⟨Z696,(R (R (R Z4914 u12 12) u76 76) u106 106),Z696,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6592,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2708 113),Z3759⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z5024 u12 12) u76 76),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u104 Z1965 104),(R Z7116 u88 88),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u113 Z2933 113),(R (R Z4049 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4406,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1353,Z5778,Z1353,Z1353⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7732 u64 64),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4694,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u29 Z1509 29),Z6392,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2526 49),Z3547⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),(R (R Z4964 u12 12) u76 76),(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u103 Z1796 103),Z6681,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2775,Z3823⟩,⟨⟨Z1117,(R (R Z5052 u12 12) u76 76),Z1117,Z1117⟩,⟨(R u104 (R u103 Z2059 103) 104),Z7272,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R (R Z2996 u106 106) u124 124),(R (R Z4080 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4115 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z5441,Z1167,Z1167⟩,⟨Z2150,(R Z7576 u88 88),Z2150,Z2150⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z244 u77 77),Z4519,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1407,Z6052,Z1407,Z1407⟩,⟨(R u45 Z2334 45),(R Z7790 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3331⟩,⟨⟨(R u65 Z441 65),(R (R Z4747 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1580 93),(R Z6475 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2579 49),Z3641⟩,⟨⟨Z936,(R (R Z4989 u12 12) u76 76),Z936,Z936⟩,⟨(R u104 Z1851 104),Z6849,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2822,Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4156,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1215,Z5536,Z1215,Z1215⟩,⟨Z2217,(R Z7636 u88 88),Z2217,Z2217⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z288,(R Z4564 u106 106),Z288,Z288⟩,⟨(R u29 Z1468 29),Z6148,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u104 Z2472 104),Z3384⟩,⟨⟨(R u79 Z550 79),Z4854,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1654 u88 88),Z6544,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2626,Z3710⟩,⟨⟨(R u84 Z1023 84),(R (R Z5008 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1943,Z6992,Z1943,Z1943⟩,(R u104 Z2869 104),Z4012⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4350,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,Z5671,Z1307,Z1307⟩,⟨Z2244,(R (R Z7681 u64 64) u88 88),Z2244,Z2244⟩,Z3208⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R Z4651 u106 106),(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨(R u93 Z1493 93),Z6280,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2514 113),Z3505⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4919 u12 12) u76 76),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1735,Z6636,Z1735,Z1735⟩,Z2743,Z3767⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1975,Z7139,Z1975,Z1975⟩,Z2946,(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4426,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1357,Z5956,Z1357,Z1357⟩,⟨(R u45 Z2302 45),(R Z7740 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3299⟩,⟨⟨Z356,Z4707,Z356,Z356⟩,⟨(R u93 Z1529 93),Z6408,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2531 49),Z3572⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4968 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,Z6692,Z1820,Z1820⟩,Z2781,Z3828⟩,⟨⟨Z1127,Z5104,Z1127,Z1127⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z7505 u88 88),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,(R u60 Z3000 60),(R (R Z4087 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4120 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,Z5460,Z1193,Z1193⟩,⟨Z2158,Z7590,Z2158,Z2158⟩,(R u60 Z3056 60)⟩,⟨⟨Z263,Z4532,Z263,Z263⟩,⟨Z1411,Z6068,Z1411,Z1411⟩,⟨(R u45 Z2338 45),(R Z7822 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩,⟨⟨Z459,Z4799,Z459,Z459⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6496,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u49 Z2590 49),Z3651⟩,⟨⟨(R Z958 u20 20),(R (R Z4993 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u104 Z1856 104),(R Z6868 u64 64),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u103 Z2833 103),Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4176,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1222 u20 20),Z5547,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2224,(R (R Z7651 u64 64) u88 88),Z2224,Z2224⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z292,Z4574,Z292,Z292⟩,⟨(R u29 Z1473 29),Z6184,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2484 u80 80) u111 111),Z3456⟩,⟨⟨(R u79 Z557 79),Z4897,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6560,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u60 Z2645 60),Z3718⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1948 u40 40),Z7016,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2877,Z4030⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4362,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,Z5716,Z1322,Z1322⟩,⟨(R u60 Z2250 60),Z7690,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z334 79),(R Z4667 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1500,(R Z6356 u88 88),Z1500,Z1500⟩,(R u113 Z2518 113),Z3530⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R Z4954 u12 12) u76 76),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨Z1761,(R Z6652 u64 64),Z1761,Z1761⟩,Z2754,Z3794⟩,⟨⟨Z1091,(R (R (R Z5041 u12 12) u76 76) u106 106),Z1091,Z1091⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7156,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u60 Z2959 60),(R (R Z4067 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4447,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1368,(R Z5984 u88 88),Z1368,Z1368⟩,⟨(R u109 Z2314 109),Z7751,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3306⟩,⟨⟨(R u16 Z364 16),Z4731,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1533 93),Z6428,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2551 113),Z3589⟩,⟨⟨Z883,(R (R Z4973 u12 12) u76 76),Z883,Z883⟩,⟨Z1827,(R Z6708 u64 64),Z1827,Z1827⟩,Z2785,Z3854⟩,⟨⟨(R Z1144 u88 88),Z5138,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z2067 104),Z7524,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u60 Z3006 60),(R (R (R Z4096 u12 12) u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4102 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1153,Z5420,Z1153,Z1153⟩,⟨(R u104 Z2076 104),Z7546,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3042⟩,⟨⟨(R u84 Z186 84),Z4492,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1381,Z6008,Z1381,Z1381⟩,⟨(R u109 Z2325 109),(R Z7762 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3314⟩,⟨⟨Z380,(R (R Z4739 u12 12) u76 76),Z380,Z380⟩,⟨Z1553,(R Z6448 u64 64),Z1553,Z1553⟩,(R u113 Z2556 113),Z3615⟩,⟨⟨(R u84 Z920 84),(R (R Z4979 u12 12) u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1838,Z6770,Z1838,Z1838⟩,Z2796,Z3868⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,⟨(R Z1199 u88 88),Z5522,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2197,Z7612,Z2197,Z2197⟩,(R u60 Z3067 60)⟩,⟨⟨Z275,Z4540,Z275,Z275⟩,⟨(R u60 Z1420 60),Z6092,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2364 109),(R Z7832 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3357⟩,⟨⟨Z502,Z4808,Z502,Z502⟩,⟨Z1606,Z6520,Z1606,Z1606⟩,(R u113 Z2605 113),Z3672⟩,⟨⟨(R u84 Z972 84),(R (R Z5000 u12 12) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u104 Z1862 104),Z6956,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2847,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4315,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),Z5583,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2236 u111 111),(R Z7668 u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3181 u64 64)⟩,⟨⟨Z297,Z4588,Z297,Z297⟩,⟨(R u93 Z1484 93),Z6212,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2507 113),Z3489⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4910 u12 12) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6580,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2675 u124 124),Z3737⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z5020 u12 12) u76 76),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u104 Z1962 104),Z7100,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u113 Z2921 113),Z4046⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4380,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1347,Z5746,Z1347,Z1347⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7715,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3259⟩,⟨⟨(R u103 Z342 103),Z4687,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1505 29),Z6380,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2523 49),Z3540⟩,⟨⟨(R u16 Z792 16),(R (R Z4960 u12 12) u76 76),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1788 u39 39),(R Z6672 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2771,Z3818⟩,⟨⟨Z1108,(R (R Z5047 u12 12) u76 76),Z1108,Z1108⟩,⟨(R (R u103 Z2029 103) u111 111),Z7245,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R (R Z2993 u106 106) u124 124),(R (R Z4075 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4107 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,Z5433,Z1160,Z1160⟩,⟨(R u109 Z2121 109),(R Z7565 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z226 65),Z4512,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1395,Z6024,Z1395,Z1395⟩,⟨(R u45 Z2331 45),(R Z7781 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3318⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z4744 u12 12) u76 76) u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1564 29),(R Z6468 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2576 49),Z3632⟩,⟨⟨(R u84 Z924 84),(R (R Z4985 u12 12) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1847,Z6841,Z1847,Z1847⟩,Z2818,Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4151,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1209,Z5528,Z1209,Z1209⟩,⟨Z2211,Z7625,Z2211,Z2211⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z284,Z4552,Z284,Z284⟩,⟨(R u84 Z1444 84),Z6132,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2394 45),Z7846,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3375⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4822,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1639,Z6533,Z1639,Z1639⟩,(R u113 Z2615 113),Z3679⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6978 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2865 u40 40) u64 64),Z4002⟩⟩,⟨⟨⟨Z88,Z4327,Z88,Z88⟩,⟨(R u93 Z1292 93),Z5652,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2241 u111 111),(R (R Z7672 u64 64) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3198⟩,⟨⟨(R Z321 u15 15),Z4614,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u93 Z1489 93),(R Z6248 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2511 113),Z3498⟩,⟨⟨Z715,(R (R Z4915 u12 12) u76 76),Z715,Z715⟩,⟨Z1723,Z6596,Z1723,Z1723⟩,(R u113 Z2720 113),Z3760⟩,⟨⟨Z1042,(R (R Z5025 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u104 Z1966 104),Z7128,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u113 Z2934 113),(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4407,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1354,Z5788,Z1354,Z1354⟩,⟨(R u45 Z2297 45),Z7734,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3292⟩,⟨⟨Z353,Z4695,Z353,Z353⟩,⟨(R u29 Z1510 29),Z6396,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2528 49),Z3548⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),(R (R Z4965 u12 12) u76 76),(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u103 Z1809 103),Z6683,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2776,Z3825⟩,⟨⟨Z1118,(R (R Z5053 u12 12) u76 76),Z1118,Z1118⟩,⟨(R u104 (R u103 Z2060 103) 104),Z7285,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R Z2997 u106 106),(R (R Z4083 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4116 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1170,Z5444,Z1170,Z1170⟩,⟨Z2151,Z7581,Z2151,Z2151⟩,Z3051⟩,⟨⟨Z247,(R Z4527 u106 106),Z247,Z247⟩,⟨Z1408,(R Z6056 u88 88),Z1408,Z1408⟩,⟨(R u45 Z2335 45),(R Z7793 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨(R u65 Z446 65),(R (R Z4749 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1581 93),(R Z6484 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2587 49),Z3642⟩,⟨⟨Z953,(R (R Z4990 u12 12) u76 76),Z953,Z953⟩,⟨Z1852,Z6850,Z1852,Z1852⟩,(R u103 Z2823 103),Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4167,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1216,Z5537,Z1216,Z1216⟩,⟨Z2218,(R (R Z7642 u64 64) u88 88),Z2218,Z2218⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z289,Z4567,Z289,Z289⟩,⟨(R u29 Z1469 29),Z6160,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2473,Z3385⟩,⟨⟨(R u79 Z551 79),Z4855,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1655 u80 80),Z6548,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2628,Z3712⟩,⟨⟨(R u84 Z1024 84),(R (R Z5010 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1945 u40 40),Z6994,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2871,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4351,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1309,Z5694,Z1309,Z1309⟩,⟨(R u60 Z2245 60),(R Z7683 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3209⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z4652 u106 106),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨(R u93 Z1495 93),Z6288,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2515 113),Z3506⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4920 u12 12) u76 76),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1736,Z6640,Z1736,Z1736⟩,Z2748,Z3773⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7152,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R u60 Z2947 60),(R (R Z4063 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4427,Z141,Z141⟩,⟨Z1358,Z5968,Z1358,Z1358⟩,⟨(R u45 Z2303 45),Z7748,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3300⟩,⟨⟨(R u16 Z358 16),Z4714,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1530 93),Z6412,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2532 49),Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4969 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z6696,Z1821,Z1821⟩,Z2782,Z3829⟩,⟨⟨Z1140,Z5109,Z1140,Z1140⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z7507 u88 88),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R u60 Z3002 60),(R (R Z4088 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4130,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1195 u88 88),Z5468,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2159,(R Z7596 u64 64),Z2159,Z2159⟩,(R u60 Z3060 60)⟩,⟨⟨Z267,Z4534,Z267,Z267⟩,⟨Z1412,Z6076,Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z7824,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3341⟩,⟨⟨Z465,Z4800,Z465,Z465⟩,⟨(R u93 Z1592 93),Z6500,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2591 49),Z3653⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4995 u12 12) u76 76) u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u104 Z1857 104),Z6876,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2835,Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4182,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1223 u20 20),Z5573,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2225,(R Z7653 u88 88),Z2225,Z2225⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z293,Z4576,Z293,Z293⟩,⟨(R u29 Z1474 29),(R Z6188 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2490 49),Z3458⟩,⟨⟨Z558,(R (R Z4906 u12 12) u76 76),Z558,Z558⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6564,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2651 u20 20),Z3719⟩,⟨⟨(R u84 Z1031 84),(R (R Z5015 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1950 u40 40),Z7027,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u104 Z2878 104),Z4034⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4363,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z5723,Z1327,Z1327⟩,⟨Z2253,(R Z7696 u64 64),Z2253,Z2253⟩,(R Z3234 u64 64)⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z4670 u106 106),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u29 Z1501 29),Z6360,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2519 113),Z3531⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R Z4955 u12 12) u76 76),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R Z1762 u106 106),Z6656,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2757,Z3799⟩,⟨⟨Z1095,(R (R Z5042 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z7157 u64 64),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u60 Z2962 60),(R (R Z4068 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4454,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1369,Z5988,Z1369,Z1369⟩,⟨(R u109 Z2315 109),Z7752,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3310⟩,⟨⟨Z365,(R (R Z4733 u12 12) u76 76),Z365,Z365⟩,⟨(R u93 Z1534 93),Z6432,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2552 113),Z3594⟩,⟨⟨(R Z904 u20 20),(R (R Z4974 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1828,(R Z6712 u64 64),Z1828,Z1828⟩,Z2786,Z3860⟩,⟨⟨(R Z1145 u88 88),Z5139,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z2070 104),(R Z7530 u64 64),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u60 Z3009 60),(R (R Z4098 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4103 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1154,Z5426,Z1154,Z1154⟩,⟨(R u104 Z2082 104),(R Z7551 u64 64),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3043⟩,⟨⟨(R Z189 u76 76),Z4494,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1382,Z6012,Z1382,Z1382⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7776,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u104 Z383 104),(R (R Z4740 u12 12) u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u29 Z1554 29),(R Z6452 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2557 113),Z3616⟩,⟨⟨(R u84 Z921 84),(R (R Z4980 u12 12) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1839 u40 40),Z6809,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R Z2810 u39 39),Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4143,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1203,Z5523,Z1203,Z1203⟩,⟨Z2198,Z7614,Z2198,Z2198⟩,(R u60 Z3072 60)⟩,⟨⟨Z276,Z4546,Z276,Z276⟩,⟨(R u60 Z1426 60),(R Z6100 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2365 109),Z7835,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3359⟩,⟨⟨(R Z506 u76 76),Z4809,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u16 Z1618 16),Z6524,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R u113 Z2612 113),Z3674⟩,⟨⟨Z979,(R (R Z5001 u12 12) u76 76),Z979,Z979⟩,⟨Z1868,Z6966,Z1868,Z1868⟩,Z2853,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4318,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z5621,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2237 u111 111),(R Z7669 u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3182 u64 64)⟩,⟨⟨Z298,Z4599,Z298,Z298⟩,⟨(R u93 Z1485 93),Z6224,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2508 113),Z3491⟩,⟨⟨Z671,(R (R Z4911 u12 12) u76 76),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6584,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2682 49),Z3756⟩,⟨⟨(R u84 Z1039 84),(R (R (R Z5022 u12 12) u76 76) u106 106),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u104 Z1963 104),Z7105,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u113 Z2927 113),Z4047⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4383,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1348,Z5752,Z1348,Z1348⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7724,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u79 Z343 79),Z4690,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1506 29),Z6384,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2524 49),Z3545⟩,⟨⟨(R u16 Z793 16),(R (R Z4961 u12 12) u76 76),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1789,Z6676,Z1789,Z1789⟩,Z2773,Z3820⟩,⟨⟨Z1111,(R (R Z5049 u12 12) u76 76),Z1111,Z1111⟩,⟨(R u104 (R u103 Z2057 103) 104),Z7254,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R Z2994 u124 124),(R (R Z4078 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4108 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,Z5434,Z1161,Z1161⟩,⟨(R u109 Z2122 109),(R Z7566 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u65 Z227 65),Z4515,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1396,(R Z6028 u64 64),Z1396,Z1396⟩,⟨(R u45 Z2332 45),(R Z7786 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3325⟩,⟨⟨(R u65 Z434 65),(R (R Z4745 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1566 29),(R Z6472 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2577 49),Z3633⟩,⟨⟨Z926,(R (R Z4986 u12 12) u76 76),Z926,Z926⟩,⟨Z1848,Z6842,Z1848,Z1848⟩,Z2820,Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4154,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1210,Z5531,Z1210,Z1210⟩,⟨Z2212,(R Z7626 u64 64),Z2212,Z2212⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z285,Z4555,Z285,Z285⟩,⟨(R u84 Z1450 84),Z6136,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2435,(R Z7847 u64 64),Z2435,Z2435⟩,Z3378⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4844,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1645,Z6536,Z1645,Z1645⟩,(R u113 Z2616 113),Z3707⟩,⟨⟨(R u84 Z1018 84),(R (R Z5006 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1924,(R Z6979 u88 88),Z1924,Z1924⟩,(R (R Z2866 u40 40) u64 64),Z4006⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4334,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),Z5666,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2242,(R Z7679 u88 88),Z2242,Z2242⟩,Z3206⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4615,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u93 Z1490 93),Z6252,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2512 113),Z3500⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4916 u12 12) u76 76),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1725,(R Z6600 u64 64),Z1725,Z1725⟩,Z2731,Z3762⟩,⟨⟨(R u29 Z1044 29),(R (R Z5027 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,Z7130,Z1968,Z1968⟩,(R u113 Z2939 113),(R (R Z4051 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4408,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,(R Z5800 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2298 45),Z7735,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3293⟩,⟨⟨Z354,Z4696,Z354,Z354⟩,⟨(R u93 Z1527 93),(R Z6400 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2529 49),Z3564⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4966 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,Z6684,Z1815,Z1815⟩,Z2777,Z3826⟩,⟨⟨Z1119,(R (R Z5056 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u104 (R u103 Z2061 103) 104),Z7323,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R (R Z2998 u106 106) u124 124),(R (R Z4084 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4118 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1172,Z5448,Z1172,Z1172⟩,⟨Z2156,Z7586,Z2156,Z2156⟩,(R u60 Z3054 60)⟩,⟨⟨Z261,(R Z4528 u106 106),Z261,Z261⟩,⟨Z1409,Z6060,Z1409,Z1409⟩,⟨(R u45 Z2336 45),Z7818,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3335⟩,⟨⟨(R u65 Z447 65),(R (R Z4750 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6488 u88 88),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u49 Z2588 49),Z3644⟩,⟨⟨Z954,(R (R Z4991 u12 12) u76 76),Z954,Z954⟩,⟨Z1853,(R Z6855 u64 64),Z1853,Z1853⟩,(R u103 Z2827 103),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4174,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1217,Z5538,Z1217,Z1217⟩,⟨Z2219,(R Z7643 u88 88),Z2219,Z2219⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z290,Z4568,Z290,Z290⟩,⟨(R u29 Z1470 29),Z6164,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u104 Z2475 104),Z3395⟩,⟨⟨(R u79 Z555 79),Z4857,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6552,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u60 Z2633 60),Z3715⟩,⟨⟨(R u84 Z1025 84),(R (R Z5011 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1946 u40 40),Z7002,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u104 Z2872 104),(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4354,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1315,Z5697,Z1315,Z1315⟩,⟨Z2247,(R (R Z7684 u64 64) u88 88),Z2247,Z2247⟩,Z3211⟩,⟨⟨(R u79 Z328 79),(R Z4655 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u93 Z1497 93),(R Z6292 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2516 113),Z3527⟩,⟨⟨(R Z722 u77 77),(R (R Z4952 u12 12) u76 76),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1759 u106 106),Z6644,(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2749,Z3774⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7154,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R u60 Z2949 60),(R (R Z4064 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4431,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1359,Z5976,Z1359,Z1359⟩,⟨(R u45 Z2305 45),Z7749,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3304⟩,⟨⟨Z359,Z4719,Z359,Z359⟩,⟨(R u93 Z1531 93),Z6416,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2549 113),Z3578⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4970 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,(R Z6700 u64 64),Z1822,Z1822⟩,Z2783,Z3830⟩,⟨⟨(R Z1142 u88 88),Z5111,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z7509 u88 88),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R u60 Z3003 60),(R (R (R Z4094 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1196 u88 88),Z5472,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2160,Z7598,Z2160,Z2160⟩,(R u60 Z3061 60)⟩,⟨⟨Z268,Z4535,Z268,Z268⟩,⟨Z1413,Z6080,Z1413,Z1413⟩,⟨(R u109 Z2358 109),Z7825,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩,⟨⟨Z476,Z4802,Z476,Z476⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6508,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u113 Z2602 113),Z3654⟩,⟨⟨(R Z960 u20 20),(R (R Z4996 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1858,Z6894,Z1858,Z1858⟩,Z2840,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4183,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1224 u20 20),Z5577,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2230,(R Z7654 u88 88),Z2230,Z2230⟩,Z3158⟩,⟨⟨Z294,Z4583,Z294,Z294⟩,⟨(R u29 Z1475 29),Z6196,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2491 49),Z3471⟩,⟨⟨(R Z562 u76 76),(R (R Z4907 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6565 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u84 Z2661 84),Z3722⟩,⟨⟨(R u84 Z1035 84),(R (R Z5016 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u104 Z1954 104),Z7028,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u104 Z2880 104),Z4036⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4366,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1329,Z5739,Z1329,Z1329⟩,⟨(R u60 Z2254 60),Z7698,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u103 Z336 103),(R Z4671 u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1502 29),Z6364,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2520 113),Z3533⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R Z4956 u12 12) u76 76),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R Z1763 u106 106),Z6660,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2762,Z3800⟩,⟨⟨Z1096,(R (R Z5043 u12 12) u76 76),Z1096,Z1096⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7165,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z2965,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4470,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1370,Z5992,Z1370,Z1370⟩,⟨(R u109 Z2316 109),(R Z7753 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u16 Z367 16),(R (R Z4736 u12 12) u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1535 93),Z6436,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2553 113),Z3596⟩,⟨⟨(R Z905 u20 20),(R (R Z4975 u12 12) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1832,Z6724,Z1832,Z1832⟩,Z2787,Z3861⟩,⟨⟨(R Z1147 u88 88),Z5144,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z2071 104),Z7532,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3018,(R (R Z4099 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22093 ok22093)
