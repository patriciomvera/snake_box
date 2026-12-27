import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s33861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 57349) (lf 57349)) (node (lf 352291) (lf 1008918473160097859) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9297969756748374245422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 1130534362313244752) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205143287027277830) (lf 3440975) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538393350181) (lf 9297942718657935556624) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 9298122883533751631926) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1152996279988322312) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 9297942723055982067736) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1130511268005314572) (lf 1744981) (lf 1744981)) (node (lf 64329148440629) (lf 882787996242837526) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14429642899) (lf 1144003925751349272) (lf 14429642899) (lf 14429642899)) (node (lf 1007667) (lf 9297978754052024352796) (lf 1007667) (lf 1007667)) (node (lf 778267) (lf 1130537658029604902) (lf 778267) (lf 778267)) (node (lf 9445872513900345131196) (lf 101162049798200) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335435) (lf 3506479) (lf 1335435) (lf 1335435)) (node (lf 15369412773) (lf 1144031966183538774) (lf 15369412773) (lf 15369412773)) (node (lf 5839052807) (lf 9298077843139431333934) (lf 5839052807) (lf 5839052807)) (node (lf 1892515) (lf 1130534364192292972) (lf 1892515) (lf 1892515))) (node (node (lf 9814001136677395988491) (lf 3539287) (lf 9814001136677395988491) (lf 9814001136677395988491)) (node (lf 1062952877763674252) (lf 7527172381168909221904) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323533) (lf 9371954905720602493000) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429720636300764741676) (lf 9445480640251838119948) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12013707411) (lf 774698305241579536) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508531) (lf 8265042148516679974936) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470204565) (lf 1130511268542185492) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975260759) (lf 8707800041680603316260) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3825410069) (lf 1144000075715338268) (lf 3825410069) (lf 3825410069)) (node (lf 499757) (lf 9371900838335818137628) (lf 499757) (lf 499757)) (node (lf 1126021967398977738) (lf 130849266073627) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 70927023841377) (lf 1071964470836396100) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 7895891089861657165840) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874311) (lf 7822320306140008218676) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 7674476113383164837896) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720907) (lf 3514795) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040452263) (lf 9298122862643030704144) (lf 16040452263) (lf 16040452263)) (node (lf 1504262754990161994) (lf 9298167937122211463254) (lf 1504262754990161994) (lf 1504262754990161994)) (node (lf 8523735143) (lf 7305793435686459179020) (lf 8523735143) (lf 8523735143))) (node (node (lf 117108257235091) (lf 963877532305375248) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418967) (lf 9371954879332323426328) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511405016791359471638) (lf 137998776336406) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310421719) (lf 936849882931986480) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 828746454143238280) (lf 963877534318641198) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1130534360702631992) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 140746079141976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9666409167489918369799) (lf 3195205) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 12349374600) (lf 6641602564839673528336) (lf 12349374600) (lf 12349374600)) (node (lf 110514274869385) (lf 9372080995515052818484) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 7305739390291907379208) (lf 7986798663) (lf 7986798663))) (node (node (lf 7526974222789667537028) (lf 3285391) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308920467) (lf 6420241640352802766872) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556881) (lf 1130504670667014152) (lf 123709085556881) (lf 123709085556881)) (node (lf 15973843152) (lf 9445795892225754628108) (lf 15973843152) (lf 15973843152))) (node (node (lf 7822230220957683957892) (lf 783709902542848024) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107974297) (lf 7822203199355556839452) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348809) (lf 137999715991588) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024123) (lf 129749620555824) (lf 1024123) (lf 1024123))) (node (node (lf 990895282651824268) (lf 1144014369366499382) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 466993) (lf 9371864818334892130348) (lf 466993) (lf 466993)) (node (lf 1843423) (lf 1153029265336860699) (lf 1843423) (lf 1843423)) (lf 3457297)))) (node (node (node (node (lf 548871) (lf 3309863) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 1144026468625399884) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 7822239238048180518958) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 16845176920) (lf 942181) (lf 942181))) (node (node (lf 10268778631) (lf 3342675) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 7822230214356251344912) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 9372080996614564446262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 7305577262904345001996) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398537) (lf 3441023) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025317) (lf 7896017195049270280216) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 137998105378828) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662549) (lf 891802890870849572) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026202252887867526) (lf 819744752848519196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 7896107269240841109532) (lf 1548467) (lf 1548467)) (node (lf 614427) (lf 138001057775664) (lf 614427) (lf 614427)) (node (lf 2089087) (lf 9076861034940148318264) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1144037459110920259) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044231) (lf 9298113871936450363438) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990819) (lf 1130538762238869612) (lf 1990819) (lf 1990819))) (node (node (lf 1400971) (lf 3359067) (lf 1400971) (lf 1400971)) (node (lf 26941189349415) (lf 9298059812248247402512) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132676) (lf 9298113888429124780108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 936825693676109836) (lf 16980484325) (lf 16980484325))) (node (node (lf 945853788350218387) (lf 819744752043212816) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424633159703) (lf 7896125281440327368728) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 1130533258775068692) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975031351) (lf 9445669804630327558180) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3825410057) (lf 900814494413422636) (lf 3825410057) (lf 3825410057)) (node (lf 4094074909) (lf 9298167905236374257692) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 135247849455643) (lf 8389402717) (lf 8389402717)) (node (lf 17249067261) (lf 936857580050448454) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360903) (lf 6346382602065745772560) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 9371846808334429126708) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 5534689829625983565832) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093899) (lf 3309923) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189365777) (lf 9372080975723843518480) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436448841) (lf 137998641618964) (lf 5436448841) (lf 5436448841)) (node (lf 17114718443) (lf 9445615748240659480588) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339658901) (lf 1134996725959720976) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 6715389547731715719196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 1130537656955863062) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372058511608756486326) (lf 107759119401008) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 221203) (lf 1144009971319988270) (lf 221203) (lf 221203)) (node (lf 4228309039) (lf 9371756731943835041836) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 1153059505665212472) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 9076870070726705397868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 3154468875) (lf 7822194185559232315408) (lf 3154468875) (lf 3154468875)) (node (lf 936859236700815496) (lf 9298059833138968330294) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911047) (lf 7674728314962298044424) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980976582788) (lf 3252619) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31339638579221) (lf 7822194189957278826520) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206673) (lf 74772696489992) (lf 15101206673) (lf 15101206673)) (node (lf 7986913395) (lf 1153002877057630228) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256632912558071889926) (lf 819738699561877528) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639129) (lf 9371729701549977747484) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 1130538757407031332) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072827) (lf 1108016358136594480) (lf 2072827) (lf 2072827))) (node (node (lf 6509797401) (lf 954873077803057219) (lf 6509797401) (lf 6509797401)) (node (lf 11806492702015303909424) (lf 8265105209906579554348) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 1843297) (lf 108859906261062) (lf 1843297) (lf 1843297)) (lf 3424537)))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 1135023662652096579) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 9371765740242601426990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 135247849783323) (lf 1892581) (lf 1892581))) (node (node (lf 10268778629) (lf 3473749) (lf 10268778629) (lf 10268778629)) (node (lf 95119232770189) (lf 9371756716550672252944) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 7896161336625625464904) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 738667307924226060) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 89620398759960) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 7527091320773662916632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 1130538755796418572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549845) (lf 7674674287159932289060) (lf 16980549845) (lf 16980549845))) (node (node (lf 48929945346069) (lf 918820090991370268) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 7822338307344378200092) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 108856349163547) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186097745982) (lf 891820485338775620) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483101701) (lf 3473717) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199943) (lf 5756068777307456864272) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 9371909855430677545006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 1130538762373087342) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217674763) (lf 3490139) (lf 42334217674763) (lf 42334217674763)) (node (lf 11142112670088899674150) (lf 8265060158517142978576) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 8707854107422429315212) (lf 9371954907919625748556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 1107962482066325516) (lf 16980484269) (lf 16980484269))) (node (node (lf 29139004497941) (lf 900827137522073616) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 7896161310237346398232) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254343) (lf 1153059503249293332) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 882796790993518630) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252196339615170568) (lf 963864884029186092) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389107741) (lf 6715398563727063498796) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 1130512370469748792) (lf 6241820701) (lf 6241820701)) (node (lf 17249067233) (lf 1098987168514900038) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 7379400270195359711248) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745221) (lf 9371864822732938641460) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099008066820014244) (lf 675614716802023432) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95118293082253) (lf 3260777) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 6715317487938654404632) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 138005084799003) (lf 5436416017) (lf 5436416017)) (node (lf 17114718383) (lf 9445624755439914237964) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136316053) (lf 1143993478645571600) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 7895981168451274506268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 1130494776941264932) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17248985273) (lf 108857557303344) (lf 17248985273) (lf 17248985273))) (node (node (lf 85837127663780156267462668) (lf 1008905283517022260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 9297978762848117375020) (lf 1564855) (lf 1564855)) (node (lf 6510338135) (lf 1130517868833275972) (lf 6510338135) (lf 6510338135)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3375437) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 9371720687753653223440) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 8265060179407863906358) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 7674737322161552801800) (lf 15503777959) (lf 15503777959))) (node (node (lf 1433739) (lf 3187075) (lf 1433739) (lf 1433739)) (node (lf 64325255864357) (lf 9371720692151699734552) (lf 64325255864357) (lf 64325255864357)) (node (lf 7718232147) (lf 1130534357481406472) (lf 7718232147) (lf 7718232147)) (node (lf 16443662547) (lf 882786897804951572) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 954846689523949592) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515673) (lf 7896017197248293535772) (lf 1515673) (lf 1515673)) (node (lf 12691760790363645214744) (lf 1130504672680280102) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2072701) (lf 882806689014251576) (lf 2072701) (lf 2072701))) (node (node (lf 204817) (lf 1008916280780783688) (lf 204817) (lf 204817)) (node (lf 680003) (lf 9371954890327439704108) (lf 680003) (lf 680003)) (node (lf 8657838169) (lf 1130534361642156102) (lf 8657838169) (lf 8657838169)) (lf 3473693)))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 1008923970718318659) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 9298059828740921819182) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 138004682096744) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 3408215) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 7896026197850478526480) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 8265105225299742343240) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792429645) (lf 738667310608580620) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1204243) (lf 878285499884830736) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 9297978751853001097240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 81367081902100) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443416757) (lf 7674737337554715590692) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759301641) (lf 1008895937198424092) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 9371864809538799108124) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 16845045808) (lf 2056415) (lf 2056415)) (node (lf 9445881521099733975230) (lf 936856481612562500) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 6715299469142098378768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 7379517383576880857140) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 1153059509825962102) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143932933) (lf 3408225) (lf 42333143932933) (lf 42333143932933)) (node (lf 11142328850567662002214) (lf 8265096187314162008080) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449698375) (lf 9371909876321398472788) (lf 7449698375) (lf 7449698375)) (node (lf 139104127393965) (lf 828739304229896204) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801187861) (lf 954870333050617872) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 8265105198911463276568) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 828744798566572054) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783927) (lf 1153012772662607910) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715094446217) (lf 900815593925050414) (lf 101715094446217) (lf 101715094446217)) (node (lf 12684992669) (lf 7895990184446622285868) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 101162049536027) (lf 15101305045) (lf 15101305045)) (node (lf 17249050849) (lf 1098992666073038928) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 4764803079) (lf 4764803079)) (node (lf 12349391012) (lf 8264843985735028801552) (lf 12349391012) (lf 12349391012)) (node (lf 48933703852041) (lf 8265105214304626065460) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 936823494652854280) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093893) (lf 3178861) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 7895909108658213191704) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632368042000) (lf 1130494775062216712) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040960209) (lf 1152998479011446796) (lf 16040960209) (lf 16040960209))) (node (node (lf 6641530511650192507012) (lf 878287699444989976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825655833) (lf 6641611578635998052380) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 1130511269615927332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16510779576) (lf 114355115524144) (lf 16510779576) (lf 16510779576))) (node (node (lf 103364630315148) (lf 918841538581725238) (lf 103364630315148) (lf 103364630315148)) (node (lf 2089151) (lf 9371846803936382615596) (lf 2089151) (lf 2089151)) (node (lf 8523604055) (lf 1130533261996294212) (lf 8523604055) (lf 8523604055)) (lf 3293449))) (node (node (node (lf 40133852274697) (lf 3490125) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 7527055287578597376016) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 8265096208204882935862) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 936823495189987336) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1140957193) (lf 3416479) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 7527055291976643887128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 1130493675819008012) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 9076861015148939018260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429659287) (lf 1008889885857701912) (lf 14429659287) (lf 14429659287)) (node (lf 516139) (lf 7527091322972686172188) (lf 516139) (lf 516139)) (node (lf 761931) (lf 137999850078246) (lf 761931) (lf 761931)) (node (lf 114852675792889672658288700) (lf 9002902921859335503928) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1297089471120080912) (lf 954875276826345539) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 1728707) (lf 7527082325669036064814) (lf 1728707) (lf 1728707)) (node (lf 141302345474257) (lf 1153059506604736582) (lf 141302345474257) (lf 141302345474257)) (lf 3178789))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 417827) (lf 1135019264605519939) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 9371756733043346669614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140752589668560) (lf 1130537660848177232) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9740205143287027277828) (lf 3457359) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 26941055082509) (lf 9371729694952907980816) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9371909859828724056118) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 9076861008551869251592) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44533509398541) (lf 3359103) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573461) (lf 9371729699350954491928) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 1130512367516958732) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329300533) (lf 1153003976569585686) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159239) (lf 1143997876692082712) (lf 12282159239) (lf 12282159239)) (node (lf 352283) (lf 9371765730346996776988) (lf 352283) (lf 352283)) (node (lf 680011) (lf 1130538757541249062) (lf 680011) (lf 680011)) (node (lf 9445872513900345000124) (lf 1071957873766629432) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597579) (lf 3522863) (lf 1597579) (lf 1597579)) (node (lf 15369281669) (lf 1135030262339436640) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821732469624815622) (lf 9371864819434403758126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 1130537662727225452) (lf 1990891) (lf 1990891))) (node (node (lf 1155211) (lf 3178841) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 7822320286348798918672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 9372081006510169096264) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484331) (lf 828739301008605196) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161191059) (lf 783705504496336912) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 9298059816646293913624) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 1130512368053829652) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975260727) (lf 8781587017975575740452) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5972893717) (lf 783720897659125804) (lf 5972893717) (lf 5972893717)) (node (lf 499741) (lf 8265105201110486532124) (lf 499741) (lf 499741)) (node (lf 1810525) (lf 138004682096688) (lf 1810525) (lf 1810525)) (node (lf 8658083965) (lf 1098986069003272260) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 11074084997) (lf 11074084997)) (node (lf 12282290311) (lf 8264825971336519286800) (lf 12282290311) (lf 12282290311)) (node (lf 44535120453641) (lf 7896107282434980642868) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 630578720528236552) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 3539297) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040583343) (lf 9371909838938003128336) (lf 16040583343) (lf 16040583343)) (node (lf 1504262754990161990) (lf 9371954913417183887446) (lf 1504262754990161990) (lf 1504262754990161990)) (node (lf 69826438291503) (lf 882782498684698636) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626131) (lf 1008895936393117712) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505322663) (lf 9372080980121890029592) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 137998776467478) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310421687) (lf 1107986671322202160) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101165338640520) (lf 1008901984982138926) (lf 101165338640520) (lf 101165338640520)) (node (lf 516151) (lf 7822230229749414133804) (lf 516151) (lf 516151)) (node (lf 16980353237) (lf 1098979471933243419) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 1108015258624950360) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 3260741) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 6715389541134645952528) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 7822320307239519846454) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 828737104132898824) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 6641602569237720039448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432081) (lf 1130511267736879112) (lf 14027432081) (lf 14027432081)) (node (lf 140753462198480) (lf 675621313871790100) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 7822230220957885309060) (lf 810737553325326360) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639157) (lf 7895990175650529263644) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 1130533259848810532) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040507) (lf 140746079010864) (lf 1040507) (lf 1040507))) (node (node (lf 1564823) (lf 918844286085726280) (lf 1564823) (lf 1564823)) (node (lf 8657510449) (lf 8265096202707324796972) (lf 8657510449) (lf 8657510449)) (node (lf 17114587351) (lf 1153059506470518852) (lf 17114587351) (lf 17114587351)) (lf 3195157)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 963886874261880899) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 7896026214343152943150) (lf 125908377247941) (lf 125908377247941)) (node (lf 827459) (lf 138004547862616) (lf 827459) (lf 827459))) (node (node (lf 84122371432581) (lf 3375445) (lf 84122371432581) (lf 84122371432581)) (node (lf 90671650296583557193433100) (lf 7896017190651223769104) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344237589254090412032012) (lf 7822338331533634011208) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 9445399575458545303564) (lf 16040943819) (lf 16040943819))) (node (node (lf 5436219409) (lf 3473791) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 8264952076524132401176) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 1130533258238197772) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662517) (lf 936838887815643172) (lf 16443662517) (lf 16443662517))) (node (node (lf 1253401) (lf 819740898585133084) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 8265042150715703230492) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 107756703318043) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70927023792239) (lf 9445840952411284226104) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 1144052854756982908) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575462789314) (lf 9371900848231422787630) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1597603) (lf 1153051255569743899) (lf 1597603) (lf 1597603))) (node (node (lf 1663115) (lf 3391835) (lf 1663115) (lf 1663115)) (node (lf 61026184060971) (lf 9371846788543219826704) (lf 61026184060971) (lf 61026184060971)) (node (lf 8117504253868195217548) (lf 9371900864724097204300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 76971719917580) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 878301992559493136) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 8265060162915189489688) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 1130534358286712852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086116386390102) (lf 90166933520420) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5972893705) (lf 918828892922937388) (lf 5972893705) (lf 5972893705)) (node (lf 8389107765) (lf 9371954881531346681884) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 138005219033136) (lf 6510321693) (lf 6510321693)) (node (lf 17249067261) (lf 936857581124190278) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 6420169578360718196752) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 7822338320538517733428) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 6789068426640514777096) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720901) (lf 3178857) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719377) (lf 6346382606463792283672) (lf 3288719377) (lf 3288719377)) (node (lf 6510223437) (lf 137999849668635) (lf 6510223437) (lf 6510223437)) (node (lf 16040943791) (lf 891789697939456012) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525703317) (lf 1134986279256612880) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 7379472334386467536924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1130538756467507222) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249001717) (lf 1071964470836232240) (lf 17249001717) (lf 17249001717))) (node (node (lf 221195) (lf 900818886352863267) (lf 221195) (lf 221195)) (node (lf 8523341879) (lf 7822239236948668891180) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 891820483057057819) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 9076897092324469669996) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 3260743) (lf 1237127) (lf 1237127)) (node (lf 7181033515) (lf 7895981161854204739600) (lf 7181033515) (lf 7181033515)) (node (lf 110514207752328) (lf 9371846809433940754486) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911015) (lf 882780299661443080) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187979) (lf 3309943) (lf 1187979) (lf 1187979)) (node (lf 29140480991253) (lf 7895981166252251250712) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229187940496) (lf 137997836812296) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986896947) (lf 828743701202665492) (lf 7986896947) (lf 7986896947))) (node (node (lf 10256777027746147745798) (lf 900827138058944536) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 7379508363183486566428) (lf 12416622745) (lf 12416622745)) (node (lf 48933972287513) (lf 1153059504323035172) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089211) (lf 1153056753127964720) (lf 2089211) (lf 2089211))) (node (node (lf 237585) (lf 954873085252239432) (lf 237585) (lf 237585)) (node (lf 565315) (lf 9298122878036193493036) (lf 565315) (lf 565315)) (node (lf 6510338137) (lf 138001997561926) (lf 6510338137) (lf 6510338137)) (lf 3375389)))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1335429) (lf 1335429)) (node (lf 10773348927599370608674) (lf 1135023667417153620) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412634141899923931268) (lf 7527172397661583638574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 138005219033176) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3490133) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 7379517363785671557136) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 8265096218100487585864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 7231862344203410636812) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14026940553) (lf 123156241842243) (lf 14026940553) (lf 14026940553)) (node (lf 9002857885867424759972) (lf 7822239225953552613400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 1153059502712422412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549813) (lf 8781478931584518651940) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910025) (lf 954848888547205148) (lf 1677910025) (lf 1677910025)) (node (lf 2056383) (lf 7896125283639350624284) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 108859906113584) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 9002902928456405270596) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3506485) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 6346364587667236257808) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 9298167915131978907694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 1153059509289091182) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 3539291) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 9298077826646756917264) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 9372081008709192351820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 1152998479011119116) (lf 15906480301) (lf 15906480301))) (node (node (lf 46731190542357) (lf 918813493921603600) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 8265096191712208519192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 1130493676490096662) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 882796792335859750) (lf 16577880247) (lf 16577880247))) (node (node (lf 84122774184073) (lf 1008900885470511148) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 7379481350381815316524) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1130517868027969592) (lf 8389369933) (lf 8389369933)) (node (lf 17249067233) (lf 1153030364848652358) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 12416508041) (lf 7526974222785304559632) (lf 12416508041) (lf 12416508041)) (node (lf 48933166948361) (lf 8265096207105371308084) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 7674584199774221926408) (lf 1892455) (lf 1892455))) (node (node (lf 112710479126669) (lf 3309929) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 7379400274593406222360) (lf 3691421747) (lf 3691421747)) (node (lf 6510223377) (lf 1130480481410842632) (lf 6510223377) (lf 6510223377)) (node (lf 140203773452463) (lf 8707800028486463782924) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626117) (lf 1144021517400522768) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 90163174998043) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17181884660) (lf 108858631045168) (lf 17181884660) (lf 17181884660))) (node (node (lf 103914386137229) (lf 1008905279020490804) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 107758045659163) (lf 794719) (lf 794719)) (lf 3424519))) (node (node (node (lf 13355901063) (lf 3391821) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 6641611572038928285712) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 9298077847537477845046) (lf 630859) (lf 630859)) (node (lf 1108016365720617126) (lf 891787498916200456) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 64325255864341) (lf 6641611576436974796824) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151123) (lf 1130537656016338952) (lf 5839151123) (lf 5839151123)) (node (lf 16443662515) (lf 891794095985967124) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 963853888912908312) (lf 118207768879251) (lf 118207768879251)) (node (lf 499739) (lf 8264952078723155656732) (lf 499739) (lf 499739)) (node (lf 12691792317210438467608) (lf 1130511269750145062) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 70926889558125) (lf 9445615772429915291704) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6509764625) (lf 1135017065582231619) (lf 6509764625) (lf 6509764625)) (node (lf 1614019) (lf 9372080991117006307372) (lf 1614019) (lf 1614019)) (node (lf 8657838161) (lf 1130537660177088582) (lf 8657838161) (lf 8657838161)) (lf 3490077)))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 1135024762163740739) (lf 11611185285) (lf 11611185285)) (node (lf 5839069255) (lf 9371846805035894243374) (lf 5839069255) (lf 5839069255)) (node (lf 1925351) (lf 138005084799080) (lf 1925351) (lf 1925351))) (node (node (lf 13490069641) (lf 3424599) (lf 13490069641) (lf 13490069641)) (node (lf 846771849111306380) (lf 8264961079325340647440) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 9298122893429356281928) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930162339885) (lf 738667311682322444) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1543675923) (lf 734172510832263184) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 9371765728147973521432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 81372115238932) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 8707755005684329529380) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48929945346057) (lf 1008892084880957468) (lf 48929945346057) (lf 48929945346057)) (node (lf 1126004373065187498) (lf 7896161312436369653788) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728715) (lf 16845176880) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 9002947964452679057476) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 7379382255796850196496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 8264961099116549947444) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 6124949611188743929864) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217674757) (lf 3440993) (lf 42334217674757) (lf 42334217674757)) (node (lf 11142328850567594852390) (lf 9298113855443775946768) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449862215) (lf 9298167936022699835476) (lf 7449862215) (lf 7449862215)) (node (lf 9298226494919463764140) (lf 8707691942095406694412) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 83418980732527781374738436) (lf 963849490866135056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 9298122867041077215256) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 1130504671606538262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 9076861025044543668262) (lf 16577781975) (lf 16577781975))) (node (node (lf 828746454143238280) (lf 918829986596020270) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091053) (lf 8264925065921484406828) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 138001058168888) (lf 15101305037) (lf 15101305037)) (node (lf 2105569) (lf 9076861048134287851600) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 2617434119) (lf 2617434119)) (node (lf 11141415048) (lf 9297861653864642740240) (lf 11141415048) (lf 11141415048)) (node (lf 57729796874249) (lf 9371909858729212428340) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 74772696662024) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 3195245) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 8264843990133075312664) (lf 16308936883) (lf 16308936883)) (node (lf 14027432137) (lf 74770012135432) (lf 14027432137) (lf 14027432137)) (node (lf 17248936145) (lf 1062926485121990668) (lf 17248936145) (lf 17248936145))) (node (node (lf 7822122132367603810436) (lf 774708756306296856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639449) (lf 6715398554930970476572) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348821) (lf 1130512369127571492) (lf 53332287348821) (lf 53332287348821)) (node (lf 17181884600) (lf 1062963868517138480) (lf 17181884600) (lf 17181884600))) (node (node (lf 120956816359564) (lf 954870335600754742) (lf 120956816359564) (lf 120956816359564)) (node (lf 516145) (lf 7822338316140471222316) (lf 516145) (lf 516145)) (node (lf 1040479) (lf 1130534361507938372) (lf 1040479) (lf 1040479)) (lf 3326217))) (node (node (node (lf 9739988966106397196292) (lf 3539277) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 7822203192758487072784) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 9298113876334496874550) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760200) (lf 936823496263729160) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26939175837705) (lf 3441021) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593337364) (lf 7822203197156533583896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 1130494775330652172) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 7674584207470803320854) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 1008913529116033048) (lf 100615582834823) (lf 100615582834823)) (node (lf 516123) (lf 7822239228152575868956) (lf 516123) (lf 516123)) (node (lf 1007709) (lf 137999850209318) (lf 1007709) (lf 1007709)) (node (lf 114852675792889672121417788) (lf 9076689898154307928120) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1335331) (lf 954875284275494988) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 7822230230848925761582) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 138002668650576) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195173))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 548869) (lf 548869)) (node (lf 1351843) (lf 1135019269370642508) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 7379517380278345973806) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589652176) (lf 1130538760359821392) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 84122371432583) (lf 3539279) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416805) (lf 7379508356586416799760) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 9298167919530025418806) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 6051198665889813790732) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288473609) (lf 3383707) (lf 3288473609) (lf 3288473609)) (node (lf 103916265447589) (lf 7379508360984463310872) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133264076869) (lf 1130517865075179532) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329169461) (lf 9076861016248450646038) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 774708756574732316) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558540946620442) (lf 7527172387765978988572) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007699) (lf 1153059504457252902) (lf 1007699) (lf 1007699)) (node (lf 9445872513899808129212) (lf 1153022668267257912) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 1135030259721961539) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 7896161322331974303790) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 1108015258624950299) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3211609) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763625100) (lf 7896107262643771342864) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 7896161338824648720460) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 882782497342357516) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013723795) (lf 810727102260609040) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 9371846792941266337816) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 137998642118676) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 65428660084791) (lf 9002947946860493013028) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 31337759285257) (lf 810742501865848876) (lf 31337759285257) (lf 31337759285257)) (node (lf 1024061) (lf 9298122869240100470812) (lf 1024061) (lf 1024061)) (node (lf 6510321749) (lf 134148203610139) (lf 6510321749) (lf 6510321749)) (node (lf 8658083937) (lf 1153029265337024580) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 9297843639466133225488) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745223) (lf 8265042163909842763828) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 8707493781512778776584) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260774) (lf 9298167898639304491024) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1504262754990112838) (lf 9372081014206750490710) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 8523735087) (lf 882782499758440460) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525670547) (lf 1008885487811190800) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 6420241642551826022428) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 1130533258909286422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310323415) (lf 891820483057057840) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 101165338624136) (lf 1008901980485607470) (lf 101165338624136) (lf 101165338624136)) (node (lf 516143) (lf 7896017206044386557996) (lf 516143) (lf 516143)) (node (lf 14832803997) (lf 1130537659237564472) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 1153056753127964760) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 7379472327789397770256) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 7896107283534492270646) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 828737105206640648) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980976582794) (lf 3473779) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 7379472332187444281368) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 1130512367248523272) (lf 15101206729) (lf 15101206729)) (node (lf 17181819088) (lf 7674584206371291693076) (lf 17181819088) (lf 17181819088))) (node (node (lf 1237015) (lf 810731500307120152) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 8264925057125391384604) (lf 12416639129) (lf 12416639129)) (node (lf 48934106505241) (lf 1130534359360454692) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007731) (lf 140746079141936) (lf 1007731) (lf 1007731))) (node (node (lf 14899724438) (lf 918844288233209928) (lf 14899724438) (lf 14899724438)) (node (lf 1056825) (lf 9298113870836938735660) (lf 1056825) (lf 1056825)) (node (lf 1827031) (lf 1130517868967493702) (lf 1827031) (lf 1827031)) (lf 3162391)))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 963886881576763476) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 8264961095818015064110) (lf 117111747289221) (lf 117111747289221)) (node (lf 942187) (lf 138004682096728) (lf 942187) (lf 942187))) (node (node (lf 9731907717) (lf 3391829) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238059478307651620) (lf 8264952072126085890064) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827885064449117683724) (lf 8265060189303468556360) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 675616913140924428) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605734408) (lf 3506559) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103915996881045) (lf 9371756720948718764056) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995510293) (lf 1130534357749841932) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576213) (lf 90165859450916) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1677910037) (lf 900805692213452828) (lf 1677910037) (lf 1677910037)) (node (lf 2056381) (lf 9298059818845317169180) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 107760394469424) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186634747998) (lf 7674737355146901635140) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 1144052852273938499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 8265105211006091182126) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 1153059509154873452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3440987) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 7822338300747308433424) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 8265105227498765598796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 76972793659404) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004465171) (lf 900809545336029200) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 9298077831044803428376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653250196) (lf 1130537656821645332) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798700558169410289718) (lf 1062939679261392932) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5973155865) (lf 918828887084392492) (lf 5973155865) (lf 5973155865)) (node (lf 4094009373) (lf 9372080982320913285148) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 140754333728816) (lf 6241820749) (lf 6241820749)) (node (lf 141304359002337) (lf 9002947965552190685254) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 6641530507245635469328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 7896125296833490157620) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 666607517547266056) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3211625) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 6420169582758764707864) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 16845176859) (lf 5436448785) (lf 5436448785)) (node (lf 17114718439) (lf 891789699013197836) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516071190661) (lf 1135014318145765392) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 7527046286976412385308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1153003976569085974) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896633) (lf 1098986069003108400) (lf 16577896633) (lf 16577896633))) (node (node (lf 1286173) (lf 918833285130903604) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 7896026213243641315372) (lf 8523341871) (lf 8523341871)) (node (lf 9298167940976408625308) (lf 891820486613844036) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3482023))) (node (node (node (lf 1368199) (lf 3293511) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 8264916043329066860560) (lf 11745468587) (lf 11745468587)) (node (lf 114362699792520) (lf 7822338321638029361206) (lf 114362699792520) (lf 114362699792520)) (node (lf 16577781959) (lf 882780300735184904) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187975) (lf 3342711) (lf 1187975) (lf 1187975)) (node (lf 64324987412517) (lf 8264916047727113371672) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 137997836943368) (lf 1728595) (lf 1728595)) (node (lf 111830139851395719213236274) (lf 7305793440084505690132) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 84023517546404981246148614) (lf 918823944382414872) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515701) (lf 7527082315773431414812) (lf 1515701) (lf 1515701)) (node (lf 53332287234073) (lf 91262686642203) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056435) (lf 7305793459875714990136) (lf 2056435) (lf 2056435))) (node (node (lf 6509797393) (lf 963880284506996808) (lf 6509797393) (lf 6509797393)) (node (lf 581699) (lf 9371909854331165917228) (lf 581699) (lf 581699)) (node (lf 6510321745) (lf 138001997692998) (lf 6510321745) (lf 6510321745)) (lf 3391773)))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 1144030862041055299) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670170696942895236) (lf 7896107279136445759534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 140754333728856) (lf 1990885) (lf 1990885))) (node (node (lf 13490004101) (lf 3539285) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125901) (lf 7527091316375616405520) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 9298113886230101524552) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478765) (lf 7305649320498383061004) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114908697043081) (lf 734170311808974864) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759956) (lf 7896026202248525037592) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 1130493676355878932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 7674728330355460833316) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410071) (lf 963856087936163868) (lf 3825410071) (lf 3825410071)) (node (lf 1466539) (lf 8265060165114212745244) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 138001997414448) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106334) (lf 9445624786226239815748) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 6420151563962208682000) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 9371954891426951331886) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1153055653616320539) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328842871013457958) (lf 9371864802941729341456) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 5436432455) (lf 8265105231896812109908) (lf 5436432455) (lf 5436432455)) (node (lf 139104127590605) (lf 7231952416195958210572) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801155093) (lf 918841536031588368) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 9298113859841822457880) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254295) (lf 1130494776001740822) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783975) (lf 891803991590617126) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094462613) (lf 1008900880973979692) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058205) (lf 7527055302971760164908) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 101160975794203) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 9076861042636729712710) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1543577607) (lf 3375425) (lf 1543577607) (lf 1543577607)) (node (lf 12416491657) (lf 7822122127965194256400) (lf 12416491657) (lf 12416491657)) (node (lf 57729259970569) (lf 9298113875234985246772) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 882780298319101960) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552868493) (lf 3342697) (lf 112711552868493) (lf 112711552868493)) (node (lf 7717969971) (lf 7526974227183351070744) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395977) (lf 1130485978969063432) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983726) (lf 76972793987084) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670533) (lf 734172511369134104) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655861) (lf 9297933718055750565916) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 137999715532836) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753999134904) (lf 1062958370958917680) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 121506572181645) (lf 1144013269854871604) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 8265042159511796252716) (lf 1564847) (lf 1564847)) (node (lf 8523620447) (lf 138001863344196) (lf 8523620447) (lf 8523620447)) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3440973) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 6715398548333900709904) (lf 15772016811) (lf 15772016811)) (node (lf 876619) (lf 9371864823832450269238) (lf 876619) (lf 876619)) (node (lf 1621353597059760200) (lf 891787499989942280) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95667176423558) (lf 3375485) (lf 95667176423558) (lf 95667176423558)) (node (lf 64324987297813) (lf 6715398552731947221016) (lf 64324987297813) (lf 64324987297813)) (node (lf 102158438002440724053245970) (lf 1130538755527983112) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 891794097059708948) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893319) (lf 1008889885857439768) (lf 10268893319) (lf 10268893319)) (node (lf 1007677) (lf 9371756723147742019612) (lf 1007677) (lf 1007677)) (node (lf 12691792317210304249880) (lf 1130512369261789222) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 114852675792889672658419804) (lf 891813887195267128) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 794649) (lf 1135017070347386952) (lf 794649) (lf 794649)) (node (lf 1630403) (lf 6715425586424339398702) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095537232) (lf 1130538759688732742) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3522845)))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 1135024766928781398) (lf 15369347237) (lf 15369347237)) (node (lf 4899528711) (lf 7896125293534955274286) (lf 4899528711) (lf 4899528711)) (node (lf 1990887) (lf 138005219033192) (lf 1990887) (lf 1990887))) (node (node (lf 13490135177) (lf 3473751) (lf 13490135177) (lf 13490135177)) (node (lf 1062952877763674276) (lf 9297978747454954586128) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 9371909869724328706120) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 8707601870102859120652) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5570224147) (lf 702640711203520528) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 7527172385566955733016) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 137998641790996) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 936838888352776228) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48932092846103) (lf 1134992876326379548) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 8265096193911231774748) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 129749620228123) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 107759119564868) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630814725) (lf 3473719) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 7526956208386795044880) (lf 12282355879) (lf 12282355879)) (node (lf 40136939708425) (lf 9371765743541136310324) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 630578717843881992) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217805837) (lf 3473761) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 9371900831738748370960) (lf 11745452199) (lf 11745452199)) (node (lf 12322920488879407054918) (lf 9371954912317672259668) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1957999) (lf 8781478918390379118604) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 963859940119330832) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669463) (lf 9371909843336049639448) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 1130511268676403222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781943) (lf 882806686598234160) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122707067016) (lf 954858784151855150) (lf 84122707067016) (lf 84122707067016)) (node (lf 16980091037) (lf 9371729710346070769708) (lf 16980091037) (lf 16980091037)) (node (lf 16980386013) (lf 1062950674377408539) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 129749620686936) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 101166211170440) (lf 9371648630159615164432) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745161) (lf 9298167918430513791028) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 74773770403848) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 3244397) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 9297861658262689251352) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 74775045472264) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248919761) (lf 1152998479011577868) (lf 17248919761) (lf 17248919761))) (node (node (lf 7822230220957885309074) (lf 774702703288090648) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405154423445291032) (lf 7379481341585722294300) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 48934106603593) (lf 1130517866685792292) (lf 48934106603593) (lf 48934106603593)) (node (lf 17181868216) (lf 1153035862406725680) (lf 17181868216) (lf 17181868216))) (node (node (lf 120958896808084) (lf 1008906383028650038) (lf 120958896808084) (lf 120958896808084)) (node (lf 1056831) (lf 8265060173910305767468) (lf 1056831) (lf 1056831)) (node (lf 15101321431) (lf 1130537660042870852) (lf 15101321431) (lf 15101321431)) (lf 3391755))) (node (node (node (lf 9740205138888510980100) (lf 3359055) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 7895990169053459496976) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053954476615417994) (lf 9371900852629469298742) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 197919140266056) (lf 74773770731528) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 44531361882121) (lf 3473789) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593222676) (lf 7895990173451506008088) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 137998104920076) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415253) (lf 882787994900496406) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118207768879239) (lf 1134996726496591896) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 7896026204447548293148) (lf 417835) (lf 417835)) (node (lf 761883) (lf 1130533259983028262) (lf 761883) (lf 761883)) (node (lf 114852565098911132447113276) (lf 936849883469054008) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 963882476215304259) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 7896017207143898185774) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095056) (lf 138002668781648) (lf 123709958095056) (lf 123709958095056)) (lf 3227941))))) (node (node (node (node (node (lf 90119) (lf 3260711) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 1144026463994478659) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 7527091332868290822190) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 1153059507275825232) (lf 843877) (lf 843877))) (node (node (lf 9731907719) (lf 3244369) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416781) (lf 7527082309176361648144) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 9371954895824997842998) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 666609713886167052) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435957257) (lf 3408255) (lf 5435957257) (lf 5435957257)) (node (lf 101716973625493) (lf 7527082313574408159256) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 137998105247756) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549875) (lf 7674593222366639472676) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 783712101566103580) (lf 14429905047) (lf 14429905047)) (node (lf 1564861) (lf 7822320292945868685340) (lf 1564861) (lf 1564861)) (node (lf 679963) (lf 101163324604464) (lf 679963) (lf 679963)) (node (lf 9335178535360133824700) (lf 1071957873766760504) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 1144037461594194016) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 8265096203806836424750) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 1108015258960576620) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3277145) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 8265042144118633463824) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 8265096220299510841420) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 891789696731316236) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 878300893047848976) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 7822338305145354944536) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 137998642249748) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975162423) (lf 9076734923155465437220) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 48929945329673) (lf 810742495423397932) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 9371909845535072895004) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 138005084799024) (lf 6510321741) (lf 6510321741)) (node (lf 8658067553) (lf 9076861041537218084932) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 9371630615761105649680) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964745) (lf 9298059832039456702516) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 9445363544462503018504) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049483) (lf 3195235) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719405) (lf 9371954874934276915216) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 9372081019704308629600) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182190) (lf 8707745985290935238668) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 86321931657349) (lf 1008913528579162128) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 6641602571436743295004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1130534358420930582) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 107758045659184) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 237595) (lf 1135002771931029550) (lf 237595) (lf 237595)) (node (lf 1040447) (lf 8264952087519248678956) (lf 1040447) (lf 1040447)) (node (lf 16980353229) (lf 1130538758749208632) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 1108015258624950376) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 7181017131) (lf 7527046280379342618640) (lf 7181017131) (lf 7181017131)) (node (lf 114362699792580) (lf 8265042165009354391606) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577847527) (lf 7305793433487435923464) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980775231620) (lf 3162487) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638579237) (lf 7527046284777389129752) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027399313) (lf 1130517864806744072) (lf 14027399313) (lf 14027399313)) (node (lf 17181802704) (lf 882786895388868628) (lf 17181802704) (lf 17181802704))) (node (node (lf 47832447000599) (lf 819744752580083736) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515703) (lf 9297942725255005323292) (lf 1515703) (lf 1515703)) (node (lf 53332287332425) (lf 1130537657895387172) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007723) (lf 1108015258624950320) (lf 1007723) (lf 1007723))) (node (node (lf 237593) (lf 954873083104755784) (lf 237593) (lf 237593)) (node (lf 1056817) (lf 9371900847131911159852) (lf 1056817) (lf 1056817)) (node (lf 2089183) (lf 108857557303323) (lf 2089183) (lf 2089183)) (lf 3277079)))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 1008922871206674499) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670172896167502018) (lf 9297978763947629002798) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 138005084799064) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3424597) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421238059478307651596) (lf 9297969740255699828752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 9298077857433082495048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 9445408582657800060940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940489) (lf 3539327) (lf 9731940489) (lf 9731940489)) (node (lf 134702322458773) (lf 7379517368183718068248) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1130537656284774412) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549861) (lf 1153011673150652452) (lf 16980549861) (lf 16980549861))) (node (node (lf 13745439023113) (lf 900827138327379996) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 9371846795140289593372) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 138001863180336) (lf 1810643) (lf 1810643)) (node (lf 115457138711704186634616894) (lf 891820484265033796) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 9298122879135705120814) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 1130537662861443182) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932939) (lf 3473755) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060967) (lf 7896125277042280857616) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 9298167931624653324364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 1062926485121531916) (lf 16980484301) (lf 16980484301))) (node (node (lf 46732801122323) (lf 900799095143686160) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 9371864807339775852568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1130538756333289492) (lf 1761367) (lf 1761367)) (node (lf 17114783987) (lf 9076861023945032040484) (lf 17114783987) (lf 17114783987))) (node (node (lf 48932092846089) (lf 954857684640227372) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107757) (lf 6641611587432091074604) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 1130511270958104632) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 108858631192646) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 6715317483540607893520) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 8265060178308352278580) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 9002677715489687502856) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3228009) (lf 112709673787525) (lf 112709673787525)) (node (lf 1369121227842879504) (lf 6641530511643681980440) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510223433) (lf 138004682096667) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 8707754992490189996044) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108257235077) (lf 1144003925214478352) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 7822194192156302082076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 1153059503383511062) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249001657) (lf 1153029265336860720) (lf 17249001657) (lf 17249001657))) (node (node (lf 1946329101) (lf 963869282075697204) (lf 1946329101) (lf 1946329101)) (node (lf 12819292335) (lf 8264961094718503436332) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1130512371275055172) (lf 1826911) (lf 1826911)) (lf 3514795))) (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (node (lf 11611234443) (lf 9297933711458680799248) (lf 11611234443) (lf 11611234443)) (node (lf 114362699776136) (lf 7896125297933001785398) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577781927) (lf 9445615746041636225032) (lf 16577781927) (lf 16577781927))) (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 31339638464533) (lf 9297933715856727310360) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1130533257969762312) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 882786896731209748) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893331) (lf 918817891968114712) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 7822230220953321111580) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438565960) (lf 137999849750566) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056427) (lf 882806687940509752) (lf 2056427) (lf 2056427))) (node (node (lf 794653) (lf 1008916274136809539) (lf 794653) (lf 794653)) (node (lf 614467) (lf 9298167914032467279916) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 1130533262130511942) (lf 6510288977) (lf 6510288977)) (lf 3440925)))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 1144030866671910996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 8265042160611307880494) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 138004547862632) (lf 1876163) (lf 1876163))) (node (node (lf 10268844169) (lf 3359063) (lf 10268844169) (lf 10268844169)) (node (lf 103915460010125) (lf 7822239221555506102288) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 9371900862525073948744) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930564993069) (lf 7674584201973245181964) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 114358941221000) (lf 684626312694005776) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002839869819446395028) (lf 8264961083723387158552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 1130494775867523092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547829) (lf 882795692824231972) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893719) (lf 1008892084880695324) (lf 5972893719) (lf 5972893719)) (node (lf 2056371) (lf 9298077833243826683932) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 138002668585008) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106302) (lf 936856480538820676) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 6641512492847125954576) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453701) (lf 9372080992216517935150) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 1153059509691744372) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217707533) (lf 3375457) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567662002218) (lf 7896161305839299887120) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 7449747527) (lf 9298122900026426048596) (lf 7449747527) (lf 7449747527)) (node (lf 139104127590573) (lf 7305739392490930634764) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004465157) (lf 954842291477438480) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091751) (lf 9371900836136794882072) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 137998776008726) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783959) (lf 91266445148198) (lf 17114783959) (lf 17114783959))) (node (node (lf 101715094462601) (lf 1144008871808360492) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 7822203208151649861676) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 138001058037816) (lf 8389369885) (lf 8389369885)) (node (lf 17249050849) (lf 114356189331536) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 101166211170440) (lf 7895909104260166680592) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333810761) (lf 9371900851529957670964) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986815079) (lf 891787497708060680) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049477) (lf 3391851) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 7822122132363240767512) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 1130493675550572552) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248936173) (lf 1062926485121859596) (lf 17248936173) (lf 17248936173))) (node (node (lf 117110136348821) (lf 702645109250031640) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 9371720694350722990108) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 1130504672546062372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140753999134904) (lf 1153030364848504880) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 121508719730829) (lf 900827140072210486) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325167) (lf 9298059827641410191404) (lf 17114325167) (lf 17114325167)) (node (lf 778327) (lf 138001863475268) (lf 778327) (lf 778327)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7379481334988652527632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 614411) (lf 7896161326730020814902) (lf 614411) (lf 614411)) (node (lf 197919140266084) (lf 9445624753240890982408) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 7379481339386699038744) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 1153059502443986952) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 81370840498196) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282175639) (lf 1008895936929988632) (lf 12282175639) (lf 12282175639)) (node (lf 516147) (lf 7379517370382741323804) (lf 516147) (lf 516147)) (node (lf 778333) (lf 1130517866820010022) (lf 778333) (lf 778333)) (node (lf 114852675792889672658419772) (lf 891813888269008952) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 794641) (lf 1144024269602144328) (lf 794641) (lf 794641)) (node (lf 1663171) (lf 7379508373079091216430) (lf 1663171) (lf 1663171)) (node (lf 141302345490641) (lf 1153030364848504859) (lf 141302345490641) (lf 141302345490641)) (lf 3211553)))) (node (node (node (node (lf 1204363) (lf 3457327) (lf 1204363) (lf 1204363)) (node (lf 12148056197) (lf 1144031961552699459) (lf 12148056197) (lf 12148056197)) (node (lf 6912925767) (lf 8265060175009817395246) (lf 6912925767) (lf 6912925767)) (node (lf 1892547) (lf 140754333728872) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 3490135) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062944631225090188) (lf 9371765723749927010320) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 9298167929425630068808) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590604) (lf 747674507178983436) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10134659219) (lf 878287698908119056) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 7896107267041817853976) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 1130504671472320532) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 936838889426518052) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 1144000075715076124) (lf 1677893641) (lf 1677893641)) (node (lf 499765) (lf 9298113862040845713436) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 138004547862576) (lf 2056395) (lf 2056395)) (node (lf 2105473) (lf 1062957271447437380) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 9463472261) (lf 9463472261)) (node (lf 11745419399) (lf 7822104113566684741648) (lf 11745419399) (lf 11745419399)) (node (lf 48933703852103) (lf 7527172400960118521908) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 7305541231908302716936) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 8265105194513416765456) (lf 16040452267) (lf 16040452267)) (node (lf 1504253957957566534) (lf 9372081013107238862932) (lf 1504253957957566534) (lf 1504253957957566534)) (node (lf 8523735147) (lf 9445561705045130936332) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516071190675) (lf 963849490866397200) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 9298167903037351002136) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 1130512368188047382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 891813885987192880) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165338640532) (lf 963865983540813870) (lf 101165338640532) (lf 101165338640532)) (node (lf 1135011022027194524) (lf 7379508371979579588652) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 15101304989) (lf 1130533261190987832) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 130849266532440) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 4765048839) (lf 4765048839)) (node (lf 12349390984) (lf 6420241635954756255760) (lf 12349390984) (lf 12349390984)) (node (lf 114912455614661) (lf 9371954894725486215220) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 7231952413996934955016) (lf 7449927719) (lf 7449927719))) (node (node (lf 6346382602072256233604) (lf 3162479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308953267) (lf 9371648634557661675544) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 137997836484616) (lf 15101206733) (lf 15101206733)) (node (lf 17181819116) (lf 9076861010750892507148) (lf 17181819116) (lf 17181819116))) (node (node (lf 7822230218758660702340) (lf 783715955561054232) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 7527055294175667142684) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603545) (lf 137999715860516) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056315) (lf 6980042800) (lf 2056315) (lf 2056315))) (node (node (lf 120958896808076) (lf 1008906378532118582) (lf 120958896808076) (lf 120958896808076)) (node (lf 4094107697) (lf 9298077842039919706156) (lf 4094107697) (lf 4094107697)) (node (lf 17114603743) (lf 1130538759554515012) (lf 17114603743) (lf 17114603743)) (lf 3195149))) (node (node (node (lf 9740205143286557491204) (lf 3408207) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 8264925050528321617936) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 8265105215404137693238) (lf 1679437) (lf 1679437)) (node (lf 197919140249672) (lf 1152996279988191240) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 8264925054926368129048) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 1130504670935449612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329415221) (lf 828744800714293270) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12282159251) (lf 1134990677303123992) (lf 12282159251) (lf 12282159251)) (node (lf 417819) (lf 8264961085922410414108) (lf 417819) (lf 417819)) (node (lf 778323) (lf 1130534359494672422) (lf 778323) (lf 778323)) (node (lf 9445872513900345131228) (lf 9445669815625443835960) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319523) (lf 963882483530252364) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 8264952088618760306734) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589668572) (lf 1130533262801600592) (lf 140752589668572) (lf 140752589668572)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p33861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129c2094499894a12642d0514b91e6218489251498be215ca85cc72f0c590d0e02c913c867f0cfc1a1839a91d714bc21948c791e6231c30748e7916a23aa331c8f111cd020e33190b8810302040008082a28f0fac0198402a28b06d4833514384ea0e6a8a0c03322491f760ff8665047502863ee80a0a27f047c772513d87da19842988422a2770f6489cc5e703c9446688c880aa26f0c2c0af5135916a2022899c597095144c6318867aa25f199c3a4912d8c461b52895c67b2253425c4655127855e08e2892c3eb0c7e141c20150a187c23c2a2abc3f508c242822aac5550b2a155a891c0752091448627b8552a23f1bbc325862ca23b14242014feb87e63faa001c05502da000c03f511b8652442a88cc85311aa19da88bc3ed084605ac3f3886aa22b066c2998b1ea227198429c8422a22343c402c88d300fe443e45a87d8869f19b40348430869b0d341c7834ea21b00fc08790daa11f07f4847510b83fe441a884c1ff064a08ec857867ca20f196c02d823a88570fd42155105900e1f9e47087e6863701bc217431786360e2418b510382f217942a951018296171429350ff8b2616341e98798a1fb1ce428e50fb89ca439a87cc01f01923fda87bc7610b6602dc843869d21eb0a3c879c8fd1027238c409481790ba205a878c6590cf543be13282b6a1db193c116451b8a361682875c0a301bd09361e883d5049943a61e78346a1cf1eec30150e590e623e443f4fe3856e1d8c7f150e390a6235210ac1fd006a0a2410a50df823e057a309c6110c26437a870c36d0625437e36a86e0a1bb028c07a50db8146038a86cc11f014600a286bd01507361bdc171500da01a1682863c145218d435610390d38cde0932868c6470dc1433e07a826f01460a8a302c1f112ed180e302858d0c052146487838510ba2142866c32f2197242441dc8ef107543261f9864b082e171429081dca18f17140ee50c587e6193c8328145082d430e14e82a504de0382841c1f7210543062f085fca17f09543ac50bd8146038285dc20904de00a285cc325047542de1f6805f084542d616b839aa167081c335862c8ff701f43fd88f30fad20a64748828a16319e411c90af9fd2232a412c8f1104942b603e90ab90d223c43ea50a988b6110467250a79b8a0bbc69650a58a22428e47d888f91de223a850c0450829427e316876d0dea168284ec3c507d1426e1d28776a1330fac200509791e221a284ac1fd04291dde3b08776a12703e408381051d511dd63b087748de31db4378509187d618d422684008de31bc42d0508f85de18dc01c8216a11b18d4228867aa11711cc2d3848a81d3179c1ec879a81cb039400780e89fdb0f447f650898b821014255471b89b61b9a386c71b0e1a18b2843c3af0d3a1dea249c8bf11822162246c48d0af2124a842c7690b861c443c3508383e207ac56d47858b8e1e120b1c7690f061e1437786450c5905760ae801102c5420602784108f8313f401380190aa61544336842e8f7f002c3e087bea0ff1a2c23e4495814e1254071507980e641e283ec76b0e5e1e642ca86f8a0f7240c45b47e991de1fa2812c0090002409283cc3f50a9a41de3368432908718dc10a451d87a61e5a28cc5190a3a16823e1c6550cf91ef642188450f7a1f0c47388d10e5a182433d50558012000482a507585be0e6a839c5c1095d41c638c8758a0df0b5c1a4506d809e057a835c8f1119541a63e188a70ae1419e08f81888f3b1dac3ce506587e608140288028a0c714042b844a38c8e128c20750618c8e128c20b505fa0ba19ea3f1c8f30fc5237e47888dea0bb415c466505b8c9e01442095059916a219282bc8f30ff52006090839a8f931f2440050558c6a19ec8108402a04b15c48128402a0a72384453505187ea10b2827c3f5085d41261fa90489fc3086c01448839fc2220a826c87d11e9412e3b5824d0cd619bc3ce50498ce210ba823c207049941162df8fd0a0870ee47e7504182aa0514014503f8282053c0144fcf8b8a3f3a81ec5c10a4940ee1fa8432a0730fd481bc671086540d61038671049923762e2814b0a5921f6482887c906b23a446e47d18fa220d2819c7690f0940c64798860a05f22dc44bc905112d1f363e68882901f23e4407502d912e241447a489f9182227a3e5c7cb113540ae44f88c1107d40a641d88ef1101409e43288b50ffd409643088f311493f4e2e48fd2a03f172c80f47978ed61e5a811c67b2043218447988cca03f0ef40ef501d905e23bc47d501b84da0b1280cc90311e9405e06c81dea02b0824105839aa02709b41504ff387863fca3f6c8f90fd940467ff83e8a01f08641d9829aa01b049c0f2500b90ae20b647c882ca0130fdc1fc85a0a00f13bc28a500589de14fa801c3a507462e32800c26d07660e6a7ffc8f710ad3ff61da8ffb829207727fccff903ce07c45284ff9947607ac5694ff783be076c1da815e9feb0adc1be832e9fe70b4c1974ff186ca070a7f7c15103893fb60bb81e49fd7192c20a4fe991e2200a7f3c90f07d2216e3e8885a9fcb0adc411c7d1104523163de88c50c1d3f8e7ee87909fc3238c4854fdf856e3f76485881f91c6207a40cc90510313f6e08f80289fb313dc29348f791f223da481c90512053f5e05682a09fab0ecc14e4fd381ba3f461dc81de8f9f1f3c3f94fcf829607727e6c09d0389) (ReplayFast.packedGroup 6 0x194824809507ea064415280651e3e3c1c32d842d085e151c2a586210c2219a478e835d1e2206dc2198f1508a2140c7728041023e228c04f4433832202541fa8d5d008a155c20985c10b42125c370435d86a609621a7c4510a0502560c882a51e3a0d3c78382531e2221140d9811f008219c404a8f1f08c23c5431a843507ea019483c84331e4e14bc32b867b0f7a23441ae88e105ca229c831815e908b064478e834f1e0e19c478f84611e2a10d41fa82a500ca3b94284906110c223cc45288ea8ae31bbc3a4434f9e3e196c04a819108c23c5431a8f1d086a0a941a790791e4e15c4020811f10ca211429790250a02141c0af8f2505ca0c2c78887bd06b92116152811f0322010404a8f1f08c23c5431a843500ca062433d905511a21404470815f108a0b941af835d1e21219678f86350475100e152811f0322010478f863507d6100a2b8cf1f0cb606442308f150c6a3c7421a88651dc908ee32d81ff215e08ea04acf1f0322118478a8f1d086a0fd41528065063a15c47838207206a025483c8f270cae140c772811f0fcb03c40144571886a064478e84611e2a3c7c15290791e4e0d3c1928f110cb60c7431a80650fca3b94020811f228a14bc33d88d111c2229c2b885010a0e41aa3f2c43503223c7423087e51e29219681190608fcb219478f434f9e3e196c15281910366140c77242a5869e428214fc29f07160a921a7c19104a63bec78e81971df63c1c850805b064e3c7c0c8834f08c23c5431a84350cb601a43f288ed1dca3c740ff8679119a232c47988f110c2200c11c82a720ee026c07a50778322010478f863507d6007c0518e97006e100e20191250a0241ae89b8f2491db016c1938191069e118478a8f1d1e3e10d4432d06110ca22d4469863511ab196c33c47e59e3e016c1938191069e118478a84351e3a01a41fa81b91dca046c830885f11e21f9446a88ed065241dc79348ed80b605a246ac52f02d5202e034903a82db016c0ff816d220a441a1a7c19100b60c9c034834f06523c9c336904e869f016c1938f1d069e06440348f1f0cb6442c405885311aa23b48278f1f0cda45f4793434f87ea06442978535069e3c9a475c8eb0ae1418601d911c9e4301a4427c669209d0c9e1938f1d22b606444278efb1e3e0c9c0c58041023e41ac31786330c6218d47928f211e2a14841f9815b082e41842538ff6a0d7213c77d811f0322019478f8f191e3a11148698327031621a632c886920d643c2427cf1d032e0c9a252c64709491fce3f983851182213a869cf0721a6094c0c850d3864e3ca68ac8f108a1b0b940af450b90a6202a193c1910a160c9c0dc90a0864f3c7c78c8f1d088a19641f6850d1e323c7478f8445064e0644285865900ca047c43488f1119619f2434c1ff07da200c434823b08460c742978188864f06447838253064d3c8e08f88a381d600a2193cf191e3a142c78888a31df63c7c32c83ed088a14cc211886d116a234c1038f290f86423487880271e463c54193866b21a63c9a451cf1d1e32047c451886d116a234c794cf1f088a196484690f122d644c43e18f150c5e3c947908f2307e61484342906d0e1642ca451c19100ce3c7c222865907da108c89e852f1e4e0d140c4450b9e323c748508ee511463c9c3a7874d1e523c942858f1f088a196433e88d111c2229c2f8857491473c7c2228531227a21a447888a30ae2142c792875122923ca2858c1ff055e42c288ac189003e03d244dc6330ce9143677d8533084621b445a88d32229140e01d908d20424472200c03b07da233446588f311e2218443484010806108c28685030bae11cc2c5889b0a7d42be857867aa2ff003c07a50f98b9243e28bec72d0c1219da446c8f9111944761f58635223945e61f69178a213196c884517b8de2168409384fea2df01d481c451f8246168228dc51f0a35434e78f867b226218cc7908f25223e1a143e18f22a06f0fac2014f0b83fe08ea305c1ff0cb6182a729c071040e0d1486941919e16394c78e90370a5e064478c917b1df615340d58f1f1e4e195c22e916f10a61f6c296516fa2de3c7a8bdcf1f08ba066c2968f1f08ba1f6c42988d5222a181c33f51158cfa3c7a0c8cf1f08ba0fb432c8059084606ac0c85037a22a0fd412d8075206d45a601781a700fd44567298f1d1e3211b4130825b00b23c7c32c845d222a3b9401781a700fe06443ed913d10a63c9c46a9168a22b3c7c22e917b222a3bec038833920cd45ee02c8f1f0cb20fb422e818b036a064477d91798a66108a893c1ff224d45de2c5889b913623bc456517580de40ea8b9c63522e3195433c516f91aa19f28b6c0fb00f91f6646988b50fb214b28b5c63321e145a63a686790c663c92871c7db21c619e28b3d0e30fb5064678f844910d223c43ea852c82db046c0c8816ca2cb10d4827516387ea01cc2a68430a2c30fd4034842e91b723cc46d515f850e18ec2439152904b2094167515d8f66177c3004847920a211c1c2452d820a0202294c5290b1e14b28adc1a31dc910561f98414a2b306b478e51578b8a076a850d0a11e2120964128802a2ab23c43f2460b864608ea252c3f300961292193c60b0c12181c29c9113064e239e43688e70e59020e0ff8082a2a71a043505151814603dc07a514f8c4200a28a6c2a701e944d61f6832922261f7489a886c894b)) (q (ReplayFast.packedGroup 6 0x5a47e3460b8a1240da0b4cf2f00ca3d9c32c84450c6e05a43058f890cf6096446682072062415c8478ef90366047c2868fa707e600a478c82e505e2057c2908fca9e33084c14180a31dbd05a67b3802b008a010401f8fa71df23b7c284828302d1182e0db8065013e094c79d84450c15201e88982551f11182e02f865900ca027430388cb212e23942978422806f3f0c7b38037005601140218041007e3e9c7978ef91dbe14241418fc702d31144888403782363f0c1fa8065006e3cec0b4843508c2118c7d38fc71f7618d432d86790d12233476f90310146421c42e8f2f1df208147ed403780ca19c4827820707ea019421a846108c63e9c7e38fbb0c0e2334818885d006e3be486c8ede833b14040af416980ca3d9c04f81b72189046e8768edf1e0a3f0c0b48f2f023610d40ce8f3b04a63f1c31b860b1f6a017429986591e32108a305c207086a028c031803f07ea11847d390870caa3f24824905a833b10d40b48f2f033a3ed42308fa71f8e196c843419d80b6028c03185330cca108c437850b20c5046e7e18f0521da3b7c0b48f2f00c600fc7b3809f0316444c7c4825303723cec7e38ef900b6196c31b811b033a3ed42228533116506760ce88af2161067688584571f4e3eec0c88611063505a6051806304aa09447c48f3b1f8e067402d865b0c160c8c4038fe90fce232c8468fa720ca04640b450ed9f863d9c87690f704aa431287bd0f700c602b47b38f2f053e0a0c532910b1f4e011404f911306e23e22889c3e11ecd44463219095204e40da885c4511f8d43de07f8f66a1db3f0c7b380ff013a10d47828f6721da3cec87b8f8904aa3cbc7e39107806a0a0c31b865b220b417c42150f786a60674191834d147143b60568f6704a609447c48f2f053e06741418a32a1a70b1c51950c587c23e22860c391054141a6834886aa163213c7e450a1a11e424682b88cd0ced422e0a483b50b920772843c03d0c6e19e4466903120ae426484a847f04f24432840c6370cf5143601e9037042e1404286507f91d23e9a259c05722d112b62568591096523967f490770f0a007c47250778cca017c835cfe920c7453411c50618d661b8282dc2c1209719ac823504980520b74793c3d106951a2631a8f26852b01748bc40a587360a5434480a4a06b204c3de50258a42105a052c0a504ed405e291815e9fe712048484efba27a14c477d4f298b7a10ca793d023006d3c9602d860a9e3f19a481d4f1da06223343034f19a12e232c8784f1591a6181a788d031119a4232472c31d031100de01b88e48c7f18fc81b4f07a252181a77dc86b20a615ca772c2d902513a5e16e81289abb17240ed49058a4a166c255467f86d20d3233ec4130822192c29346078cfe181c33e48f9919619d2479c5211fd523c6034905091df356c2d048ed91d218d401d88cd206240da475c65b047123a631a867891cb120c84846ef8eba1bbc3ad48e38c8e104a470c0c10051235e2df81da919318d487848c18c6219da45fc671086122d6804917a9167017488b48b188924442457c65b216122b632d867c91570ebc87b48a980a24312453c207209522963b785a083230fcc0c848a3888a45aa449c3f3223d222602f9134910f0fb4889484383fa210a43cc761210d21de265908a90e7172480b477d8ec21df2109c1fd0425085e0fe821683a3071c0e843ff87d60ffa436c3551fe508d60ff823488470fb4211423983fe08e211bc1ff046d1e4e3b187928f1f1d8c3c7478d8ec61e323bcc7610ef11dee3b0877a8f231d8c3c8485d88a24182420c85d10811fd642e87f48f8f23043e34865918222fa430c8c11125214e46088788f33214c3cc47db90a61f6a005c8b50015213645a886c9097238c43b47e191c61f82030c8ef00c120be477882e8d0723e434147c591f21f123cdc8f90f35028647c80a0909323e443947d3920a1f4a41bc905106d211647488868fbf23cc3ef46ed91ca1bb2341c8d70d05183e464860e8b1722cc2c54803915a162a3eec8af0b151f4e454858a8f8f22c42c547c59156162a27ac88909e90e1642583848f7b21341c2479b90920e12030c7d300c1002e3e2800a8f331f1c00547958cd210aa3c3c5bf21811e1602f87dc8687111c1a1431b87ea0c6a126c207049918f610290ec842b18f410a478387ee41fa3c0c7690f091dfe1f9908089470fcc25146f98eda1be213bc20904ed1a3e3b587948a971dac3cc45478ed61e6a23ec3f708f908b6102822c88230fcc208441787e6105a281c76f0d1d13fe3b48782892f1da43c044338ed21dfa218c3f508610b8e10582e2885f0fe427f442d8ed21e1a209c3f30825103e1f9840e880719b48b140e98ed603a21aec07520690c9e1f9905a8323127c2094095812a3c64193805f1e0e064412990a0854b05bc0144095812a064415282531e510a9678f819106ba118478a8f1d086a3c1c32d81ff012a062c15280650a06423477288cd119623cc4788861100610b47888403000200dc11c8e97054e043c83b80f4885b3c740d6809486bb3c1c04a83f503220a94032842d085e151c2a586210c223c740d68f111e3e196c04a818b07ea0644152806506ba3c54228908d0a06233477288f30082047c430907700510d7604a83f503220a940328d5d008a104c2ab85c10b4211ec0d1913f0051025604a8191054a) (ReplayFast.packedGroup 6 0x19ac160835d030e40ea001c0031f6a3f1c0b5866900de459401b8e8301ba3be401788e911d903760018fb502d619a40379165006e3a0c06e8edf005a066488788ec83333f1c0018fb502d619a403791651e29037619b8f2f009a3f1c0b5866900de45941fa8205006e3a0c0518e270052047c7828fc30c0e066c469910f010100ae09082e280070cdc7978fc7006e3a0c20c9179005600cc017802d1f4e3be476f864f0006460420a9137093e11b2001cfc70cb200dc741844922f200ac0198fa7005e3be40168edf01ba108c00182a70146232c4698fe9221e44d404080f701ea01ac81c8f0481bb0cdc797864f006e3a0c7e384490cb221bc42687db11a606641838f67052e460406e9136852f00dc741818b0a59066619b8f2f0c9e3f1c0b580371c52226c7e5830f0a4244dc06e825f00da0a5a001c0371d0645e40168edf014600cc7d383f3005e3be40158fc70892196419b8f2f040a05ac161842310d621bc3f3850b0fb623ac79d806d049e416c0148f89063a047c782819900050b0e01b8e8322f200b476f80a3066e3cbc0198fa707e600bc77c802b040a4614014811f0585037611680dd02b9461603582c3a30e3c1214bc0a30c9e0fcc1028029024204fc0a0822d226e0a5c14880d507360b0c07a505b80da416a8bccfc7006e3a0c2249185221e234c01b8e830892181a89ac52f066e3cbc01b8e83232e46647829179049e44d28bcc0371e76097c3c2831d228a45e28ccc0371d0606640b38f890f0a093c79d519780da01ac79d8f0502ce1e128c2c037230a3a0a19bc037041a0cdc036825a866f3f1c19b8fb5232e3b7c01b8e8300b211247b3803101f61fec89f5197806e3a0c19b8fb500b208347e3816b0146096c16080f501ee417a19bc20d02d600dc334806f2076098412d905b232e0cdc8cac5e503c923b6037816b0cd240ec01b8e8311da3c147e1919500ae3cec8cbc18720b5465601b91591d0523b601b8e8300aa23b403f519381f202028c8c2b7103e1ef28c7c07d221e234c878518d8bbe152a8c5c06f109d18fe287863ea31300cc45851878a663f0a81cc84d2071460e423880d051d45fe0d580808803193c200450d8c861432379c6f305c545c644c853aa2ab012c208513f8c6e442a89bc64f00a2105a871c0a70f0541fe4748080a0bf196422480310c6e069a81cc2951f853f2613b839a9f771a3413b4e25806601fa474d10f1e2922a631b865520be442a0c7c63722e105ae454818f02d63b7c01b8e8301f244fc04048a9831e3f244748fc68803014420a41a7a1c601f20c7c0371d06063c7e3416b9f8e00dc741816b031f11747e1416b9f923f1c32a80371d0605ac7978637031e3d9c3ec8678831f00dc89f8e8282d7100477c8049040a38940c78fb507ea3f1c01b8e83014601bc01481191f76069c81c807f0faa3fa48aa88a90a5e06040b58f04a07300dc741805500ae3c1479d818120713eee2008ef91f923f1c01b8e8301ee067c04088e9a21e234c3e1440180920814712818f1f6a0fd47e48fc70caa00dc74180a300de00a408f8f0500aa389c03e910f11a63eec47486791f4e18cc2008fca9f7700dc7418049031e3ed41fa820500de028c014811f1e0a01547128e2700fa1f548aa8fe902323f1c07a88a9054e14bc0b588eb03323cec1278f88915301bc07a903b054e19c44544e27806e3a0c0828f669c4b063c7da80371d0600cc7d380311e5e193c25d8fbb005e3be4051806f20ca047c7828e27020e3892713cfc90f863f1a712c0371d06234c887808111db066c7e144bb88be0642200c64f0a420c3c20b80d50459063e7e4818f096e04447dd418f806e3a0c02c8fc91f8e19547128e27097600ac02580471f4e3be431a867911da234c284910f0802063c03f48a991d63cea25dcfc91f8e195401b8e83014644dc7dd9183097600c4019802f1e5e3e9c77c849f217a22a47e1806b052a3c1225dcfc9006e3a0c02c8fc70caa460c25d84b9084644dc7dd80ad1c4a389c83f8ef9033e01fc3eb903120ae45fc7d3849f217a436c13c83b91086077479785c50c9e105a83fd183014641fc7e1517f8c6a45fa83fc0371d0601647e48fc70caa06ac14a807f1e0a1f54887806b023e234c83b8f3b040e00a41f9907ea30744dc7dd80371d060164437884d0fb6234c8c19185a27e01fa8c1cfc7006e3a0c0188033005e3cbc7d38ef90c9e127c20b91818a423f0c4518fca91e7013c4794191809606428bfd037213216b4277917d891e45ee42587dca24f197c8935179834e3be28adc2f122b5458e3219098a2b7190410b5159835601fa8a6c2d7069545260359076a27f06ac7e15137896e3f220d3c037034e3a0a89acf89035e3f0a0d3c1a71f85447e089911da2fe027a88bd0232131444e031810f014641da885c03505064252835d06b0ff143de02d83231e1543b644788029e3300f421d8f19042d43162c68552a163184482750638766404a403c0d50959046e0b98128806f00dc4038f2e806f00dc7e18f670236044c0878fbb1dbe00d414190631f6a10fc7e386371e32210a831c06308c2412642786e09e33415c46690f082373e9c01b811b021e3b7a0b4c03d0c86182c17788670f92085a08dcf67007a190c01b8283212a1ffc82c811b2132120c0898fba8237442c7e140379f86046c01b8fb5100e))) (q (q (ReplayFast.packedGroup 6 0x177c1e9854a8bf716ec26f85faa5e3233495252ef81a248aa976c0d324b14bae36892e98f5e03a2973cd070b414b962ad9004a5c7179c1ec854a8b1711cc2d6858aa39f1c648e752e182ee0f441a352df8e26125a89ac3b306da086489a91b6a5bb0e441c386b305414b6e03690d48f0317240ef46b98d721e0296cc3d70da21e5a85cc73521714b5e1ec85e701d2152c36690b8a5ab086413052d38d8a3052968c049053208b2967c645254d0cce01986351162196431a90f1006623344659031212e40dc2af92a886630ccc1bb83308d8f1a04363424d849a07921c0c38106fe1f721bac37506e61f7293dc5d709de49ec29e52cd82421bca475c05711d5408e31a90232281143681890570a1940960279024a597019408f81b303114b2617a8216a15f42bc11c52c7864608ea962c03d0c864252961d2c3146e04cc52652c3827204d451852c190ce1f6c04050998c6a426295fc45f093b127419352bd8c8600f43fdc7fb21294aee32f8688a57316dc1d8877aa53744fc94d82ce904b0abc4129126a56f0c9c24e82a0a04f1cdc2a74575833614cc2ba450b807a190c813850aa547191c02284652545232621d88c8a04f409c84c526b826a49aa95ac46123154ace3d484fe8fbf2a8452880bd14c902fe3ef80bea5631c1c37c52af85062eca956c36306294a160269284a15b01648568342a55725042ad893880f71f5c03d41a78066069a82fc05920bd4aa602c8422a54f1a1485952a58cae19ea951c49d08251a262268688a54301640d7807ea53f186c35d529d94ca2d2c05a8bd2a31f01643188449231d4a6e82b8826834f18d40d35299a122210a834c53120d244f294bc3710382013413046a58d4a1aac31652958c8e191429152938bca1cfc0c38552a5231ed41de85cb24d240cc3839280a51f171405580a30b420e340ef528da03e011c921528b83de07d4518528983020614014528789ee1492942c30f24bd4a0e2d39200a5031aa4351862ca4eb099493a527f87a217940c381e4a4fb407c2e583bd03ba011c20b90c90d5210b293dc4bf24f31f3444e52778bca05e40f25275859249ce1e686c51fc549c635784b0a4df03640f0526d8b36165c2a9526b8b5e1c143be90a324cd49a61de84fea4cf13bc2af85149c5316cc7149218a42f172c90b52438b96490a92bc3a1058e495a932c5cb077a1ed427f5263812e045a311c6230e3949862e583bd0f6a40ca92fc64d045949262e59248a4bb0f5c92dc7370bc6152a92cc14b22ad48ae1da922a90f3169c8d18878a4af0994147525589de1f4a929c23d069949463d9924d8da24932927c14b0a4949361eb8546a49724243c752498292490a923c0d3203d49163db8602a4870ef40ee52418d8a0ada91fc0d303b548f63dd85fea4771e8c8ed5239906e20aa7efc6c51fbe1e4a91bc0ad03b122ae13282c9115548d638282faa46713f40945231817a0a3a917c403117e0d228fdd1fb11f548b62ef85fea45705240ec52298e921d6a782c2b71e0a1302913c2652305489637a842ea4471ce42a5501da03a0be28aec4df0b764572910c12b03b1487e11e82c4a43b1934324842ca4371abc3c0458785f620ac419884710c2161c28a52198d3a16cc3be5217877a40ca90ac5df0f6217fa909c5b310f148461de8fcea41f20bc408520d86fa09ec17c520b8e9e1552904c705238d481e3268758a40b025c1b88260a40704ac289520188e6123a8ffc7b71fb547f62df87b10bbe13a430051fb911e1452124c24921d147e6005860ea3ef1ab4353862ca3eb0f1c3c751f3921a47c643291ef899617d28f6c3ab0e0a1de28f5cef90a7d47a610c82d90621030e06680c28f730eec3dc40c3818600a28f3c2d7062947962cb84ae882b191c20a51e38f8e23fa8f0d0110ef1477e3e88894a3bb090c1a351db87d23ffc3bd51d988e61dec8ebce830911475619790cba1961e3a8e9c7bb235d47462398488a39f054429351cd8f6646ba8e5c5df0f5a17fa8e4c2d3238f0eac8c087788f7316f43dc51c58c96104a8e1c87d098146f61dc91bca38313e409447b98f7246928dfc7b9235d46f62df8e26a3771a443bd51b982920c528dbc219062546d627b8550a367034480f51b181a207628d7c4e90c05461e2db9186a35b16f47b351ab88e613028d4c08904c1469e40f883ca34b1ac481951a391fe21942fa51a18bc23fb28cfd0f30519467640f82b290a31d8c39482d310a1466e336842aa33340ac2a151978bb611cc8bc518785a60eac382813905f620cc41787cf11f607443be80ad0d220a828c2c6c50f21460680e82faa2f31e4444184c0a2cb0c6489ac3950539442e0ab81dca15740643bc503990a624327edc71309fd3f2e27687c49f8f1f1c4864fc3911e14427dac71109fd214642887929f4f176c20d87290aba13bc29d4f898e521e3a7b3c5dd0bfd3cee1d385ad017a3cbe09c81d09e2b16e42ff4f059046221277cc89f12193b7e33691609d07214c47f4e2991fa212c2474e2781a2077a476c33903c921ae38f834a90c716fc0ef47e780e641422bac057088e199403f90ab0845142e321910a866f14242ba90530076218c30542c3807a456c8139124852f011c0b081d50b4106660358fda82d7047c83240dd8cca08e201bc88b0a2d000e0b580371d06000c029805500ae01647828f3b1f6a) (ReplayFast.packedGroup 6 0x4dc3cc42b585720de415a543384c61e6a9aac4db26a950c681e859b211148d609c9234a85f1c543ae542d8b6e04e4904542b908e098c150542980c603d2a13c7150c593f6e1db8fdaa84b1eac9c1542387420a32a10c315009a0c4aa0fc017001a038a3bbcf89167112362468e83242509f613e8776a83b0fec248541b8f462fc2a0cc4f7207b101481e541783060922a0ac7a3144d504e1048207058950463948792a2870b5c38b870b262143a63b79142857b0af4874540f830605fc01453378eda4cdaa06c04700920c5a959c3b70e264acaa05c5e726c150261ec9360a80f003407a4fbb81523eeaa02c3fd1e8d4f762e5921727ba1a14074526f8b920ed493754039df214ea9c9c3b502a64e4a1a3c22f068d4d1e98c83b50b92422c43990f9268e4c120c3c3d1030d488e2ec87291f12157c277816723d5055e38c85c502ad0f4e1e99222a803196c33b53ff87a20d229fec3b502a60c5c02481d8a7f70f3436285db099a11cc78250f3875e0a3c879877ca3bb0f448ee531f85ae4c7a9fcc71f0ea94fde095924282af055c7ec4fdf8bb63f7a9fac25904c2019c82353f384ca4faa9f8c28f230620542c48853091d4e460a69390a3f308cc11891f8a7df099414553ed8bae21f444b853f8982160c29f53eb875e4864879930aa7d31b343cb53e78d6210b29b3c0c726ce00a29f2c4fd0aa14f8e36293e1899a465a8bcc5db22f120d641a88cea7bf05ec12453dd8ed24b8c07485e70cce058a9edc3b3044a4efa9e2c3b3044a4f129ecc2d7068d4f5e03581e4a7ab0ecc0a980d703b14f4e47a93d192063e229e7c1290b2a07929e6c03f013d4f2e21785a0a7930c041cd53b9879a1b142ed93b91fba1e4a9e3c83b06614f1601f829aa787092c16253c184c2096403390d4a097019c82551dd83064772800c3d520014c0e3569302a77f035c14d50058abe40129dec819106e4eee159878b06594ee636282b8830f1cfc0c3834aa76f16cc242877a91f31c8c39388c511f14ed60b387290661229e2f383d9114d4ece16c811f06213fd62f380e925c6079435e871f02ca3fd29d8c3a50ef14ebe3899264a75b0edc9d5c7b524354ea635e9060a74f176c3c753a5871e4d829d1c179037d054638c8151062d4e863338748a73f086414f539b8f6a4e6a9cec691051d4e6e35892cca7331c5c1108316a72f1acc14f52d781d21b2496b4163a012058a9cac71f06594e4e10f8310a723087c18b538f87220a8a9c6c6bd0e3e1e728c2c5db23094e2e0258524a6cb0f642f39364a713018c03581bca70f054416c9374a70b082c9a453838da203a27fdc3b307aa48ac7fd80c701ae164c079936d005146ee47b91baa3cb16348f253818d6642f2138c76f04e20e6a9bfc3b3044e1c5c18942a582ea0a929bec20d0df60c5a9bdc717062d4de63d790fca6ef1574802537582de47029b9c4d1083612fa9b8c21904b1440627b9100a6df02b4839536d85b240023f2c0f30fc94dae112814d062d4da69098e83264949be0a9926ea6cf09640338260a6cb4d849155363844a42f29b0c0a326654d7e1d986ad044e0a8a9aec5e71fd917362e685a0a6b7050c0a98028a6b31ebc9abc73925c54d5620284aca64b16cc34e9324a6a711ec99948a780da229a88ad2e30e724452203c40710154d461ca838b06254d3e09f8028a69b07948068188a69716cc2db8b94a6930b6401453178e2e1d52900c5c1080a4c5c2914747859209941d785b30d3a02dc985881510a648023a1c7470e85442e2e483b5221621cc0ee80f321f24d1e0a18028a68b40ec236427788f211ec13b5343809611ba99fc1dd267e077a9a0c2cb059a2eea99cc3c526714cfe02380e2a67b077c0ee804721b54cee10c825aa6730f0c606533785b60e6a987d30f06311ff641a87fca66b0e6c80a82710c594cce0f2933180d603d2997c04b082d44562f383d925c6079439b806b22294cb600f8188a657233482b8212901711bc4058466a65310142545327815209da17fc2ff07351e762f383d90f391d0e3a1862ca5f7171497d5325816e48062669200a6171a7498553238d7a03a2990c6d10dbd4c7e1e8839aa63b091412c531b9026495a98cc3b522154c5e2cd84a8a62b0544294519587aa4652989c6bd05654c46316930d04960d22987c39505454c36399873d0c594c2e05b828ea613214c40a4f2785ae3c9a983d2df0dbd4c161da81dca6070ecc11392e584da0a7296fc6cb0d9e18b2199c43b0665408e22e9022a5a3196c89852a1888e4a82856c447215948361d3920c9e33190c78c50f9801e43e2956c71925594b262e892e4a5171904964526b875649aa941c4f7249d49c62659282a373176c93a51b783ee4a2a888c5c724e11d9e1da91b88ecb0ecc8db44b388ba12ca305c03d222100ee01d860a8ddb1d9437644f587e213d2341c7670d0502860e580a09f130f2c7c452cd876e4b7a8b1c03d22c5037602f80dca3db16bc8f6514188a6450231fc03b0c7d48661d792189c4f0ee4713510b8b8a442a8e5c5bd2395221e02e8886a4d31924968430386064b32812c64b204922fe2e5926880eb01d445f463d80a218f2980c3d70da6090480d52ff8bc217fa97ec1df251a038a97dc1dd03be028c82052f982aa0782956c2d702ae4ab297bc23d21d13e262ec8f88a5eb1ccc39e86a4a5e7)) (q (ReplayFast.packedGroup 6 0x15c03e50b78cca42daaa2c3d903c9550e80c91f4aa8304ac294553f8b361644291553d8b82148aa9dc5950bfd54e62dc8fd88127003c0068093297d51161699444aa6f0f542f381e502de1f92a83c6af0f5610caa82c5ab0b4a2954a8395052a6b1abca95553386aa0fa2a98c3d70f2d54be3da86b8aa5b1ed4219552b8f6a40d28fdd1ed0e0a47eaa8cd51908aa11247a253dd877a4f72a94c3710eb94dc61b69370a49f171492752a180624a8235bc3bb0d6d4e461b59390a6eb05049ba534b8b524d2a8c2c3cd23094ab61da92acaa4f16e497f528b80724a2a434c05f10d1239603588e490a30f2c4284f2380d63c8a94bc091252d48be039922e98230f1c1e283c3182153c61fa820729e15496a7e94d92a4739ac2268e7caa4323cc188551f875e1de2a8ec387069528365068c9b0ab63252506c5610ace32da4f5ca0d13da156c4f5415186de0542a8dc017001a039a506c5610ace283208dc13f023553e600b800d01bd4cbe338862c894f129c9974e61a9f228ec2b18aa49cbf397c21d8e60aa333d2421e8f52aa2f3dc421e8f76aa2b1c5c1138650aa27215c1f45511a9fa53fe73594ff1cf9395672e8e550876395a218c6110861543e00f801101c55436091815a923307dc0fa8918a6c70ecc14e93630541542e2e5842ca81b503485e54f98ada53e2a84c0a90735541e2d485ab14b554162d585a714a5540e22a8f96aa034d6c0ee54fda9fa3e7421e8faea9ff10ec73954fd889211547c754fb880212b2a7cc5611481046e27e811aa9ef0b2c5da54f5859a0b2c5a254f3a4262d9aa78c6710d4953be2d385a515593b4e14282831da50c5e193840f0efe192c18b54c99bd6341c6758e0b29923822a76c5d510f1432e7208410866b432c19a54eba9d62cd42b18cb6a9d715a42ad8b3aa9d329c41638a82a61f16ac2d385a51721424e028930e93f7169c2d289fa9c830ed40a9804b03b1040672090930202042c71e54e7876a4e1418a8313040a4d6a126c66f1ca6093212bc20504ad539634e826521e5538e067802885b3186431286ba82370b6408d529f8c224a7aa70c5a90b4e2acaa6fc1f703de2942a6ec40303c94cd61d99334a9b716a42d585a5173d4d3e023934e84af081c12b54d99f523edc2248e78a2cb0ecc8b254d78c8e103a997c647265d121e2438bd2860b0e8c1d083a516a90bfe18282fea61f0ecc025804f261d535616c813f0251534e0bc8550a9a301ac03693d8a99f29e41638a66a913522429254cd876a4d2680a93490735532e06987809e1b3aac1448f0ca99300b407d918e99bb0f0c1964cdb99ba336c4234ca98b52169c2d28ca8a98f163c09454c587420e9453754c38ba214ea996c017265938a634e83af1c5153062e28e26a84f006400681608e131c24a1350358b8640d2a5fd03f038952f680c877aa507171494154bb8c9a1c72a5cc649045952de1a0839aa1af0afc86b539986da4e629dfc21b277d52d62e28524a9670f643b583bd202a4f72a54c0d7028e076272cc3d926ae496c0c44341868252a2720d0931c8203fc72c54b183d62662727c7050272393aa03c00f280d52be0db81e48d6f1adca56c70f092d52ae0f58b72a95304942bd54a783d62ea237bc36b043e024412b457b8dee0b8a1d4c2d30752071c13283c9056e464440d881d0af61fb4407883b03a20a2c177832ea94b203c145547b8bb651ea797c3a91e5d52461b881c2a8db490c09e94909e5f16c4797487390e651b2a51c6450e39524e2e4814729253f9e7f38f8890e7082c4394fff874a0d548f68fdd9ffe4272439c38905ba21cc3f242b59fba0ad2a50c17d293f018c0e142e9807e06ea173c1c705ce0ba40e8549d9fa6313a97cc5c50772035c97c541187965042a2cc13128b1526e2f29120a93302b480f5497873e0beaa4ac04d0535524e06c81daa5ef0b7497b5491a51a1f92a47c177037d52361d2877aa917407c94690daa913012c86d5181a30251e2a43c73109f6153aa42ce5b1cba111472b54838e621cec8fb509f8cda427a9a9c59726a5520609a9266a8ff099416493faa8fb09941d3879aa8f71b14a25547987561df2a3bc6110c924fd2896c61d22594bde1b392f6a8eb490c946815ea8e7203c3cd82ed051951c62be877a8d730eec35c546f87760e6aa36c23d06ca4b82a35c21d053d51a610e825886fb0dc412f434786fa0b441a382b0a8cf007c00c80f4a8cb0d5c1975463856e3c1440d85810f35518616f8348a8bf0b4c17c50cd879650443948167219915c63ad85710eb9517644b8fa685c31db4170839aa8b71c142d78135238d50462ec9410a8b304d45ce5395a72a1d62a2bc00d082d515610d94538122098241ac8350d415146102820704b1513e10e871ca89b1cfc3ad5415a82a288a7dac5c31f69512e23984cd0981512610d80db053d511e01f80e0a88b059c09b544385ba0d2aa20c6af086550fe1e183c7190d1ad62e386b486f309641bc825ea87b1c443ab46b58d6a50ee3878432a8730e241a554378e221d7281ac7110865346e68c8d1b0f350ba617782e9206a0a2a173c3a705cd50d6417838485d70bac1454fbb84ca0f14158879b045e0b44970479986aa321a15fc2bf1f750b9e3f587f1108e204c17343798086497a173c37d05ce0a2a15cc20d27821d5209bc3cb0e5243347c4412d825a) (q (ReplayFast.packedGroup 6 0xf7c1c244638cda15343a443dfa12e3fa48938f0b063a0f843b6876b1b82199c3a4852f0a9a108c6d843858f063fa4893909704aa0f846e38dc10c1236c489e8db6855b094412a87830dd61192155c25107ea010c3b7876d0b26167410286390c5a35cc32682211b0218fc3928d1680c3018483c825104aa1e0c155846480c3094412a878308ca0184155c3e11b62017c6b8406184a209540b2878308ca010c03b875f08320ab4304846304620f246b88ccb1b0601846bf832105560f7c1c2446387260e6416284628dd70f846b8460984aa0fd43b7876d040a19a4903862c88c70e4c1a483e11b6636dc231875b0f7617bc60b44639b6e36cc2cc8593013617f42f7810b14fd0d26032811308c6027c93b87e6855b00041fa83970726094412a83490f06181c46690311fd21dbc1cc876d040a0ab411b8d710c120b14334918b256a18b42318d730c9235dc7f98d7c8c13182460242ad84a209543c184650ede1dac15382ad1b060abc718860d8cd21b52156c3970726094412a83490ed60ab46b88609231631ac3628d7e8c1335e42cc8593013a118c6bb85fd0bde06b458b42ad84a209543c18465055e0a9c1cb83930692019433182ad013a026c1fa876f0eda1dac10280f5265a14bc212872d0c5a1b54374864d1c5d0ab612882550f06119415482ad055e0e5c1c983490832181c46688db0cc61d7c3b4876b231631a46358ccf0eb61d643cf86fb0fce176c8c2852f120e242c39688f70f9a183430486eb098a1e6c2bc8473075e1a843ba44659fd20e4c1cb8d6f1b12196c7928d370c0e23348188465069236ac19280830f0a08dc6ca876b1b3221746c78461256a31ac3628da290bb0004021834f20aa449468e85011b4e0c3c0d990de88cb3fa46c48607119a40c47928d37212e1dbc2cf85990b2608146cc84651b2a0fd43368403213e18e423186490c9a363c6cb8d9f07fe369a232cd891e4a34dc1c685930ed603743c290b7054e0c74297912f2596368c68e86c5096e21746cb8d8f022611940ee892d955607ac5c7478391961e0c3038d9a909f1dbc3b682050c7218b46eb864d0c7e386a3c1c2551196181c1f08dba8ee70f8c70f47258366047c80b470d8cce1b5231cc76f0eda08141f9864f0c590ffe31c850709020ffa376c2a70da91b3e32c865b1ae91b2e6f792a31bc919d670592a31bf515ce6f68dd7087a33b219bc6350c6637720cdc4df09d21b6c0cd80e50d9e3ab20d3d06b2589066e0cd84e909be03942728337034e462c7218e3e834f066c27484df01ca0cdc27281a7231638fa0d3c19b09d2137c07286d9066e391431884e5034e15cc71d82c11c8e29da2b9c05f215d069e0cd84e909be039419b81a709ca391c1638a64866f13a426f80e50336069c36c86db09ca3c8419b8e9301ca19d403185730c620f9c7688ea11d92196402f90af0cf20a9c46688cb01ea40c484b800f013e3b6401d82951d1606cc747467580c615cc33a469f8c62446233ac6750876111476146759d8211447654573864e01142098411013e192c2dc8259037254ec293433789ca13a419b451b850a3a620d3ce3d09ca13a426f86db0db23abc31881a71d3e0cde033905b0582468488e41a7834e3aac7908ea70cb6146c2f486751196425c14a8e8d0bc217fc2dc8573013e10440c581b31d4a0cdc7434573801e41da28dc0651d1a3aac8958294834f3c8475384451d55066e27484df01ca1b6436d84e51d0a069c7568e9f1d5e066c22e8eaa83371af42f492d111a2414c28d8ea70cd2213c21580730a5e3a34755819b0ae5146e32d805725a2232c7f48f0b11a6443c84b88cd0c6242bc0ff8eb3098e0fb485b851b20be01f47488033064e3a9228dc5d70792236c318851b04ca0adc782881f0b0611cc23a869f118e1dcc16a87250dd9146e0f58b4a834f3a1427484df01ca1b6427284c70a361b2c38681050cb2016403b80e514ca2a845288473075a096c19381a70b6a122c763887b231e1fd401781d08e1b137c27486db01ca1b3e1f38edc8d971124aa9451b89d2137c07284e50d961b3c334884f0856005c00685dd0f061c346848ed508a6146c762470d88aa11742ee8ec31a0e146e20884130a36192ca9c46cf9d9a117476546cb9d0a01dc27484df01ca1b6436d84e5020a24b44988a6515422944749869d155216f48198433076e2a141638a7704b61b2c36792850e1a462c744813915453a4e1f38ee09d0b13a426f80e50db613948918e851da23a9c74983e31d6d3a4e1b3905a9d0b139426f84e90db61b640728e9b0cb211247428eaf0c6219e446588d3212e443c7498eab255214bc02c913d052a45a47588e8d1d0e0cec03891449d273a8c755833325423a941938e909d0b139426f84e90db61b640728e9b020a112482f8a6515423ad41278e9d231e1a74019802f15523a4c74285bd11e610ca75ac07704c20c9c75c918f00663b241f18eb49d733b841f18eba9d37448c76e8edb1d5a3b34aa98e9b049e0f8c75c4e9b9d5a3a6c1428a6505820b2c5d95553888e3b52723c4df0db603dc0728e3d07ce391a721c4451c8555463d291f4aa9f19ac12d50af8cb642ba8ffc3b70b7a47fa737ce6f1cee3e542298fb29cdf39bc73f843d1f4939be21c84471cdd55361f08f4eaa97034c2564f5d87c23d72aa4c063013d45b6016916caa8f) (ReplayFast.packedGroup 6 0x11548a343379baa041e22e88ac820350043188607086a117424e8e0a81fb196c19b86768007015c0c8800308ba11542248d99224e197a001c1910d3e000c07e84b3115903f6019800480071a7c0c8800301fa0404469910f020e12ce02b869f0322000c07e88d3221e45b44659097224e196c785831d11d60a9c6ed8d01014612cc88d8d3d00d614846e790b720ee14bc07b914500fa00bc69045218ede1dac30644b39bb61dbc3b5870d1bbd041e019884e82030cdc46a40fd8cb6015c6c780330c6a00146d3867b0c6a23344699031221e451c31f86090a0234740c5804d060e057c08f81931a6d001631a876d0ed20c24326871d0a0240dc81088d48007064434f86390006001407e86690f86368a07ec0051b2a45ac6d388e90c9e1db43b483090e3a148468e84b31b31001631c88cb212e00146d186690cce365407ccdab06863662002c8eb054e03e40028d9681f3234c88788cb0cb603f407b810101f233f2080d0970c9e12ec0518d991b2a0a5483b806b1a6d03f604081ab1b310016469910f119a236c32783f300ae196c0ff876f0b3e16642c98205020218f413c80fd00fa0014016802f19fa34749348d9f0c621a0425b86a1118e365423f909f204a36ac3748da681fb03dc07e8cfd014612dc6ca806f01e904061838d1d005e041c03e400380ae064432d869f224e15d40018e010212040418483071c5e34ac319802f02d719e48b395468203015c893864f07e6196c785876f0b3e16642c9820502d638c484f8df111d245b40408d0d24d2388496888cb212e42dc0b38d4700d604020b5c057224e18e438f911b0ce6351c03781011a1a23a48b6410180ae49a40518e2120ca4b4408f88d31a56443c017807c8007064430381910d3e196c02b8f0b0aea18e4333816b11d60a9c474800322360c744659097216e1e0c297869f1a8201842cc839300d6451440480f726c20402404c07d005e3492001c05722da0c747028d11021201f4040802f031634bc183926900064b444659097216e14bc0b38d4b00d6419a0b5c6390cce19a46fa8de52236042469f88e900d6015c8b6807d1a0600bc051816b1a4515d602b9127032218e447582a70cb615cc46588d3221e45b42ba86690cce20246fa8d032236044405193311a7d202631c81910cb6015c89385731196234c887916d0aea199c33490971e160c7434f80610db21e0c404488985420db431e48099c26532488d8111014645246a04783a16e14bc32d829509660d0c6a58d2f00d645122bad0970c9e343425d8111014638346f89077052a01ac6a345738c0e06420cec6691bd9064634f8d7b00c233b41b681911a8606742b98dd70c7a1e0c3928dec8ae72024676419d86da018467680571b361dbc3b68205020a06746eb803300fa1f5c3ea90311fd2449c70c85731bda0fd4334862d0c5e19348a38e1b0a0e38222b9c5751c11067602b8d9b0c7218f43c182791bda222470e8667104a38620c8c69f06ce0db41b88d7b00c233b46cd81911bae00cc2b98809033a213e0829546833b0fd40308ced00ae1dbc3b682050fae1f548188fe9224e3864334862d109e18bc1118d27228e047c0ce480988a638222b9cced1bae00cc6bd8d9b1bda15cc40486650066015c3b581052a8e1f547f49097047242dc153852f225e217670e83431c1120266bd80571b360e641c982c51c32449c404910f00d645b403e91511a1106466bd80571b3618e431e82790322199c70c8105104906466bd87831bda366c70e81911a1200b407d885c83231e0c6f6864f00a20fcc02b820514ca064424f8e09086a44dc28081ab20d129966cd8dfd021201ac0518029023e349c017885da15a38223c1c2790c72193c02b8d9b0cd238643c18d09097637f408488248f0718e43348e1904f2015c6cd80fb10491dd66f6807d0e4b111c70446ed8c6a5002375c1af034a349234fc06104bd197e6f58dd51c1a19a431c460988aa3892232c63523110d26704844919d5020e0418dd5089a37ea156cdb7088a36c2041c45108ae3742030c2ab0692018421a808308060fd4156825504a21dbc3b682050eb2193431686530cd211942288daf07c2363a232cd791b3236dc7098e0d1baa0c941578635223208da1a4c399010618e43348061086a010c32784130aae0954201838d08ca4a8c0c882a1069111968308349a0e208b2041c25104aa01841568083070a18e42cc859d0e76153a041c34901050f7e1ef8441089a373a1efcde508763742041c6cf070a020c6d883e11b29020e22284411af236dc709867500be1a7c0414349870a18e41a48d95088a36621c2c385087611146ea43859bd611446e74349886a010c1cc838d0b26167430883491bd6114422b873d1b9e379496584012546064429382a10e3208b21a4c44507c236da191d2a31c450ab612a82359b760f846cd406180c20ab411a8dec855b01843c18fe904a235ec6cd90970ed6017c06e8785216e449c153831d070a14bc8978e18846b094412a80611b360fd43c18fe91b7635ec11a8d4300861dbc2cf85990726164c10282ad1c320d2432f82af046e0c8c192909f1c390c8e32486e0855b41e430442358ede1dac02d90f70646449c32982350dda3862030c061055716641c981e480c3094430388cd20620184329865b05561b3a030c25104aa1e0c2328061055a))))) (q (q (q (ReplayFast.packedGroup 6 0x197e1a9865f045e096232fc57304aa0fd431fcf5107c23dd231ccf511ebe10ec7a3460d9e560a147de460985063b5a303c6071f2e10ec7db4607888210dc7ce457387ea0fcc2b98575a9fa111c22e84531f2115ce1f985750ae617de21c84451cd915ce1fa83f30ae515d61fa83f329fd11962f184648ae7399c296c4511ce914861fa83f3013211aa285c3f707f217dc2fc85a089771ff48a942038406399c21f8e688407112c21c8e7084030804101879a897316dc8eb92b889670f540f2449d87ea0fcc273846688cb0fd41fc902688c70fd41f9809d08d5117e23991d687ff01dc23443458fea162a19bc76b0bbe4022187c03f26850c2602c80310ff50c1e2df92fe8557546472a424f8906142a123c03d206d08de337875884470a5469d41af9be238c42988e0c834b12dc6ca41919bda12dc70c416b8cb604240b5410787fe40c4466913082033c4489240fd89721f4a07dc0fd19c900be224802e81f3420c8db8a4303ce2962030d0a919ce11246f2402d8d0220d4460400588963822001c003005a10d4891802d000a01846728ded005f11746f5402d800a000c127802d005e36c46f680f9005e00146ca8105005900be017802d0006081403f864d01f604040828d9a820300cc0828da70c0e36648a588cc81f7000c127802d040a01fc32680fb005e088c1108101055503e607c86068203164c2ce8523020e00cc6dd8e1b1c1204049609124820f00cc0838dc51b6e3c748924107a0fe04060c590df0dd500be07d802d0006093c6d78dd71b1e181c469910f020a00bc04040fb805a0014001824f040a193c03f8db11bda36546f58607035e1f6207cc8d3221e03ea03fc76f0eda0fd4997402d8006093c030802c800b01840028003049e00b667083e119bd0026335876f0ed60b0436a4005800a1c9400180051b36093c6dd8059083201fc31c866f1c3a03e443787db001200b46848e09035e41a40408501021244dc24f8dfc81f30014001807f0c7219bc42e407f8832016400280031bae00cc00487d5212e1f5c818824f1b3636ec70491410686386c70e874b0ee500266cd81050ee9001622486070012000c00286390cde091c12288cb212e03e422486591196425c954852f11a6443c03f81af0a5903ee0d4808080ff01fc08280810316062408f86ea80ff35044438e128013000c00286390cde11241278dc70c0e232c84b83431b6d001622480590006093c00280091b1236bc6e2807f043e08644648033119a234c818910f213201f423f80f701f6436c67f4009800a112432c875f001200cc199810719a211940d28100820f18d4019807f061e22c41998033089219643af81a51992040646488cd119640c484b84b321324aa42d684ef0a2a11cc2eb90ec80ff19343b687690e3a1404464902109650026004802f835e3752004c0051bba112432c8059005e0024954402f90de21343ed88d300fe464c898802f1a023764690830f24d100262978003001234f40288ddf06863752028c76d0ed619bc1a28748801314cc6ea400588921964001824f000a363c44d88d3221e14b40d48dae800b000c127844900b200cc8b588d3221e182403e81a9020a3622001c0610d3e06440018cd9000a35cc0048d75066635e2004cd7907ea11543b7859f0b32164c10280091b06427c3268d811e3a4502004c4550c6a00cc3b687690cae4a941a788cd1a2e40c418384b3224a1404a5d8d80800b01840018cd90d3e35bc0c88399071a193c0028d75001235dc95f84bb111100266bc810908b618e43348d7f0f86234c887917e800b18e4030800319b206442248d79000a35dc25b8d7f0cce360c7838342800b000c34f819100c233646bc84490c72194c02883f3073216641c98205000a00b40178cfb1a2e127c8128d811146232c84b92a906860a542978d831a6a199c19e81b5058a4cb47919332800b000c6b7806119b20414001819100c233646bc844900b218e4856807d1b06443c33388d30f8635fa001c19100c2000c0028ce5001203f62228cea8013000c03080fd11963fa466f800519ca017c8938cf101ba0a9c004866719ea425c89e8cea80131dbc3b586d4800b000c030819101fa232c7f4865b0ede1db410283f5020e33ac00286690a4218e431682a719c6193411c90550a0e33ca002c0610322196c0018cdf01fa232c7f48101063a1db43b58cf1224e016c66a800508c633d2002c00300c233c40048cf70d3e337c07e88cb1fd2449c00082af0322041c46f865b0e3e1e2c3a986c7000a33bc37292bf19c50026030869f0006337c07e88cb1fd2449c0008009055e06441a988d120a6196c080837106da041c6758237119e20a4466903103fe1d3c3a88cf519e618cc3749125118e338c340863d08be33bc13c829919ce0b3c0818cd2846f337c1cc83930ed21dac8c582c519e20abc8938c1915ee306c5fb805b0f460b4c09b945b03ea15ba083c00300c21a7c0c8836d19d610d41cc838d08a2115c6718ce70c9e12ec95b863c820308dc3c282a7055e33942908cf081fb0644303800300c203f467181910cb610d433b863119de1274673845719d503f63768190800706440018fe9119603f4224857281fb000c7f488cb100a40c40c8869f020203f41fd81071bf6197c22d87c28203040407ec0fd0eda1da4184864d0e3a140419b84b38c6a) (ReplayFast.packedGroup 6 0x14849218a21142e28244fb812b09de0ff420d8dcd0d3d0056016801d07f20cdc2e984650f1a1f6c4fd8015144227fc26583f70bea22dc481918501de27021fbc3f70059005601683f9066e11943c6801507ef14844f5401588ca1e3419b87db13f600742e983f70bea22e445b8015142e282430b849d13ed185e27783f507e60ff420d8dcb10dd0056474802d066e174c232878d0fb627ec1fa83f30ec655447c4871f002a276c4ec852109de11cc4eb87c507fa106c6e5401588ca00b430b801507a20da47f681770b1a4534713822d24090fde016852107ed23a619b890d10ca127401683f9066e174c232878d0fb627ec1fb89eb0be90cde0fb8337124e247c4a6846511b70ef42e5883524c21abc99e433783ee00b4232833707f225043c692ab145e24e42d2895311d23ff446d858d0bea3fb445b93d11255247e0fb84650f1a24e4016833707f2250427792ab145e16944a988e923da47ec47a812b120655447c4871f12560f441b48fed02ee16341a5838903b9236e232802d2116247a232c4650ae6118c0f788da88cb12742b9846508c533269019242928f223c43a4919a48604ac28a87d58df649923c6c7d5005903f62ec876309de16942fa88b71206225c3c7878d0a760dec07e402d928e00b448c4c6987761ac484248eb920646121fbc4c707ee23aa4b5c69124c100b6016857308c612740fa896a9837034414d4bf789ce1b92532c7a1242528be2ea85d11441287614482831eb5284e1e68a058d8a45e24fac0031abe35642838d6693e3000c04a82851b2d23261cc88c893db406490949e58b5e13bc09a91fa931f106c2648f8c92f7000c14d495992b20f947ae49599efe0f9c7a049478ae6118a49ad3af28e924c604b837c91d7132c475491f89a6132c49a48eb899e2792474c7a512a5237e31a803d222d236e0fb891e8fb31e943d38a2e8c5716a4a4643f787ee0fcc3ec4337866e18aa464c003053922260018399071a0a723ecc5c90fb118ae00e846280470d9c929401d80460074315888890df0fd41f9847307fa37343e9462b8a420074232c02d03de263a00ec7af0c560fd43ed801d0a421f5423289eb0bce4f7407492e32a8a1af438f816510de23243d38fb290df21bc46d87a7143a106c4fa48db93d6236c2e984cf083617d44ff88b708e6470a46dc5d313ca27b426593ed116e17d2464ca05143a284c265847324f522f642588bc803b009c00e48b18bce3964aa240278f5e1fd200ec7af004e00742f383d303125512456c41b0979226e3d393b0911307d40f789588e4b1abc90b402380461c92437c5a90b4e281242ec71f109f0f440bb914c8faf1c6498a446388c61f5a426c3fd1dcd1f5e3eb897b03e212744a347d582961f52392c5e70e4920d6358926090531abc930469f87ea0fcc23983fd0b5a144c6e590ec87f30fd41fc869e8ff7172c1de921724361fea404c3bb0d62125a402c3bb23491ff693087fb8d624bf23fac3d924b51dce3b995171cc91f6e1fb83f30b92138c3ecc0d309551f5e01689f08fab0fcc1fc94b48f170ef40f0478587b249da3c1c5c9247d1dd638983b706291dce72f844908aa3db2392d2eb0e1b0f6499946ed874a4782231c02d08c627c2363c3ab202247b234fc5e529a5197e04c81c48cbb16347f6463f8ba6189e26588788c3f1c7c306c5d52aa1181e83d85f4866f16fc19b45738f76180c272802d09d224c401681eb0bc2142c4c744a18e3a1d721f1c5dd0aa10b067aa8f0905123a9a016c02d0c1a0b0401683e3088a18341f986070c4e12841f08f4887c70fcc30683f507c615cc30f8f6d0226189e2b98435003a00541b8809e8c3f0fcc30683f507c23d12306c60d0c3e005421a801d0ae6027c01683710941187e016843908a20fd41f08f528c1b00b4225845108720fd47d58607822615ca25dc3e50975142e2df85fe89770f9c79e44a187e6128421c84451ee112861fa83f31eee11447b6441d9ea611447a243e3805a0fd41f1843908a2112c7d543e3805a0b061fa83f305823e4422b8f8c8583111421f8f98805b0fcc31f802d0c0d08e61ea9276805b00742b98113094218fc1f980230a1611fc07a83e30cb210ec7a38f9f0c620b047d0823904a23c5c142802c847318c432c82a704710b0632c82a7058208e6799805f223208e21f1c023003a15cc08980f50c7e0f8c32e86651f7e0b0479b43e38942008c00e85730226142c07a8f5f07e63e74153863f083a1b6c1608fc11e6e017c11c880520ae0f8c795860d25890f8e12a83e2883b0fcc7ce8fbd1ebe0a9c1ea847f002a10d400e8573013e18fc30b8fbf083a12ec1288f37203608e411688052116236c875915f1da912ee7de863b1e56183425d92c48a1710d42b981130cbe187c28584ea8c3f005421a801d0ae6044c04f861f0c4e008c27580f507aa4e0c2f09277234252bc91444a18d3e128436e86c68dd716340ee46c78ae6008c08a9447086a0c1c275469f8ae6044c31f85730db21b7434f8f5f1daa3efc7e086c707c70f8c7c046c784aa094c79586c71e6d1a7e31f83f308761a7c7a346c78506017c07f88248d3f0fcc31f843b1f4a005421a801d0ae6027c1b883e31edd197e1fa83f3070a382231fc57307ea197c79a82530c7d197e1fa83f31f1e15cc21a801d002a197c7ba8faf089a3ea41b88113013d)) (q (ReplayFast.packedGroup 6 0x20c080c0951ab612dc6b24083850634246828cd31a06042482f40558006015404181090202358c70b905f1bdd040600182851ab612dc11d80098012096a041c00319ae0a14677403b8076001202ac9f11bfd00ee01d805480af000c02b833d1ac5015e14282831a1501568c586e0807700cc001876f0eda1da432386bb29e2096a019c00307320e3414d84a51191001600180331ac237f46eb8643000a09e401d8ced089e042495e830900ae37b48918d7a80770e641c68003053609e46b08643007a094c6bd90950ff21ffc82c91131bda01540dc8e091a4e112c01d4055807e01a4087809e800b00cc6eb8dfd000a015203ec3990726462c162867122c101560198dd707d6000c6b08643007a041c03a876f0b261da42ce8e090dae386402a86bb08fe458c42f88670f92085c3a88e1b0a46141c00a82e5000635840fe876f0eda1da43b589e70e3a325464b862d1c361bfc329807c80ab38240018d610c8600f4666875f0b261da43b5859d0c8a1aac94a8e1b224a141c433860b1916325464b87c904f60a04909821711ea0bb442383cb06ce318a019c10700ea000c3b78769006602546e8803d0dae380432a80550106237c23f86bb0c8a380c0808dfa80ab000c04a8dd1007a09e44219057119a020c8b94033820e01d40ac80330dae113402a83df1c1a16642c985fd021617bc0878aa680ab015432a844d0c6a000c3a889f520aa094c4578d5080ab1954226876f0ed2093c46f908108fe233482b92c504f21aec322908700a901f635f88c480ab00f42cf85990b261674687810125cd00ce03a810702b2113431a80550dae01f4019816b07be195425b86891a06448c67d43df800635941278d0c80fb01f4678405580ea041c0ac844d00aa01f436b8cf080fb000c66b803d0ede1da432a917311be233423f9057258a09e435d864519e60404675405580ea041c0ac819d040e113431a80030b3e16642c9859d00aa1b5c6b29173096e2334477903100fe451c32289f480ab01d40ce80150212417c0198207089a18d436b83df22e62334469903120ae443c1238217010201f409a8055224634fc69180a3008e06621efd1231be10676001825a82b3000c6ac863702b209e41418d01033a35cc1ef8ce308b600c40b543df871a164c01f8063021e027c87581b903b906760ce825319c506760018d590212417c1fa41598006356431b815919c6116c084803102d6417c1fa8d7282b30e641c6800302b20a6c2cc8393007e1b5c6ed84b71b9e01a40c7c10f295e027a0acc18f19c606741ef810b0dae448c6ed80031ab20e641c98d73058a0abc52f8159021e34020cec39907261b5c1298ddb1ae60b141578bb2831f000c6ac845b0062210c36b90571bb623340c7410780ea000c083819d0ea219420cecdd7010600540018d591bb20a146e885930b3e12a41cc838d053a1dbc3b68bd313521214370862d2a9e443468041078b26167c254807500060fdc31d84650ca2121c0ce8107012a27c401e9298820f0674001844d08c6359c0838d5e833b00540018399071a0a743b7876d1ac237f4142848117a626ac21b86e1033a18b2243c0150b26167c254800307320e3414e876f0eda194c31684871ac237f414284811355121e103865b010635dc24089e288cb1d4403a44638c7600f4142910487ef37fc70b844d0ea2005470b80030ede1db43288e2307ee194c32d862d040e35f21fbc0031ac600f40808e0a87eb448c6e7433d850e33e211dc0031aca0a1471040759c3e01d46fc83ed07ee000c6b581fd0b321dac2ce86371c2a111411d8e33067a38e42a78531193a0d9c35f88f918c90cf603a8df91c2a0fdc2228659000635ac31b874d0cf638dc46688cb20ae425c94582951a62353c0da811f067a01ac43481891b0a14bc12992a919ed08ee03a8df91c2a111432c83f70eda1dac11d8d850cd60fd419d82530e9a1d2467b8e370a5e4aa489488a287eb00543b6876f00ea37e470a823b1b0a42cc3358207088a0fdc1a985990ed2167471c854f0a62326c3a987170df61c243258c431922378c2828509238e0b4c1b38c64847711140018d6b0c6e017c11d8e39254a44a489e423b80be000c6b584450cb218dc46a823b11960c7484b83f480eb01d470a43f98c6e19da1a8c64b00fd0a2615780ff02b105b608a93cc80eb118c71c859907260e5c2ce816d1bc60a246a785530a6a01d46c28351065231942288e1e851305b42318e391c3e000c6b58de30c8600f41fb876d0ed2195c2288101069e423471b8d31119a0c2c08f81b52062143412380470a02528c144416d863619a470f816d08ba115c67b8e0725461b7a0b6c463063619c40b680031ad6387c31b8d851c724a9424388cd19ee415c232416d9c72387c6c28d4f0a6a0ca40b683f90ea5121e0018d6b1c72387c31b92a50062234c887805722b1119603983f7000635ac02281b7013e36b489f810f1a25118e2cc839329b90fe64798d3087ef37241f08dac87eb199c3b6876b0e9214bc21184451c3d0a266f18e2d000635ac1cc859f071a164c68982a309620a242434123824640341c381dc87e70054150829d01463f8219bc39507160c420acc2832535031600a80c529c500b600a80cb11c100760608158802b15cc23184650f1a00b419b87db07ea0fcc00e85d307f200542f887d90f4a) (q (ReplayFast.packedGroup 6 0x15e0b482c30c6e1db43b48f1921e20b944669031048e140405f8d2d0e961c743228056817f16641c981e50107047c0d980410a1902060018d5500060f846ab407da246016202bcd291a3a34bc32b846280a7016400380bf00ea0014003805900fa1bec001863300ae357c02a91231bd619648488deb08820d240018d5f0426014c6cc405780fa1bec001863308ba111422b91231ab6015c6728de5254637bc36d8df10caa23044669057042601fe1428d9480fb081c03e8db7055a3714228807f0c9636ba03ec08100fa081c041844508ae114407d80dd0202040c03f86cb0709040e32586451bb1040670183231bb903ee2288445040e03ec03f81010c96462c7174101a316376a07dc0150ede1db41c28df31be2192c85940dd81061114001865522460e146f98d5b11e6348c460905d211d020e7078083017f448c1c24083802a000c6af8637040e1dbc3b6864b11e618b4692865321410206103845d089211547078deb06a2375203ec20719d633cc222845119ca0d446714059800a000c12c405780aa111401d40559b6e0bc4707403b9be60bc46d84033800600cc6ab8d6705e63452019d0a705e20bd468f4009800635a41778d2e800f08d4002c075000a001c0198ded001233b42cc83931b3652bc0898063000635840b6809f04a6342400780451af60a0c6eb866500be069a019c00700ea00140048ced0b32167418d866d11e2154c0db807d007500260048d9a805f01642238efa801300243a78e1d224637b470480031ac200c408290ac8013000c0044007805e000c003800980ee096a003c02f000e001403a8033001100ee034911e8067000c3a8874f00aa067401d80331a22360c0838d688067462c02a839907260b1400186570cee2334019905701023542019c65707320e34001829b00d201548c588cd1196415c7f4911b0dba015c0198083227e42546868001224d020e0ff80031aca359c15786810dd2268c463403b80d20dc40b64033800635146b181b7227e05b46854009800e00bc0028075001200cc3a8805501f60e143678003008a00ec6ad8677119a415c89f8d03022a127c86d403b870a011436780030b3e16642c9859d088a357c33b88cd20ae44fc97380630075014e0018d5f050a014a019c0330709014e33a83848013001c017800500ea000c2cc83930ea21d3c02a8009119a232c82b8fe900a633d46c18d691bea037489f82a71a22044c9b04053833a16742cc854f0006002446688cb20ae3fa40298d5b1aea44fc88d8d031a7e045401f8063036e027a029d097110e014c6bc8d41022606dc4724053800614c489e90b700a60dc46a8816d010344fc67d402f800a131c03a80030e9e094c891802f19ae33d467281fd0c6e195c1f680fb0ea243c46798ceb119a232c37485310cc6231c396872b07961afc23a9178805f448c01780750e9e16641c981e500e20ce404083930b3207942ce83710a9e2c7c8a281ab033e3492040c3930b32079419c905b000e041403a800504a61d3c1a9876b06da0dc40d780830f860444469910f0dba02040d594c881072a145558a93288a28ea030c657069d001e002807500c235bc003825319bd001e3a780071b56366422e92a51196425c1a191231b290186001822f04b616641c994af000e020c32d80610cf6233482b80bf0dba367a05fc21519fa018c0b640618cb6366422284511b2a363c03480452546367c46088cd20ae085467e849f02da06e4030408380063552003c75100a90016003800503390196133869528e2211a002c08300ea00140038065072616640f28063017e043c6b78d971b4633f495d84b71b1e3654022801500c603ac478904f0302453a05fc1b7013e35bc6cb8da3008a00fc6c792bb19f9020e0028d9a80cb366c6cb806508ae3662032cd9b0006355431b8d6f0cb61d443a7867b1b4e36ac46688cb20ae3fa4945911b1a3a34dc08f81b5033a0194434918b1b29015600186370c66359a004c8d50cf6195c6c14007800e16641c988ed20b5001e0028d971b4606946d18d9b0caa365c003820700fe094c66f800921a2363a004c0031aaa18dc01e91170902367c3228da720463662003d1231b36365c2208d94800b01d40028009008a020c25288e308fe1b5c08082530b3e16642c9859d000e3424682845725cd001e0018109000e02546b084571abd001e01a828300aa37f46bd8103055e20941678007017e209a02ac28900a904260018e191aca35fc31b8107a27e196c84841018012018c0028083094a01d401986d700120114129810902020e641c982c511c611fc04f838d0b26077c07581068213000c70c8d651a1a441c6bf4107802a0e4c2cc81e5013e03dc001859f0b26167408380951aa20abc25b89b911de4a244784107820e35ec68482af255d041e31b8655115219e467d8d05119e0abc4228af716ba07a426c410187261664a5740838012018c03a8005001241242cc804506e2027c1c9859d0e9e0d9c2a7808325960792041c593008a167c030810f095d01862c9859d0cf901566bb84571af100ee2cc8393031d00260028075000600ec02a80090dc1015602a80330ede1da432384a50d761b5c03081911bf9018600a808300061db43b5806113522f64352825b0ca609048408bb3119a1b1482b913f1a19020e001810080ab000c02a84a50dae) (ReplayFast.packedGroup 6 0x65c2b98193033e3b8a2b9c1971c9a06347284197834606ac0cb8e488adf06a40c98efe8417081c00d802504164ffc0c444958a0a125229ac2c709b1125629a849523a6079c48d4535892a140c28ed1d31229125628180f70f76178424a851c8a43178400d802103ca0f5407a44958b7e3d9c2818013004a18a478a860102be3fdc21781dd071a0ee424a85a08a3b07c40f589548a33059409b45058f760c1a281c37128a113fe8e9894885db0dc417644d985e2427212bc371012e095a25bc5b9242912a63d887f4893b1ca4226409f813e096a243c3670eb112063db91ac88eb1edc2de92fe88cb153c2a8871f02ca4752231c1ef12ed0c46194879282b7004c012820b040a0c4c188871902b511361699464885b1cd439780752a55108e35184230a8e16342cb90330716140a211c387072240cc2c885028217042c28e42038aea080ca9243f78bee399a070d41302d5005e00b800d01c105463eb832702a1092616b824887eb1d842d787c487bf175c268841b09850e662f3870c872f1cd43699530870b0f5400a4351858e42721a7c5ad07fa124216ac7b105a90d263db85fe86870154909433d80aa47b219cd3d702110cd627e81810aa50cce00f801904750c8e3a2874100750c26a39947885eb0dbc0df42f191d6215200ac5e1002a0792176c09703890b562df922c859f13fc2c6854b202a041a161c0a3008e005206ec61b06c60b5c30e861101b90abe39c92f2855b01bc82842a58d0a19a401d42958de2146438e42899f6a54ac1c4838720fa1e5c366807485031dac1ec900c84f713bc2e8853c84cf221c29c88e684a7012c25384170c9610b20ccc687014e11f200ac0150331093e00a9536812700540494247802a540211dc01529cd08de00a9334846b00549c24223802a21ca10bc015297d085600a934884270054a6641fd802a4d3a0f4c01526b506e600a870883670054a0741af802a0a920d3c0152905069600a946c833b00548a14191802a4d1a0c7c01526cd05b600a910a82d700543f24169802a3fea0acc01525ad042e00a87428213005497d4107802a42e2082c01525e9040e00a92a68203005496740fb802a47da06ec0152621030e00a92de817f00549834083802a4c32040c015251101fe00a903e80fb00549484075802a4a0202cc0150d49015e00a904080a700540614051802a3c8a01ec015217500ee00a862c805300540144039a09e186c23e40358bc61cdc347403386c641ba00ec4ef001316bc8fd40078baa189a002c0450821000602c9123002a00d401e805300b2081c003800500061dbc2cf876d0b32164c2ce800111de196400e80090cde18b4449862f006643c402788cb212e0a546998e53023e1f92004c0150b3a167c00185990b2623bc00482070ede1db43b5854f193a1d6432590b30c5a359412092d2803b016401a80010b3a167c00185990b2623bc0048005007a014c1c68397003a1c7c2a78c432a421d6200ec01500b200d4000859d0b3e000c2cc859311de0024003865907da001401e8053040e08bc3b7876d071a1da43b583971ad219bc31688930c5e191c18990f11ac6272c6238c491886232c2ed85510e7e05947298c3925ca0f2c5df83350d2a0b544624009800614bc29885331ad201446994001802a00140038059007a014c10380030ede1db41c685990ed60e5c2ce8637003a192c479862d0622194c337867b0a9e233482b80011892310c10b8245007230e43948d2e800300540038637000a0164029876d0ede081c01e801d0c9618b4329867b11a2414c4659097119a415c3b48003072e0e3447983110e3a14042ce85990cde153c37d80350ed6002401d913d0a62000464e8c9b0ade210c12085a92a3e305402ac8eb11e900ee6d882ef1a4500260048dc6803b00540028059007a081c3b7876d003a191c11b862c803b0014003863700b200d4029801d1b7e37bc711865921e20bc446688cb20ae425c3ac8217052a00046a284230a5e014200ec01500060e5c1c680050626001c31b8059006a00f4029820700aa00ec019865921e2013c46688cb11a6415c84b910f042a0a5400e8cff1a7601c486c401d802a081c17892a11a1e35246798071023e06cc014801d013d015600a8003072e0e34002831300b2014c103876f0eda1d64337862d00aa23245df405580a61da46238035007a01d4001869d187e102c3dd8c41188a15a4582920503ee2a1201ac03d00a6001c00280030b3e16642c9859d1abe36dc31b807d1bd643c44669057211e34944798e0f00aa456c109803525ce129402b403d80a601640038005007a375489180031abe18dc3b687691bd63c6487882e500aa23348189057048e4b14280871d0c8a015e70582851b3100f600a805300b2081c003800500ea01f40408637007a36bc6e7865921e2233446588d320ae425c887908f052a4a846908d3d19c60104038811f0052363c89f80a31a0100f601e8db10cb218dc19990f1069e338446688cb1a3e020c84b8222807b18dc1618057017e0ccc6f980dd007a18dc3b687692062415c12392c5042e1404172871d0c8a01fc6f740bf8c6e1db42cc87690b3a33946798f1921e20b94466903120ae091c8b192c50a021c74322874b19de153c67a869d0a62326a02bc2c30c6e015c6f980bf01bb2334952874b1be902fe0b480bf1a45)))) (q (q (ReplayFast.packedGroup 6 0x17842df86008ff314ec44b888a8fe727f492389948fcb1f3425e47db87da0fbc26684be8fb345ec24547d7813206f23e4c47b00fd1f0e4d08a0725da25423c6cfc310051e2e2f291b48edf0874130475f91ee195a3a2c2d706be4e4c8ee80288e8709b41c482dd053a404c02480288a57171402b852a8e831ac43d592168e6708649e046cf87de0fc43e2467789b611ba32aced30ced18ce09e802c8c4317842fec1b303c917ee0bb81bb0a3b03ac076807e8247048c2d045038d221e7c90b43299e720ca4781442d85a64822009c0130d9d0a26009828887e7004c3104385802610b219cc0130bf90b0e00982c28217004c08542a580260a92191c0130645095e0098384802b004c00a40dd80260372127c0130671091e00983f2805b004c01640c58026031210bc013049d024e0098092841f004c12342098026085a0fec01303f907a600981e88373004c0dc41b3802606ca0d7c013035d069e00981a6834b004c0d2419d802606720c8c0130321063e009818e82db004c0b6416b802605aa0b4c01302d10566009815882c7004c0b1410980260422083c013020d0416009810481f7004c07d40c38026030a05fc013017d020e00980828103004c040407f802601fa03ec01300f901d6009807480b3004c02c40578026015a029c01300a5014600980508077004c01d4029802600a2103c4730ca908162b9859b2079056e0ec81db070e027e2c681e480cb171ca20406189ca180a012c5e10bf5008639b879c80370f347f1401380ca004c010801b004a140c030879f116218ca030c209040a018424a809e80cb004c012861928a20dc449a402184ae5142009c02102b6004c032415b841e00860ad80210a39056e103815a8e5b0ed4a65472b8d3a43d490943af875e484c34e919e8c6718cca0a470d8b52468c8f6470985a61e6a0d4c5e109c24cca0adc01303510086103802102b61ed44a181ef0ff6246a27fc3d509fd1bc63d28ac88dd71b9434286e68dd31eec7b346d38f6e3ca2112c22504691b3e07980f1005206cc97b404384be010c12c46cbaa1e51d2352c6eb03c91a7e03580f503c6542234ac73305be0d2a2f1c7110f6a1d4a246c69d091912662f184f709324a0a344c4df21cd1a061de950a8cfb004400681888cf704ac0e846798e321d72216c7af26f20da439c86c90d9a06e43ab42898f5210b438882888cef2874754467589c6552a02dc05b258d06761b1819c8ae717042b9427b8ab609ea140c5e7050117de22385f689370d5ca2244238f56108a19ac5e506690cce0088332855f1ec4157419989360662338c2c71f7519a61e48ff48ccb0e9ca3942e7875a0b9a0ffc1ff23f1063e06b818e8cc70f2c9de4377a7ae4d320b1c76902c50d1e1bb834682db422c0b6419d879e067232dc5d910a1091e1da82468cb30ec491a46558bae4dca321c3af261518ee1e68fde8c534c6486542ff80060bfa312c369289905663d781588c43178c191854a8c331c4493246058f56486a2fec051227114869b092588a3b246c00981ef1285143606a939689ff1da4a3744958772306a12bc36d0929083e0ad806584ae0192103c2071052081c1de85cb01ee00843fe420b86aa0b4ca4b420782b606a60fb94b082b747fc24a41158f423e22009c013041e079c0f5851c81cf1ecc9714013802605e48e985208027004c8e984e107b2177c01093328027004c1a994508027083c0f584ff00264684107849500260dbc0f580e70f461884314874923a624f408a87290f763e2a073d1d3129d004e24a820f0c4218a4103874906c612540ad83b30c4a1884009802103ce07ac0d48981122a0b6407786d512da039c4af86c5017a3af2103c49506da009400d8495040e06240ad83870bc20792103c20706c6082c1a644e18bbe4942107c503041e474c032446388363e5216cc5e109c216ec2fe420f8a0625540f8891a83f71eec2fd41cb8f5e4b8a0d4c95b03ce261208ac92903d62622032c1a908c62552030c06106da5142030c061092a18ec932811500ca258c0fa89d0822b25f40fa8a2280cb027c0329450813f027c0f881f5128501963b0820703f608141a98367041e07d44d9891313ba0f0c16980ef0caa270c1f4826510aa215c42388f70392072c6d28d6d1aa6019438186ff0229083e3b0820703f608144b3895b122225dc1e182d30b5203bc4af82c704ca4274376885510ae1c0c37f884711ee07240e58d6d1aa6019408ac20f23f1038e169945a813f24540fb897680c30094030871128e90186a2886190c521c742e286fb092a004c010835306ce1d443a68115013e0184071915702561964302894280c310d40098025040a101416c80611ed63d3c7878f650c86143497842d9880a188426d880b250e04ac32c8943059a26ca08ac207040a096c31d865b022a034c16c86e68cb71864314871d0df6455c095865913a2277416982fb01de4b8c41589c311d6289a32cc1f512fa258c4b385a92391195e2d4889a8cab26cc16389c28ca3171ca83463b873e0e844d246358baa1e42030cee91ec63d947b580611e9d18ce3d387a5145518be2e5878a8c5b51f430bc9072309182e3f98f3a8ae7136c99441ad89c6045a04fc2070026006c1028371013d06a60fa81e71331068e0d481a3035606b472541a98352398c0d08e4c835306a40cf8eea832f) (ReplayFast.packedGroup 6 0x283c50889f90ba224540ec815b077205943d389af0a7a40b49094193804a064c5128a011222247e01283eb07e248ac0ec89d307721c144da851121464862488c02507d60fbc05680d1136a23e6077869d138a1244984925683270fac47c8a03123e02b406580c1035e03bc89d89c7145a064c488491f87da0fbc0ad8165099649ea47cc5d107e20fb448a922b03b20ee447c88990a7a05940ad48f987d60fc444688f70a221c144e688f9134d24562e880ad0196030406881af01de44ec48a8a07135a26ec3d3891b84ca1b14163801a922b0fac48089a3136e1e9c488c87720724612480c3eb07de1a74248884b11fa23e63d3921291df16942d389f886ff0094507837f13a5189e0c6862711db1e0c46ad493115f04f4412c0ed01d600a2313c18d1052189c3c6c14b1f9e524c3c646278c4e209445789372116249445dc7a70d9d22be0fb8626904b07dc4a54627804a289401286272116524c4e986cf141e052c7e7878da4b20e240649375271200a2367c5af10dd189e01285578f3e1e8c4768a2886ff1d841f583f107de16bc382878c86e706bc89d418d804a06344bc895706e616942d489710c3225fa1b9c02512f2174429783f107da189c38f94c3104a260c367897f0f4e0fbc1f888990ec21f141ec85e706fe0dcc1bd88a1108223dc89d93d7115e155c4b848af8ef21bec0b2871f10de259439c8969265a19f4197835304751b3e4128983004a25e41f683f10c4e1c7ca6187cb117617441de88af0d9e17d2457c3bd004a25e41f683f10c4e1c7ca618899111a0fac3cf88bf0df614447da8970904b00944bc83ed07e2189c38f94c30f9624243064627804a25e41f883ed0c4e530c3e58909104a18344c14825804a25e41f683f10c4e530c44c85d107de239c4bf87611c221f12313c62712fe209445788e7130522be01289790ba21d8c3da83bd0b960fac1f883ef242e22fc7da86fb12e2144444581df0fa6129c6f048258c4e25fc01289790f3e52cc3d289828d9f00944bc84cb0c0a25ba313c02512f21e9c31389832276059401289790ba20fc41f683ef0a7a22743e6879d0d7a1312313c02512f20fac1f883ed0e5225a4313897110de25941da83631e4e059413d8899111a144c288812b0df6479a313c02512f217442abc02512f207dc48b94c112ba067c313896e88c317441f883ed29861b3c3e5837b2495064e3d387a5145906360fa8193004a266c507818d086323bc514431981d6094e02b9156831b00940c6861914490636012818d03e225140cfc0ed115d06360128a010ffe16cc012931913a60eac2ec83eb07e20fb41f794c1136a1a741e387a306b6484c47a88fb11fa240444b88d5105e212c42d853d06fe12441f4818d05060bda0c9c0251222067c4cd84310ffe00942ab8a0104a628942d788250b1a164c0c989d30f4621ba0c9c501226e0fac1f883b51c8218a486481931116144c095831903b20e3c1ca80c127ae084a0c9c5d907e20fb444b88d50a7a064c23048258b5e00941f583f107de389c4da869d24d6274c1da930503be04ac0568513128e12422abc02504a628940f8894529960ed43d189e513a5094e1de85cb0a02009480f882504a510c6012819f1336244421885570b5a16bc5008a25077a2096a6587ff83e22512218c3eb1ba5067e48883eb104a374c48888250a0214bc1f687ff1bce10c40cf8ce88fff244441283ed08c2067e2d283eb07e20fb40c9819f0ffe09ea3fec7fd120d11866f3846119d120962d285578bb21d8c1f583f1104910c603484310aad209646a8825111623e2488c025122223b4489c1f51451244601281f50f5e28a247cc18d0a2523be3d788ed81d21af4971871f07e20fb41f785d7115214ea474c7cd0989239e89d88e5a03e0b0c92148cf87d60fc41f788ce91c3099478248df82ca49ea46ac3f107de1d8c2ec87d291a7175c29e46cf87e20fb436748d18b7221a2467c5ad0916251c28948cb9116144a464c7e50fb923061f583ef0b66475c909482587e20fb441248b180a20792457c0eb00ae1e0a454d2790989228e03f8029081a1492012d1d30049226e37188938e0e030a3c3c4e90f0d12dea65886f076a273a012c7bb004a12dc49988690b7e07ac4c848698f764bfa433c0010b4112de25b84a910cd01ce039904e896f12dc43385df0f66493487d80e7060e1c7c8cd91cd11260fc41f683ef10d2226c49b891d0b5a15742eb81c70a7637a48bb489b87da07ac4c989870aba0b2c7a8486990d224ba449c93f03d6265225bc4b710cd0c6e336831a90cf178443388878b7248f2413c76307e20fbc41342578772411406381dd01ae095a433c5e110ce0d262de834890cf219c23f90fb0f76474c183888711261e8c4a881eb1341224e4a581eb1339221e1f583ed1f4a3ecc208840f001a42c2437c3eb07e247b438290a490cf219c437855d0ad6474c2f090fb0f760c1c2ff858f112607ac49f8887122d224e4ab8995110f05e4439d1030aa21cec18d486fa3a643ec49787bb21f60c1c434c1eb1319219e43391d3126d219e0f5850513251b3e367917090bf47f41ec913b265a06a2428c7a32309211680f950f1269210e04c817922061d3c0e1418785ae061a413d1850bb63f1a412c6cf113214f2405c8fd10961242401c6fb0ef61a4490047ff91321ff644685128c03)) (q (ReplayFast.packedGroup 6 0x7d401a41e1940a26f2053c5e5263213dc2e281e11fb2077429281db0e2a0e1c1c68409052a0794053808083c3179427b814502aa4a3c0408029084e1e2a00dc2650035063634e88c0806b001c0fb89170bde1e841e383ef01de28144b04007831a078401a86050c4e21240fa800706f61b3e0fb891686f71e8493b83871f9e07dc49b86cf11762492003c37b096e001c4ae886f877246c2003c37b0f0612dc4b787a1000d12de0bc927702b60e3c1c380ed03ba531c016437b8f4217543b1812b1122013c45e886f096e21d4445837b12061e4445780ef0d8a258245ec14510492246095889110de05140aa882491230fac6e9887490df24444b848498f42175442489fd1122273c3678a0b0b8a21bc4b981f3127e132c7138879136121be2d4904310de4962448c7a1109227f42d481f503ee25cc49f922b25de21be05689011361212642481f512e5212684589cf0d9e1e3450547fd917a17d23f9d01f015a490c1f583f107de22fc90b90250d22378449346278c4e18143f981f512fd1fce31380350c0a07843f988290f4a17543b183eb07e20fbc43787fd0b4e17d445b88b90fa6212424486910d0240946e9486f89961ff60fa896e8fe7490c0f04627806a18143d281e1031a07dc3fe8a1b127e48443f98a0b0996189a3fec17924ee0e3c1c383d51f9e21bc0a3813d0ffa2094491486fa486056c0ee894b0196163c09488248ffb0fac1f8812b028e04f441289370b4a1ff48c24605806a07840c6802507da0fbc50c88cf12f2181493b83d5138a21bc512901f0146176c36284c50ff61f343cf890b230921be0128605128a49dc1ea89c505960e1c7e78a0f24fe277c3d18fff1176274a302c025112228943d1886f140224a43028157123e49645074157804a02b4068815712811816012814902961812448c02507d60fc41f79243203e4844923812b015a283c500837f0a262244425893c919f00944898a250f4607c4467894501de271429a89b5077253040688a0f03b21b3c4e9814327aa209229ac3a50f4614d2489c02507d61da42e59243203e4a340f88945248e46cc2f280ef136a271441282c70d8a0514091927d21c63d2a467c02506b249fc4ef48c9804a0d6c1aa894312f121d61f883ef0b5e43b425bc3eb07e216bc28941578d3a26d201ac1e1031a00d40ab84b70aaf009c50d44b7804a155c25b8027143121be01292ed2116181650786cf13a512de3b083f107da0fbc2d487a7096e1ebc89d92e301d241e435e85d3099637dc46444b78f4e16a401389fd127e067c25b8a0a8aaf00940fb81f114321e144bc4157831a078401a8a2d143e155c50381570c0a25420abc025145216a43d38157142a21bc4ea8875117705e40a482f482af49fc4f080ef13920e940128a290f4e055ca6089d5136e0d5444ed213058e3f722abc18d004a28a40f08035145a11fc2ab86050f8621d60fa89828c0b00940fb8a288aaf28542ab870513aa422c30289828fb713f40c081431dc9181601289128aaf28540128a290b520fac1f88511111e23ec32b40358f6a155c90b80350d5e281a01ac557006a1c944fe4035877a3ed445f9217006a181493e46278b4e0fac1f786272932122a313c3eb07e221d44478cc8806b1c1c32283eb07da00d41528f8e8aaf11fc01283eb07e20fbc930861924ca01f43da869106fe1bec2ab85111122212c24484cb143210c4514455794162854218c6cd006907860c68025133626540f0879f0f4a1fd44d041e1804a266c21881e108c300944cd85d507da0fbc0778987069b1b148c28883098907864d0818d132a00944cd81f50f0a255a0c9c5d3097d06360c681e1032606344d0802513361e9440f890b03ee24748c280ef130d06360128193133617440c683f107da0fbc1ec85e7069a247489d93d702ca05bc29e8825113a022c3e684bf098e132c4c880c5022d0d36012819303ee266a15dc71f0f524b8a0f0c19303c200944cd818d13421d8c3d283c708c222ec38f898b02ee0da41a6822f057610c60fb891c857703bc4c386c5104e0e0c15d41e1832600944cd85a51326169c4c885a92a6a26720c9c18d004a189c0c984310aae25140f0921106fd07860128a0103c221f42eb87da83c3172c1f583ef10e2222c46781e1127b25ac24848cf804a0fac1f8812b0296144c5074557831a189c0c981f7086224cc26592430256052c49b9499119d10c649e89290aae10c42e881f712661e9c26583eb07de17d443c88b9124221241dc9237091510c62ab893d12521d8401283eb07e20fbc4a28a01086226d434e80b7059a124443d884b102e190c1c185d70fb910c61dc802503ba163421880250f4622ec4a1cfed13bd25061f583ef101652320f0c025015a02dc0f083b9136922ee2ec83f107da1ca4a018f888aaf24f40a4814b004a22ec50789d30aae1b3a45dc14b029222ec0958929128207dc49b49418ba20fac1f88513111a22e43d3886f0bea135c49248bb804a28044fc88bb139924f64a5802503ee28920c9c18d032624e67e7925912570e2448ac0cb122924a601285a90b662802493c7d310e212420bdc17102f600b248ad3751049064e0c68627032615de921813d251a20921bfc02511de283c2d68a00832700940c985a30aee15f46548ffd06fe28920c9c193122304f40a38824832700941f883ed0326) (q (ReplayFast.packedGroup 6 0x27141e282c70a6a099436382b714521e7c9914007804a00d44cd8157203e28941bd8a0f0256001c1ec8a290aae1e8c4e9814302a60d32003c12b004a00d41bd8a0f1336055c80f8a250b5e001c30289d30292050c0a9842912f1001e01280351336055c80f8a2506f6283c003879f0f4610245148a190bce44ec9ab92e30aba05649eb92cb228a41e44f7875d0c9611aa0abc461025602b4012803506f6283c4cd800703aa25e42b5855f13de28640ab8a2506fe10920abc035004a0dec50780070abe28644cd85af03e210244a280d302ae28020eac025006a266c23081d502560dec50783eb07e23ff44e986271fda277c2f78a250b5e1c1428b91df041517be01280351336118409e8047025602b41bd88e70bde28a2313c025006a266c23081d51ffa274c09e8047025602b41bd8a0f0bce28a42ab8a250bdf0dfc1a645eb8faa082a1bfc025006a283c4cd83eb07e20fbc3cf88bf242e1bec34886af14020dfc24889470a2d155e2d787a30c091186012803506f6283c4cd9243144a16bc2308a010b921e0c06c80c903ba4c144a28389070e274c2ab8605026a25e40d793cf0ad9118601a80251336490c51280ad06f6283c230858f093226d406880d7018e25140f88979035e027c1c78129084d12662d7802507d60fbc34e849110f6212c40b88fd2426495c3d1849888c300d4012899b248628942d783eb07de077498283b913a626d4382869d101648621bdc025006a266c1f583ef0b8a0dec51284610bd62514a6081db0f0626d40568a01125223e22f5c025006a266c2e2846106f628940f881db03ba25e40568389070e0ee49ba8557136a15b450089290d9d15b69c484888aaf03dc01287a314524baca05449994524bac4e2434d8bb600941f683ef02d60d344e241d383a60b0c084806f0f15118601280351336052c4bc8155028a10a641287fe881300943cf87a30fea28a21bdc025006a18644cd418da016082a01ac0070be200d2047c4050ced00d601a808f134207dc230891c811f063401a800703ee24743c285e722760f644ca93d701d605bc2ad85610052264c4c6808f08120786273846e831b00d40fa8956806b07dc0c68035000e0784508894b0ad2156c4bf8295143507861bd818d000e078424c8428884b0fac1f688290f6a01f493e84251f2912663d285d50ec6491c47781f512de1ed43f94429926e15a448b41e186f60634003849903c210a449b85670aae24ba214d01f248618cc214807c83c30784923927d11de407c05687a50baa0fac2f780ef0ada1ed46f0456d8ec60fac1f883ef0fa6209c438848b137512660c680070f6a12621bdc18d000e0dec50a85690ab6260c50f81f7052a25422abc42500f90dee0038035031a239c1bd4499a42e0fac1f6901f094e17c47ca448981920364014437b945a28442ad855685474bb489d817524b2524c0b590dc831b00d40038619031a286c2b1897f1f9e49641c481f7122a252a0c6c0a713e615b425b897e806b001c01a82a3031a07d44c189710ab6009c4b9418d8be217bc0fa81f7122e53040cf895d031a25ba151c035000e0a8c0fb849906f612242ad862711da1e144a8449983ee001c01a82a3031614047e792590bd621d41c6849925da189c2b088488bd707dc3e1448991da24da1bdca0713f21e142ad89fc854717bc2f885eb0b521d841f583f107de11fc0c684890d221e8445e82a30fa621c424580ad24b248ac89b87150f5e0dec2ad91ed139e269c92d83b9271d0a8e45e85eb0be217bc3d085a909121a440c6847f1122230446785f10546012c0638372918326bc4db855b0f0a26c2448c1f7112122f62f585f10bde1e842d4876107d60fc41f788c1015a122c438884b0fa60dd43bc86fb11ba22f4467ca150ab647b450f88bb13a923062f585f10bde1e842d4818d24b248ac38a837b0ab647b43c289ce86f749644d783b903b2051c1bd81f703c20ce61ec83388f4316a42448691031a11fc3b083eb07e20fbc47a88fd0fa6212c24580ad24b248ac38a82a30f4122f61f587a18f5e3782151d259226e0a8a38aca1513aa1e844db42a3a4561c5415147a18772488430247158ab60f6493b89cf0f5e0564382864b1c690a8e92c89af07720a8c89d81d904de051c0d746cf8d3a2502302c3eb07e21c148f690a30a2d00d600380350c0a1c5436785610ab61e842f781f710ea063444889e903c226bc068809909ce045a448d0431f9e4964495892090eb27e449c89328d9f156c2b187a112e225bc2f7818d12ba530436747158c0a15842ad85630e2a07dc424c1e1122e24bc2028fcf2926496492783870192165427c93d700511c56476819f12e1181630289fd0c4f1c5406986268e2b35740fa81f712e6235449f46058f421c5430288f48e2b1e842f7818d13620ee42d483eb07de1c5424580ad1fa207642e28a0b0ad247b44b98149139d1c563d088710c0b240c302862783ee24fa244c3eb07e20fbc244884b11fa0dd43bd460581de46144df41e1927e156c49b4035806a078425bcfcf070e49da0f0c0350f4217540f0817924ee0a541c383c107aa22ec302806f01ea028c0ef858f096e440a302c7a10baa155425bc71f0f1e241c47b91ed03ee2492213c0a3037a4e2401f802886f707dc49b8295922212da0f0c0070f420fbc2f783c703ee24dc07781e0806b) (ReplayFast.packedGroup 6 0xff42454169829e06fa097c687025e0abc01182e319861e8c1e381eb174605a45f49369195a422ca498c5904461b1c65a8fcf07124dd40b54223a11631641aa822318fd05a63d081692086316465a86c706aa004c63f42e380464e0c3cf81eb042e2e8c3d0949317d24da465642a382d6165409e8e96825f1a1c61682af004607ac5d1812f0f3e1e8c661815926ae0a8c3b583d90bce44ec9b093330c2a32b40b7922b01520b8c3a3839b07722fa2097c02303d62e8c616812f19861edc8dc8be88f6f3f4c3138cac825f008c0f58ba3185a04bc5f488ab054632b2097c5e71fda31fc89d9043025e32d47ff8c588cf30f1c33c47a1877252a21d4c71f0751183e80c91ec854717243b581590732179c30a801f01560a8c9e5400b8016183a3c8c37d1ca61d6a3c5c58923210abe157878b16750abe360878b00460abc3448b28855f1e443d18b3d055e217c0f58ad88f2307ac56c85bf26d22bac82283b904ae031c06b81dd15fa00541ec862716791e2e0f880228efb0f1c1e18c828edb1db483a42578b7e095a096d185174d001e003812c83ff001c0ff460f800e183a39cc007118d1cce00388c48017001c005472b800e1efa393c74716a11c8e13781b28e2b16bc382947881c30b24132864281b70f5435983b304da4c0c83193371112036c061936d01c11be68aa877f11ad1b3e1da80468d83008c34386bf83e22ce235cc6b326a9199647b8761291a426c2be86648d0f07dc0114679878a30c2226c3c90899192e13683b907aa4c0c99b93db0186038407980f10c964db233bd46b02b1199e35e92e88c97164c1074627a8f6220c8c2462181e604222b6c3790cde08f43a4442990061de2125c6c50035008e011847500461414560856d0046295c21491a115862a643d1824b15160d54169942d11a22ada302c3d503ca16c60b7816a84972b042b6802308522b0c3d185e106de008c87d87bb03f62a940a88317155e2adc1fe954d1ee5011e2df886303ba011c125456d9482079c283ca570a0a008a125c3d101461882011cabf004607bc52b913b04962394560424b83ea29042f38fed15324bac53e913b02de07bc52b85a90f4e0e941258a6b04ca0b1c3028a8b1ffe0d5455b909d24b20a8c42b80ad155e203c34e92568497179c7f68a9925d644ec1ec83b920862adc0978a8b04231c141698355238e04ac9b081d8825f4f5491580a3035d008e55f8ac30b6229f40f781f514ae290401181a51581008e0978a6b0baa1e940f78a5703ea29041258a8b00462a642838211156d141e7e7925902960e2405693750ada2abc34e9213091b3a0c9384211800e0d5416983a5078e1d8c49d91ed0e0a1b1c47a88fb120620bc8fa879105f248341b887270e461afc1088847118e36e446683f8804705dc1b48023156e052ca474023a3da23d448191f50e3e008a125d3192456422c55b80ad155e132c239848d10f2141c714412f87aa07d452081ef14ae0f1c3d285d51fa6410c0b48aaf156e2a2c265847323da1c1438688f511f6159c481887d106e20bc8fa87910e3e1af4360901b045e03cc07884bf04962a64169835504160cac09788b284970f540bb83690d2a092c1a580fb0e8516c655f8ac30baa1e942d8891b14d51816915908b015a1cac55745ef879a155a2d8c1ef14ae1e941e68fd3155e155e36284cb232d14d63cf8804893f1ccc3ad449987661c5c11386ad053e4594a8a86e7008e127c86144978f6e0c1a230c145207910a68d08a990f620564214835306aa1d7438b8a8a8853179c1ec93d725d61ec407480f5001e4b8c333903b242a16ec557830714ae3c5455b91cb158244ec8d090fb154a10441fe8575085212eca5791450e9a0dbc7278a8a8853179c1ec8e6f295e3dca204c5c1018a103448243f18cda45d2115c22b26f50b3e3d482ce87df086490243ed87761ae420794d70c96125a012c64b081d001e00381ef00490b7e39c83d30b2a0b7c87f90fd0d9a1b2403a943b00750b7e16f92b0859f1da495992cd076e1c4c2c7858d0d521a8c1678107071e1be434786cd00e90fae1b7867883ab178c35486a302af1cec398803a804b001c01283eb1402055c2d885b7141e54d45124157804a055c204800703aa28a41e38763038e0fc41f787c7121a1e441f686c513890fb6012800703d603bc4a243eb804a001c0ea8a29038e16d40f5894502ae209c07789c482af102401281d514521d8c00381c707d60fc41f7879f0f4628941f68a010b6a1f4c3f588711116055c4e992cd27361a444da80bd0921055e00385b5004a10a44da88051012170c37d8157141d10a600385b5004a0fac1f780bd1e76124450784258d2254aa1f6c02503aa28a43d18a250f3e10243b18007038e0fc41f795350b8e1abc5078fdb086616c44e986fb0fa60fb2211d4a5120d102601281d50bb628a21f6c88b02ad0756012840914320754512913b02ca1ea42eb83f107da0fbc97180e90e3e1af44548544881300940ea8a2506ff1ea43fa437b8d0e40ca1a6c6c9084507563d7802507b2179c2a585470e6e1af450c80070b6e1d840e383f107da0fbc2eb88e90fb9055e00383eb07e204e428b403591ee4862003c025006a0dec507899b02ae407c51285af074a001c0ed8d5d03b2163450083b9076a26d44e9869d09321c14464877d016e23d44a2881901de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c3658af306aa0b4c17c8afb09ee1714053846501da03ac000803885f30e9417a870523da471c47d88fd0a1220bc42591d110ee0be4348869d015a083414f8ae08aaf009c0fa837f0246253493f81f70aae28f45978b11165a1b2c8c28b07120e243c1aa88f710b647b41a88b2729822b9a2abd27f004e30440fa837f0246253449181f7129e155c523494f8bca253c4a880ed01d6042412983870196254e04081e492a31b2c93f89510aae209a4a8c89d0aae2c6c5868b3715e21c1416983b901a248848e3494f8aae2d0a4a6c79f0f4a1e9c3fa8b42824749fc2f2876902450dfe0fa81ef15aa2b341e2837f15ba1e9c013855715bd0dfe0fa81ef078a2b541bf8adf0f4a155a1a8c3a106a1251e2f284f7251e03b40888252913b0e9444e474b9fb6543c0af46cb8fb61b2c06588248d971f6c0ccc1531049048e2e5901f251a1b2c4a380c1104a020409184fd03321a043a585528d97407c1de85cb12923f6c7da80210d95182e1d681c705a6182a4a5c6072309054e1da815303b125262f28769242e172c80f928d0332048c412494783ee1e7c0fa8901146a28f42ab87af148d251602a8a64928729145238a3329da28f2317c75106f108b6116804d009218ba4a0c63d08d515ee1e5857a924f1b1453a433784324b5419b825900ce08ec0638926866f010419b93c48e3b1c743aa457b879a29d2180c57b060119ce39d8672927f174c8d5493d8b1a44ca49dd0c707ad24de82d825e8a4b01140208524848f00f4123493384b6553c823492f843a096a495c1c5204a11aa494c06d00c6097a493c21926a2403a492c35d21aa155200bc0172799248e2d485a71659248637286eb0da9247e253846e89431bbc250491da03a51e248bc37128d1245622e84511cd1244e218834d0075241638b875c92030f0c1e28a7491f30db483848efa30a292a330c66d08d90dee2e98473099612fa133c66104cd058e1bd816291d313dc94948e5899e2942205d49b0e76102a46ec401053d21ce0bc85e510e513fe13684fe8a4f01fc29348d5a586295451f81311511233e2658ab2919b0a8414f804d00791a2e34580ab08f9097612e913708d50fce10c8fd486470f6435386ad06460fcc464c6d70f39231e1eb82a0830f0d8c0c348c5899628f245ec8bd250523062c790c4917b471488048b3844e4d449af48a988f6015a448c71f0c7521d63a5874f0629217e00193c8904f209c58d8355161908a6114829e909341b4020846a908b13ec2a9482786b20d6c61e40398072168238ec6110e39102e27b81b902ae102ca9e480b8dba0a7a401c26d0ff91ffe891918b20351ff61dc93be82e705f40b943d7818e0f5a3f9c5a90b4e32ca3eac39127ae00f23cbc5e507aa07940c0816a82e705cc01446f589962ad234fc173027a06fa108d3d504210c0601e839a85eb174c265870c8423052408d922b018e00a40be82f48043179437a83b900420f5413681e501e24efc04040218f2e07dc010879f03ea1e943fa8a46804307dc3cb86f51fa60ee493f85e503ea28d451e8a390b4e1f24523876b07b2239c89d93d7148a084451b869f26c2174c265847303b20c048678691291a23d443e84c10d7a0082108c3d9049e28fc473821114891f261e28fd30aae28f23e1c3b90b8a3f440e9c1d303b9038e1ab80e28de31e9c37847978f2e1bd23dfc7a102f2155419a910300de163c01480a31fa11ede03780288f2f1e840bc85e506e24e8c0e194a1027a027401480a31fa2163c2a88edf0aa51bd62f486f507aa49dc07c47278ffa49c237ad1b702f20dc40e18091294206fc93b8391070e03d400f80a3048e403c0d3949b02c10ad636282b523091afe59e856919711a1e00f81211f9114d692f92690d0109d613a8475025d11861dd8fb484eb04bc011868704ea1c9c4738cc30a6a3f4c39281a517d21e7c2304535825e490c09e928d004614d40b58c2c8a6b32b44738cc30b9651fc313853517d11a963da86b110121adc2b9c707017d15b635b8106840b4d542b9820529f21f2224fc619108911868dc8c2c85d7203c1cf83c504ca0baca3e43d781ae00a2157c4f908c1049e37a8127085d09d60fb86be83534c0436883d70f5e4c843cb872f01f504be09782af004606a424f86a509c21eec1b8856d0dde1d743ad8717017e030c37284df0d764a7c13a8749079e487a2b6c3710dde1d742b6875a8cdf19bc3a446a5859a1a9224fc49f035204bc15780230f7603fc1f383e10c06137c12b83710efa42f475f423f847e02241be477d86e2515224fc1a9055e1eec8d0952706e21d6c24f875d0dde513c9e041a9804606a4393c1f703d62e8a352c2cb177106a60978023059a0abc0d4864d004607dc5f4464d87aa0ee43d0816b094705bc09e86a4835304bc01182cb03ee30b2097c12f0352008c28281eb1749122e9e38908835304bc3438cc0825f0abc09781a909c21a24011848b0f3e1e8c18381eb174d122e01181eb004617848d0877d0a0a2e9c5c987bb10d243ec23984cd1e2a2e248bc8b9b07fa1af47a784a30dbd06a60d481eb004506a60978023035214145b18ba70f4617840fd862717250b8e2d785b3194906a6097802305aa2d8c8ae8b930e4e1ecc2ef83d90352549c074815921f6180c9b0800f01522e6c36c935f1712104414f8b7107fa19343828f4c8447) (ReplayFast.packedGroup 6 0x1e8c5a08027066107fe3a18b0b26b22d043d1897e80ab0ea459f8b2b15da015416380b080ab0154058c0ef15fd015634e83a50b6602c45a087a300a902c613283c50d3a0e942d9913b01da03ac0b284730f5e03a497186bd0e3e0adc40d881d101e23dc341883b24ae0a34a469219015a02f405d80b107ca190456d825326b239645998b1702321bf40ff405580aa1dea1d4cb2b07521ac447580f914861d0492192170d022d043cf8991060613fc4a949918d62485c3cf8741168225ee39189538c4e2bfa475c6b123662b6c3da88050b862ccc47583e727360be4585815d16420fb409c884c91d746cc24c8b41100a16340778aff0b862ccc40486fb15b60e8c3588953162e25ec1f0899116160b4c09c82fb11d620aa4c8c6b1273e0444373497b900a170c5998adb27362c2c0ae81391dd1254e1e880ed03ca03ac0bf81b300a6086c14f474b8bca254a1d4c99513220f9c1ee879f165603bc1d44345838e3cec277834487532bb41d08aff04ca25ec56d81c70b6a02f43a58b1707522d043b1899916160edc38992cd0d22495c8c1881505a21f3c0e8831582560db418a4999817a071c169860b1332460a1d4c2cf227603a49718b0b02ca1af41d4474b95da02f416f897724fe2d045858b390bb61d2c3f5880d1e76495c4ccc42516651d2e23982df16821d8c2da81c70fa613bc3a58b3292f72bb480f9243242e22fc9d7807d015a04ac348897b241e495a4bdcb0b0df6082c58b836712f526464c88995893e03e24c8c0ef15da2cac57f8265058e1ed44c88b17132a2d042ed9272932b0b1c1678b0b06aa0d444c9c855103220dc2ab499195da0b1c13283c507420b7c4bb8b4116161d8c8c2890f10b642740848adb0b6a02f4173498d95ea1ca457e498b948a51fc5804989879e08f41b3808328c119ce36f80fb048219ca4c3c6ad0dcd0e2e7c4827484e70e2c139933e930b0ed49828143130700b40ef498188e613342eb8f049043227c41047e5804e2ce42eb81590d5a1ebc971871f25d21af489d86e705f205942638b2110da106c3f2883c92ff530419e8b3292fb0d5456848759f323edc2298e7a87ef54442ba83f68e131c2405b80b515951c2651880bd1465108605680b5208a2b7220fc3ab0e11093e1dc824e846b0db411093c084274bac453937083330ed43b583d90bce0cc489d93d7265a19f411a821303d20afc07488750f3904ce89d80ed02fe00b40cc4131826204cc625400b883e108400549679f12059c4b3497b848a0de2343c9090f96401224cc34d0931186e0b387292009042603e861b077a1da41e880ef24861a1c091405781da03ac084825300ae0e24065802d036647024bcd02b200904061b386e50dce1bac35480830eaa1c1c080837892ef1c4c96683630d521a8c04187548e971d2c81a497187fa3bba4b7c70529011d0e1dc80d112dd1c8e1e883b90e851ade1d983d106c60b5c8f39421062609c49bf830d01061c8a198c3b901a20cc2347d4f3168915b61a687ab09332014404858d0d6e15b4383868f0d9a00ea113c1590e2e1ab4a8a9093044e1ebc24c833922c923363d792eb22291a9e1dc8970889b059c226410b823e010446681170d5a1a9c36e86d9021525ce2fa88b710fa199c42f4331a27619f402881d883ff07fc198497187b2179c12743d38f5e0f4a4abc27312ad25be9ea81d912db050c412496b876609b44bd9000866f0db432b86fb066d1c8e3918f268edb0d9c11e80430025057e86f944302bd1d0e13687430eda1ab407d80c327851d0e13683d10772404c44480c7073603cc3a14969916e22e448188f71f12298c9098a9c92cf1ca48f54965a3e63e224b1c4cb1295257e265894d8e5203f24a1cf89230a2d6a3a5c5e30a9b1aa43518082807300e40fa895f03ee28f226bc3a1073e2f020f9c54d0ea500e626b879f007225344af80210e9646da01cc95f0042135c3cf803924ba07cc8db849f0de1153e3d287a717e5135e0fa895f09ae009c2a7484983ee28ca2a7c5e500720f543cb8011001e4f5c4af802103ea169c0fb91b71466291ca4585d308e629144a1869d242623d447e890310fa212c30684bf24e2474438f8419087202b42a78a3b02a6094c2c7884903b5258610f826092bf03bc01c495d89ce026c08b493b9276082a27dc4fb25611d2e1de85cb203e4a349218fb50e95256e3d38bac92af0f3c85a49559692484c5c0448d8d3a123249dc93b106124fe909869d017a123249dc84b24e12486046825a9227244c37344d789ae2312489d29f1241202e046821b1016045a42fc4cb127d1ea61dc893a8a6b1eac489430d861a217a024c0490a6915b63d4856c92a30ecc8f4494f86e23f3249ac7bb0eb9248e3d783ea8ce3157c4f2449d87961272218c7af08610b7e3d582de81bb0f3c06e4669874219c2232c3cb08c9155e1ec866881fb156c07e418f8532063a24ec1670939048e30c8934814f0eec9f340398072029c2ab81f5099e2c72053c0390aae048c2f981ef03ee07d456a8af9165a28f43658b07014e009c593833d165d048e2ab81ef03ea048c56a46f589a61bd243bc3c5078e308a2abc4cb007114262d585a716bd12562d385a5164d0dfe10681e5072212520eac1d52a550be627386e680730dfc0fa81f70bca49fc0918923129a009c608855716022be45818a3515ea)) (q (ReplayFast.packedGroup 6 0xb9c3b183c5058e099405e87b508420dbc9668691051e460c40a82d10f9e19ec3ba4421893e0b9c1758425017a099416383a30b6a07340e383c508423164242920507ca08342118f88884309943b184730bb61b1431d90ef0e3e1082242c729012e0dc41be8ea31e86546c86a442583f230ea175c04903f22dca024d01f24920122173cc5f03f31ed409dc36f0e261d7205dc483000e0b9405d8bcf06aa1ed404b920506e20df431e835d0ee62f54495875c81770b9424183c5000e127c1638265017616d405e813b0ec60bac173881b10ae0d443cf83710c010726362865a827702f40e38265058e0e7c1e28007190e0b4c1aa813b0c16460c2128cbc82770dc46c340bb84ca0b1c1cf83c501ee140c3b186430bf62dfc4cb82d306aa12e4331880d105607e43fb87e30cca51f42c481c90a9a517c14582f7051a02ec34b84850d3604ec38087390d86518a332c265058e0f1440d88392775198627a820a8c87099416383c50bf62dfc1aa84b906a2215440c82b08bf70b942f5d01f009301249024503873e2eac64385cb077a077480f8355025602b42f584f584ca0b1c418882d1026215c147850306a1120e003849f09ea120c2fd8bc70c831ed44bb45fb838e0f1416382650bf61d8c3da897709e6314c7f6927f0b9e316427786c51fca162a2fdcc5f0a630d84076817701d6025c09f81ba89070f142fd8bf11fda49fc2e78be90d8a120c5f187b509e5120e23987630b6a071c09c84ef01621f143f5888b120e21fc79787930982131424185310a2517ee2da83c5058e099405e85fb0ec60bac40d92408c03025c9028ea306fa49a411793130dbd0bae16383a3038e1fb417581d08bf70b1c13280bd07461ed42798cbd1e761fc4409828b0a9b08349024537812e0d942fd44f5800e127c29b82c704ca13d40bd8bab16e60b5c1b0817707a222441a5453782f62d4a27ac2e5078a127c163826502f62eac7f685cf08e61b1478287b5098e0402279c3692a561534a1e417b8b960ef40ee901f0c6602140bd44f190da469c87744b9845e24c224fc2df092f44ec45380eb035e022c1be4487874a0d5433295128843206c7e5910287b71d8c2778fc728210ea61e38fe682f70da40bd81c284af3fb42e79272840f05e40e141ffa0520cba0e7c15106de02647f7407b8e5601ea09fc13f029a00a208ec79918bd01762df86e880ab11cc023c0b111e9001e003832b008e28f40f5850515a9011e3dd90fb008e3fe42f088cd1e2a015408e83c707fa11d402e87a3040e073c13a8603098e11cc0ff81eb14262b341ea91970ffe1af4a43867283ff1eec3018473098e178478a811d07fa233402a87a3078e28c425c8691232e1af436f41cf8f7643ec2f08f15023a0ff446680550f46081c2d6855d08e6106c26481cf03d6284c56683d511be07920e7c4ef0ec628c40ff81c7039e02c446541ff9462071c27785d90f461d8c3e983f50fd6222c4838f2f0a223e2451b86fb0d6e07fa103c0e50e12121c764869d29ae3b82023d0fb0f7616fc7b38275092e178446686011e2a131c37c83a9040e1e8c2ec84210772095c02383db08e6284c4c68af515f647d477c8fa6884310842398a1326d22b845748ae501e60ff420d90511f2910862d98a33147e28ec34e921307fa117a103ca47166e2c9427785d708422bc482280ad00164394103442188e616cc3b0869d059a02dc992917d10f60e0c40b864287531be459a8b23148a0ea424f8aef07721084023800b16325174438449f8ec611cc591841b07fa16b452280b71316002c079887120a2372c05844978f72127a243cacb03d628ca1edca3b0c4e2bda1d4cb43092e0152195d1d3000d088e34e822324250bce430881484d34f4c9094223a63623f2109c993213907fe51c81eb15a1047651f81eb15ad02c62eb925480bb2b740f58a4480ab291c0f58ade801716b423984c90445001e59583a9167e001c07c8a4300162c5c1e1805526d22bb44668b4100ba0f841658aff07aa192c4018b0b0f2e4f841698b390d7a1ca47c4901b121208bc057c83b19b901769b48aed162e0174585864b12a501761e183a506aa1b1c1f48b3310aa1f0c481877680ab1e8c4668b408017290c4668b410f464da44bd8aec800f2cac1d48b3f00aa002c1f383e107b602bc0ff8b41016202bc58b83a50b661d844ba9185120e242448587ed11ee20ec3e6948d27621a4437d913516160b4c8f686ff1666530423985db0d8a2b6c0e387c50f360aa41349179098a0cac9db805d023a14dc0e8800709e907fe58b84730fca084c58540afa4fe03b40578b4101622ce42d991850d8a241c48588f70f9a4ec437d80b91642139c04d84870cc24d1205cc5d708e6132445640af81da0f442f3913b01d605fc0d98053011a086c4058117053e1b642a3400b80aa2cac1d48b3f0b66002c58b80af16821e8c0ff8b0b0172241c47b948d2762089e34886fb226907fe3d183c3074a0d541f48855120602e6077918515fd02be58b81ff08e6089c3f28b0a80170ea459f8b2b00aa07fc56d927f16724d645a0800b0eda2bfa005c7a3078e175c23981c7074a16cc3b089750d8a4614483890b121e1fb447b87c50f9a216ca4693b109e613c41f486990d261bec35b8b0b05e6074405c80af276e002c25e41ffa9821d0c5998b0b01de2bfc0ff8b171ffe) (ReplayFast.packedGroup 6 0x4c6451f84ef0ab60b5c1b183b5146a0f441d287a70b52203c44688f70c56195c37d86b723ce0c4c424812b061a0834132869d0a260a2c51e83fb015a172413b84aa831f1bec35b86428287050c0fa81f71471050e466862303ea07dc8db8a35148e0ed419b835307c219941318265109208641f9829b031e050c4a846658f4e198e2ea9272866f46dc3d385e90cc600843608f89120e23dc19b466383ea1e9c424865b85e20d42321c2cb21a5188e0fa81f7146d186e58b8b410e522ce2211c76b07b203a497184232275180604b81770bfb24440dd427d85a60e9c42b827d105a517a2c2c7af0da21b922a6d2850eb1140e273846c89e71704451427d8ec2215442b884711ee09f20b8c17128850c261d5876111ee0c220e0c369038113c6348936e89330f442fe432b88420caa23dc38902511096a0d8bee88470afca5b44218842245443a44218896115c22c8e6c87db39eca6c84451ce10caea918e7881772fa42ae8be28093191431186ba80170124a97800a806f16541bb400b80924e6c02488350016140c02487b518d21ac417c83ed0016062c41a815d28b2079c5ca8b9d171615ac4b8400b809254bc024939b084201243da86b1100a163c17c86a5065602ec0058c4f17fe30ec62286c5006e21cc62c400b80921a9405d8421078e1ed440486fb18d246cc358876307760e7c0058b9518e2329c0e3835505a604e414782fa884301243da88050b1a3fb419540bb809254bc05d423d823620920e4c1af0b1e16340f2838f01da20940fe8128817701243da939b0d4a126462f800b1961012602493ad039202ec02493af084902ee0e481e70175055e2ec861a817702ec0e4823d0f6a012496686a90d461a441db8fb5275e1c4c5ce80ef08422e8c0ab836d0ea910865b282c704ca0d641e585d90e52059c80288991142203c4209423065e083416890e0847b062c02493af0c82196a0e4c7b500921c4c195810186de1d7205dc049059e4ebc5d581e700920b3c210407d83d2490a024c7b5020201f4024818b01762f72024c7b50092040403e818b0176313a024c7b500fa062c1d3804924220754144953509e61534077823d04ca002c5ca8cad18e2071c0e44107874e09940e440498f6a040403e83a7031602ec653810718e201245ca81c7027211ec2a6842301de08f2211c76307860b4c1aa83a704ca211c415842288f70f0c3da942525d24b8c89d8c1f0d7a1c7c0b282c709e10d368d3886c820f01f40c580bb02f60da4077817707a24d745ca8c1f10ee15340e38265058e1b1431d876308f64642024c04900f900ee2e387b50d5e10cc383921b070e1ad41a6810727d200ea2a6c07d0316108605d8cb085bb0b740a091c0847b108460f407d8c021534300807d0a062c2a03ec60100fa196c16983550b0a079c11e81d505122e8c5d590cd0d8a190a11ec643173a1614a2c815d0f6a0d5416983c3074e0994163866317561d8c68d8d191dd21994423822f10560bdc106825b0136023411e8b8b173a2e54208884c8ce7176424e872902ce25e2331c7b5004e4ba4971913b17461af438f81650bae43bc41090048b0b1ed416983c3074e0cac56d85c70d5e1ad4a9a8585038e10cc0ac8b3315fe1bec5a0813904ca082c3b194348cb72c5c0f38b7e8c8703bc5b2460b8d461aa403a815709f5180603e87b51052499430c832b0df618045e38bcf17ba2f8c1cf835b05a604d42d682fb10662184a40894917d1180607792650df649843488829065618643da807d11ce2524921901f025602b43008bff189e314c62c92570b5a0bcc9334601874e0d6c300860b041620ac27a8837093a30b2305cc0d18f231c463f92570b5a0bcca404601874e30d43308c868bf72e542648b8a8b0b1ed42e386af09c61ad444d84328a9b2bb4212c1e716a508f63da81018d5e138c373407d80fa08f43da836706f21d7203ec07d084a1ed408084e306560d6c281c1e716e5109603e87b506ce040427184e7065603b493f905103ce2d945a98ba317160b1c20d8f3e845b0314212407d845a0d9c98e807c895b025c7f8449f931200ea242c4dd2401120e8ce890a88f70b444354425895a12bc206847b005108b61de85cb243a08b2005c0bb07761ac400387b508c20be424c88051012163c2c685a30df610947f693390906002c63c8c2719261b1401b8873196900dea0888830171002e3b19339038e04e4239800b181a082c41580b110e630b2005c6c510e6176c2398763073e00dc169820b07b620ac4188c99108e212c1318fd7001500de2398c6718fe0ff401b4483838e0e7c6438cbd19420b4c1aa813907fa0bec41588311066212c430800b0a2e02b42c2942a806f13bc0588036884b1ac43da88050b1a118417c83ed23662e745c583fd1fda2dfc1aa842506e212ea212c3711ee50a3e4158833108e1f3c1318fd71e5d02ee0778007093e02ec61a828f0f6a108409d8bfe884330345dd804916ca0e841698355084207546138f3b02721fbc41784238a9a0bda210cc0d06aa0b945dd804916ca1ed461a8763185a17641a28c270bc644bc5fb8c172336025c90283710c7a1dca175c85328390b9ea5c9204851f001c147864117fd0a3e3b18bbb0f6a13cc613817b16ca3fb493f85cf068a30b205dc00701760a3c0fc8bc6851f001c24180bb05d60e8c2da81c7093e))) (q (q (ReplayFast.packedGroup 6 0x2fd232bc13303fa006c31588ed03de2d62315c1fd026607d4579456981a61e0c19c82b38082045a0fec01b03fa0acc284d35d092d0b3e1df8422835b03140d642b3859e006c0fe813305661e943d38c5118c207bc5ba92610812407c3488bc9015a495c984927085670b3c0fe8133003607bc2b4850905662dd420485ea8567174c8c286c5120e242c486888d103e219431585a7099617d41598657236631a45b8855b16dd195e5a38bc52422156c5e1462b96da3134908924324ca312c09586fb0b4a156c80345698a1215a428485d316ea314462d8c610812132c5e48879113a156c2b0835318ae31240a5865e8ad3174c8c286c512161f342b4840916da2dc42658473017212f43158b6a8ad3461448587cd103e1b142e982b317822f142658473017212f43158bbe85670f14163826509720aca284c29516ea17bc5b6440990de1e8445742cf803607f409988ed059e1e940f78b74859f006c0fe88ed02660adc0f78b47059e2dd215bc4e301aa498a13dc0ed01d64dd403f8409104907f6099801b03fa09ec01c81f5160e2c242e892e926b21af42658473056e07bc56742b7878a0cc457182c711c109ee0fe823d003507f609981fd03ea2c3458387a50bdd07f60f7813303fa1e943d38b75105231820fec1ef02660f140fa8b0d159e3f4c8c286c515c6073e48582c704ca207c15b419981aa1acca7d850c8267066400d827b0cae04cc06085090a62073c11581ef16c62d7c5ad8b6116d217442ad87a512c904ce32b81ef03fa04cc2b441fd83ea2b3457c8b0326321e940fe8743275e2b8431f8b008caf053401c427b8332006c32b814d03de08ac1b7872d16c62da43d2869312121f2c298872d16b61ca42e984e303922d842ad84ef1f4e14ec5ae841904f508ae1ec85e70455195e00d872d033207bc2b4c1f5159907f60fe85630ad2309211ac7a50f4e30da0fecafb0ab62bf20ccc23503f904ce0998198857307d40f78adc845744ec9eb80eb027e06bc0ac836f045508d69ac81590f5e08d4971423d89c605643d786ab0dcd07f60fe939b04790a361d082c727dd08f60fc823d0f4a0a3211ec23d051b07bc0fa93af15bd08f60f78641275a1ed49d7871303ea00e49668acb15a22b6434883a1058e09947c483a9120e0d4c40782b9051907f600d81fd047a1e943a181ef12b508f60fe801b07de08f2315c4190517139c13dc09908d908f60f781f503fa006c13d81ef03ea07f400d823d0c564612096c943025909ee3a18ade83fb006c0fa81ef03fa1e943d3895b01822d0a0fec1ef0516030432b8bad16ae05340e48ba71742156c0fe863f173107f60f785a909c603040a68ba706de025c931827b01d603b40fe427b8ab617444a781bb171e0594267841b0bea40bc13d4657851607bc33382cf018205345a881c9169e156c1b785a90baa1a4c483890d11ee219432b85f50df6131c2678b4b0132199234bc12d13da2e4a349c60d10ba250a333c0c1059e2d52145c1ef03ea199c5788b4315be1b2c98c872d167a2cdc1458b2e8ccf07bc0fa85d5047a16a41678acb0d964c643968aeb15d22b9c331c55b12c50b3e13282c70cc508f62ea8add0d960ed498c94cb195253ac4b18b2c83930dbc04b8fee81833ff491580cb018207220a6c23d029a0b3a332c46d0eb241e40e142cf847a05e404581bc84430db411093f4828700fc87540d7a80e436a00dc14303ee07bc06b801b14e64924525401b81ae07bc0fb8143059e29344738a910d8a006c41a8a6080371e942ea82c700350b3e9cd924903de07dc5248665059e2972332c265058e17543d2927281af07bc0fb814301ae2a045398a4b0f4e0dbc84588bb2632031c53c812f14f6297c145c55b0c7d035e0f781f702860a2c010812f01ae2a3c52683b90f421994548876b07b2179c9ae84a327ae0c040e54665a0862a242ad8fd3150e1e9c2d485d112c5035e0f781f706de031c33280d714b919960fb81ef14b61e9c19b8a4f004204bc08a862b920e23dc31582270cad0a2e1e281ef03ee050c1458a8f14c229343d382c70cca2a443418a87242623d440c866721dd1a0e89d816f0f0a179c3b585c90f1a0e6405585a1085e19ee30a81588ccb099416385d5151e1e9c939428b83ee050c1b7828b0cca422c9158ffd29c216349b0922b015a422c1c783d90ece2b2453894e9156a1beca72466583ee0f140f78a4914ba0b1c1328785227604bc0b2836f02b24ba449187af262e1af452a871f056e2084964428b82860dbc0f781f70f4a1994a70867b025e1a0c0a4922b1ffa02b42c68fed05163ff42c68fed025e1e944b483b51f9e48ac0a485d506de4d841c78767230a132c37d894f120e17d43af8a0c8517531455994cf14ce2a541328115120e203c47b828b26fa195a341c1f703de1e9452d8a49128a294a33dc8bb0bde294a332c7a50baa07dc0f7908b12362922311c8292915185e5ab8f8916910cde1d9836f07a20b5c427937f04e2020a06bc5e706de056438b94091165031e0a4922b01ae031c0d7942903750c3655e8f89152d09de88681c48287050c0fa81f7236e188c9d78a44831f171c7ed41438bd216a43d3814303ea07dc8db8623263249fc51a8a3f0d824d642ad85d1148e063c263894a831f07d40fb8a350f4e185c47b8277031e195a13bc5e924fe1b040fa81f7236e) (ReplayFast.packedGroup 6 0x1d2414582bb0b8d0a2e96488a1108221b2067c0a1284a171a050c0a1018a181a050c1ef018a02840fb874114a6033c0e0c5ef1495033e2ea8763018a07dc0508a5301ba1ba498782390382141c17a84cb08e6296c07e85f50b9a22dc0bb887d01621ed41bd85391a9903160f780cf018a03bc00d935d01422e445a78b6116f60e9c1638355113a084c3d58b9e819f07bc06280ef00361e149ae80a1261e033c5b18b7d16a20e9c16383551ffe084c3d58ba4819f174c9ae913b02ca033c133c55b099611cc2fa88b710fa225c260938d2591033e00d839f16be2d345bc82c706aa3ffc10987ab172d03160f780cf01422e445d08267018a2e6a133c2390bde2d82062c0a117224c3c0624257858e064e1aa83a8818b037426581930ac22e1c04c80c503c1064e2ea894b01de2d82067c1ef01424c3c07780cf24fe064c5d38b930bde2d8a0c9cfed0b9e05dc389855b032617b4133825709962d7a133c7630ab60c742fa870d116e03f4390894b10fa2d7c5b3837b08e602c43da841b04ce35320c9cb99099611cc2fa88b710fa064c20c841b05162e3a067c0a1261e03bc06787130b560ca42b38665056215e62f78b4c85630bc42f782b08653174c1948b7912c62d6a194c5d30bda0f1c19485788bdb2d344b18b448af315e42f643298ba6215442b890311ee1e3c31a86c506522d7a2f6c3c70bea22dc45c88c3120623dc42d878f0562252c194c71f0d1e2d8c0bc85550f6a0d7419445ab819e2e9c0bc80ed124a24c2067c7130ab617440678943121a243c432885b0bea15e42658b4c8af3132c158c3a716be2de416383552139033e5cc8b5717062da41aa84cb019e0d42050c0a10bda18ac2d585a529b60ac401d8ba085630f1c2bc80ef140a195a050c1ef0141037e93f82748143037c3c280a10562171e06e8511877e109e3d7842285630f6489d85e70ed6171ca12865126a622d20e0c55b04e9037e05080df023307dc52a40df814203743a080df04ea08e408c856729be501ca338161129d046693b83c1070e05e406e86e90baa4eac25691ed0e0a1c3447a88fb098e240c447878f0e3e440c19a88c124da13b4288851507f604ac21384aa81bf037405086e90e8217542ad84ef02323fb40bb858d0b2e0ac4256870d23da1c1400484c711f604ac447851107f612ac05180df007e0702158c0a102323fb42cb858d07a205dc35782b10d86501c26d90eb22223faca9646e983ee2932256c1f714b50ac608c83d102ee1abc36184c701fa1c7c25641198ab617343a484c71f121ca4483890911ee1f2c96481650dd2006c8f6811905622d9a08cc6af02321b0a374c4c707aa1b0c34886af060a1dec2698a5a895b0da4929449382ee12b200ec55b0039095e13282c704ad11de1638ffe8563241c48788f710b647b43848b81051b0d541a842318ab61c3208cc3872755033e24985f4818b18f490240a189c6498c07580cf035e01ee04b94908063006c1cf8c1109c603dc0c58b57133e2e0c5b4826505a60d5416383e910aa215c40c880f012e498c0768cdb015a0314158828d023208c4018807b08ee028206ec0dd0b5616942d386e90ebe07d456a9319164d1d7e17286e9003603bc0b646e981ba168c7fe87590c5707dca8240dd8dd21d648db931902da07d401c88490d76174c13a80dd11ce07dc51f8a3d0c56291206ec1f70eb21ba40b6803904ea0b9400d81f50ba61aec42491b7263228fc51e8a470ab621e407e8a450e52037451c416da36e0b940b6801a8dd31ba43acc2e50e2703bc00d470983de2d52374c6e9211648ac1b782e50036443432f46e985ca006c38492eb0dd11c2638c93910e011ba6172801b07aa49dc13a86e90ab6181e0fb86068dd30b9400d83d524ee1c4c3a0827506de17343a48f890e5224243e586e92592059407880f30e111ba6269860783de29522e6c5d10c0e1d2223ec47d0b991b0e0f286c30dd11d260f781f7149d1d060fb81ef14b9122e2458f88891b123453247398f5e4932395c21f28a51c5e94f86de8cbf03c4079865e8e270b5c0bb836127be03c4384c13f037d1c069c3816a8d7f25545bc46498f4e2cea2bac7a5167904ce09986be893f1e9c2ba40dd8e261a041db83cf05ae0d8c18990e90c92037424f4215857e0852107c5c921f2083a37ec7a70f4a328a2fbc7a512b515d63d28cbe8a5b1e943d38b4287ef54441fb85750bee14b2221c4431f5d1be680c860c8dd3079487591e48d874794025893c833b43a40ce46c1811a2582337c66f0eb51aee26988c483d307a40ec46b98c2a18443a446ab81aa1ae234dc2c921dd1a662ea84cf12951a4e0fa8b288cf724dc3724667815a0a32332cb5d0132140c1ae89308cbf04fc0e246578b5616945b046078c0e3e22315c55b10f107f6a3381fc80670914019456989c615a2015c7a10772128c7f694090faa07641cd867b00550966a0395488087096402194b885ff4c9c17f456382b21ebc48241fd815200a20bdc4cf0ac217d2099c5630ab62cda00dc1fd0266006c315865717f205ec60183d90bce1e1489d93d717fa05bc0f78b5911ce10240168c01175e49643d3863f0ab62fea0bdc7a5026607f432b8bf90c56006c0f78b59052a10245fe8baf0996197c600861902f62fec4a68bf48cbf1e940fe8133003618fc532855b11ea2fec4818057022a)) (q (ReplayFast.packedGroup 6 0x284153801b04263e24484883b0e520b4c1e48355057508ce1d38256842702140f78939175a05ee3da811986e250da050c0a101de1c4c04280dd03de3e24484883b0e522d9c43681652a564a5c17340a1810a03bc61b9211054500c6042853711da00c4050811903de2df208cc17b11da0214077801b0a6e084c3b080310142080408c81ef16a1046616983cd0232071c316411982320a34487420183de2e9a0bdc085014200c407788ed03de2d8a050c14709ba09ea018c0850a6e084c2d480ef003623b4018817b0402028404c808e814307bc0508b768403138c1e683ab0b521d8423f82d30e523e24483890911ee20ec3bd877908521c0c37f825705d2071c100879b04d61a8446c873304660d5419642e981422d2a0bdc031010a03bc00d853704260eac47681ef0ba214bc2d48119120e243447b88650ef61de434886fb090a05ec5ae403183de0214077853711da00c2151c1ef16d1058e3368162842723b404280ef0036064c10984e3060a09ec15181ef174909ee93b838f04f50a8e15181ef16aa095c5c042a383de2eb2109c0ef11da07bc5b34193aa6a02120a3c4f710e502862b0869881170e7c0c9408585d20284042808b01fa051c9ae82a3061a11ec17984d307560d5444e87af14d20b2c10944d383ee29ea186c8e718522f941d3830c85e70bcc54b447b83ee2ab2174c08b028e028404280fd11ce0374174434386aa2272186cbe5068631ea0a3c2a30142021407e913b02ca4d743c288e7011609d40a3801b08f6156c2e885a509a6099c186447b8ab6174400d85a509a6099c3868c20828f02840428785011609d489d935d054603f40b288e70ab6174400d85a5028e099c5598a95299e3ffa0a3ca8114be18fc53c408b8142021489d816f104a051c045837103890d0e1aa82c706531ebc109430d8b4a17d438688c317be31cc146c85b05190a8e975808481fb23b409e8682810b07dc15180fd010a2af45348a7b039f0f348c286c5039d0bce9b48bca854707dc04280fd014204f40d282a3047209d45348aad1576299447a890305160c32174ca891786312c9b48c5485472af465f8be726d232aa0d2c13d291503f604280a105460ca40d2847b01fa09d40509277070e4cf42c783c700361754881871f0f1e241c47b91ed03ee2a042f78ab281fb03f4269855b003617542d285f50e1a22dc4818f8905d23fb40bb83d106d2163499e83890c3e0d2a174cc0f05e62f4207ec55b003603f41a183d1119e183c174447b81420214194948a85d315ec7c489270c69069619482a3010a0694050823904ea0f540fb80fc85173fb40bb8369051616340a382e903b503f6277855b08f603f446791ed001223d409589031f12132c54a8369291d03f62ad847b0baa16942fa870d156625a407e8fed02ee0da438f858d28724cf223dc0dd14c22a1c31f8a8e834b06940504329810a02842e4813d065213d493b432986520284151808504ea07dc277855b027a006c2ea847b0a0e04ac004891b14dd141e09e94931aba03240d790dd00c60dc40dd447b8036156c1a184ef15020024267812b129e29da1a1c5d50b4a1c344a58a80865320a4050413da92616c41ea816b03ca04f4251859508f50a8e1a1808501420a8c13a823924fe522c00d81f706522b22151c343010a0a8c0504329950653a47ff8a9e854713bc2ad85d10b4a1bd42fa88b9111a0a8c386891906510d0e04280a10b920d0c93b823909eb519c1c3834783be12241b894a0868709d4277855b0ba620a419482a30e1a002426984cf0256253c555432983ee2b22151c0dd03ee2a42145cfed02ee0a8a042c0a101de23b4042828b17ce2edc2f78bda85170a2c077801b11da0a541948c77184a32941aa8347113a32da194c28b01de006c47684f50652141c63e8c6d068631ea283c2c7073e0d540c98cbf113a32aa194c265058e03bc145801b073e490c80f812b015a0ac41948c7c89eb30446158c091f121ca41698355121220ec15dc4b90659021605080ef00360a5406e808505762fb45dc9185120e23dc8f685eb17d50aee14580ef0036174c476855b057613d42d28507230a252c48384cb11ee47b45ef450797e60bd45f044f581ba17aa15dcbbd176a257c5d8408581420a2c077801b052a021415d834709ea320c19e8c8089eb0b1c1aa8fff06a20bc4662434784ca0b1c077828b00360e7c14a9243203e04ac05682b119060ca68c28907101e4e7493042bb8b4a03bc1458c1100360e7c476829501ba3074605847309960b4c1aa85eb185e1c14363869d1c520a0c48e4085851603bc00d85d311da156c277808505760ca4179c5a5068e132c31f82f2868f31d419e8c7286530b1c2ad85a5073e0d540c98fff06a232cc8f8885885e7252c64442bb8b4a490c80f812b015a499493086fb0d221454179925685630994163839f06aa13d41a8820b10ae1bec407939d0d01021614580ef0036174c47680850ab60ac4603863f181d0ac62ad85a506aa0ac4216870d05ea04ac267894f18250ac661b895f18410216277855b0b4a0a2c077801b11da490c80f927d24ca04ac31986fb010a14540f08895111a1f4445c820b0bea133c602428b86d21802096c819068d0466096894316c5033e1e283c716d103160458824814307bc0628119019e006c05080c5227605943c2935d04ea) (q (ReplayFast.packedGroup 6 0x238215bc5830979033e0fa80ce8563491c099426784a20b120ffc6af0f6a1c6a067c71305ca04cc067803b0f5e07fc2b482ce819f03bc06781330f0604ac7e985d1019a099c00e819f15d22bec48d8b3684cf491c7e98b4315de095e48d8b00819f03bc06685d105e6033c21480cd03de246c56f40cf819a04cc27180d50d661434403895d0802418483986bd08e207bc56f8ad3019e133c8bc41ff89c61acc37341af8f5e261c0ac413381de07fc00d81af0266239c06682a3007207d4085825715d62bf459d8b31058e3ffc9ac8b1484af033401c82a30216239c0fa935925d21af415b8257164e2cb4588847715cd095e89d8165019a07d42e982dd04ae132c216855b15d20d0c589425784ce2cd2085c0ed227621bc06883b9061a042c86f4133819a07d400d8257007204cc57e8b3b16620cf459e41338036095c20680cd03ea174c0998af9165e246c5734133819a07d42e982b10266132c2164133819a00e40fa855b081604ca216c70d10f22ba2206c0cd03ea21bc095840d164e0074596440d8562007459b840b8bde2bea158cb010bde2d0a12bd01f248646cc056812b019a00e40fa810924c21a44158840b04ae10b457e425783ea174c16e82570e4d102e0fa84cb05632be458882b115cd095e01c81f50ab604cc1cf8afb15d2095c58941af835e03340fa840d0072105c2e882dd08f2102c4b94479882e156c0f78ad6885b2bac1588b14885307bc565441783de2b62206c1ef15a907fe07781fe856f07d457c8b0115c2217c826921283ff0adc00d81ff019a00e41bbc5c50ed644ec02b85e707b24cb4076837704a6438c97441ff819a07d489d816505e607bc0fa8ad503ea179c1e292e907a61ebc35e8ad125c6217c1aa82d30e3e07fa179c1ef15990ade15b81af003603340fa82a300ae18641798b2f15e22c0c5a1882711390bce06682f3054607d42068af915ce135c12b8b10881b03342f7803903ea2c04570898d0df2484a179c03903ea2bf45758b3b05e619e458a82650d3a0b1c243440b83de0f062658ad4856f53040d7c1ef019a07d456a8adf0bde2b32062c4cb099e323a042c6a50061014e439805309fa0312029c87324ee17940a381af0b1e166c27e8387072203b40428053292903360f780cc84531ed432e8804827f007c09f41af82f206f2066c0310812033209fc36b027e2542066c031019a05060ac913b01da03ac356816f035e014c11440cd806203bc15b809903c2139c281811700de0354066805302de06f40a08417094e184a15bc031012e24c43be83710ede0adc891841307ee00c415b80ef171e2d742f78b8485571dcc1f082aa874f46ec483421391da084a1c2c7290915031e97780c6845b1704116437b8bb2259a198c5af08590c3620483308127169c049417b873e05ea107d319041d0bce01c86928333138c0cc424f8bc2093a174c5af12dd0b9e35d800685bb125400342c38e6213ea15dc01b17fd0a8e172801a812b195404a428d9282098213dc2c324c507560ea8f0d050e146a0eacf2d0c123d820e5c91f022d06360c6817b878654ca0b0c09922ea140a050cf890df642aa049c5d323dd021628f81608063024c1ec85e70062021405085210062024c0bd80dd077e0284042946703aa072a109d259027a4d820f6c8c925c507561ec876b070a435c974419382b21ebca1740a1a5d6024e0fb80a1010a024c0188275096e064c26581ef14a5064e0508085012600c413a85e502f2448438f84f70aa210640c985d524ee08e41e0878f12161f3426186c506f629e20c9c0310142024c13a8085096e064c0ea81ed04250756018809304ea075404240a1810a024c01880a104e9064e0498031010a008c25b8740814305e42e084f70bca102c23c88a4812702840c9809284d70b4c1aa813683270214018819284130b4c1aa851883274964a0f80a3221a0dc410440a1810a1e34049c1ef012600c40fb8a48812707bc0fb8031012602145298a5d02f6296c53288f512063e24050865d149d05ee0bd8084812707dc018809303de2922049c19300621d0404980850062133c102d4df013a023a0b1c42911c902867c48a4f02ee3fb41b4859502c623ba049c0312a0a174404281ef095a024ca46951f0d221bec10280a129be15842e6817705ba05ac4a58a4a812700c40f795050ba2021447a88ff120621947c485f5149e15847f6836929be165c04984db21d64222109cb5717324da45d64163838614940a7407f81e603c403f8371037d053e0b58141037d02860a7840d0a5100c601880851272037414485108063084c0b180a1006202140a38939092631bc5e6893f16f9084e0f780a101de058c01880850ee224e42498b830d7e23d4481894282c702140a380310142058c077893903de2d4434b8b6282c702840188085127203bc00d82d306aa058c3948f89121220ec25c8cdc82c70d540f78b57173222745b4414781da03ac03f81790fae051a050c0a1042607bc042849312722d240428939074203bc2498b5b17020b1c38885e30f6a1c7c306890f10b642741a9875c814300c4050826b04f607bc042893901de15e40b1427b83de02841358713010a0d54077865b02c724e45b1816316cd09ae04280a103de24e45d38bad02c7179493b817909ee1544881814710861da42e1838702c61682050c0851272) (ReplayFast.packedGroup 6 0x8c43108a3e8127006c01891b7001a192c06e4085803646dc0fa81f705620b9400d91b7077a172c921876900620f5428094750242200427f882904e500c60fb801b03ea00ac52385d5001a28d4018801b03ea07dc51a802b148e46dc00687c88063246c424401b83ee07bc015800d0062033401080230036058ca828a5d010a296c09b8a4d066e293c08a890711ee4ec437d836f26d6024c2ad870114a9024e0b181f7001a03340f7808514b600ac52e80310042008c00d8137149a0cdc5278115121a219404980db14a504de0b181f7001a03340f7808514b600ac52e9505003600c40108023038229540a78a4f022a0b4c1aa8907026e23dc0b293b10df60ae20e0c163001a03340fb81ef010a296c0158a5d078e00c401080230ab60bd48f6823114a623d42638903275218d2042c00d010a006a0b1c225003707dc00680cd0062008401185d103de006c1cf82f30b520c041618a4b230a241c48688f710ca47b452a81c114a6058c2fa85610409058e2d481f703de0034263816283830b0c00680cd03ee07bc0e0830085870bcc00d81f7001a033401880210046410c7e982c314f629e42ad82f4858700340188fd3208607dc06682c3001a0c04179833d00350c06179801b03ee003406680310042008c0f7802b14ba410c7e98abd0dea08c2179c1f7001a03340188021004617440f782f30602541452d8a4b07764eac6348a530cc62952180c2f303ee003406680310042008c2e890431fa620d4a778a811576198c55942f383ee0034066803103de00ac564883514b90b7606a86b325ba5124075874a858700ac0068abd14f617bc55642b987aa079407880f30b2a163429340a78b96029c391830309fd0896006864d006105a613683b312d6089414d414f86d205dc0b4814e85670d6c4be41238f6a048a158c619147d0a8e0bb867e80574bac015801a852b0e24151402b83ea00ac0068295236e033c0138416852b0034018935d25d2056482d8916846317440068230805700340158569026500ae46683d90bce0b943b5800d006219340154281801a0ac201cc00d0072008401841ed83da0a820b0c00d019e04cc1798afd0f0649fc095820b15e900360fb8161052a00349d781ef0501058614a82b2801b058400687a51521016602c84db095d0a560b0879f2706006a0b0c29502c220d4006879f0e4a522a0b0c161056700340fb86f0855f0dc40a5878d04ee4962151c48903bd048e09187fa852b058400687a50e81023e26d808f080a0abc233806909124224454943085131b141444123803e048a146c36901061d6a140c00d0f4a29720c9c3b927ae1e84251830082c31e7c0b094b3270607dc006819303de292a0c9c16102b21aa43cf803b03ea00349c181f705be2404453828104ea15b4a5985e9032617c42f981ef05b9064e32182c50dce064c275416182c20034466428984ca0b24100c78b28c505862f4879f001a0b9411f8371040204bc0ac935925c603a416288a722761c7c35e89170326059421183bf01fa17cc2f885d102c10976215919b0c3a1c720e5c371013a253c3ad81c30296394c83c84a10396097211fc371040206a496c86d1072e1b7c11f872f00b240ec2c284eb013a0a320c9c15906e202740e5819304b9080639b875a8397184426d8406818b1a2c2d04053864e0fda006c0ef00a61e7c062800d0072138c14481cb0d5e1b9a0e5c52d03ce17da029c0c5001a00e406984e3033e357487c94cb070e0acc3a5400d818a0a8c3cf800d0402014a006c79f018a1894151893106e248143ad875d21aa003492f4053a4ee051c1c981cb00a5080614a80c5818a0a243d281f50aea0ae42bb820085731e9c3d28cc485134bac062879f0a120a2414081f511ce105a144c79f0fea142406281f50c910a06218925b071e0e1c161860b295a14d20ebc3892a3903163d281d7018a14bc3cf85f303ea0f9c0f783e515be0a042738b8f08360dc41568f3e85030dc44ac41d7850203143cf82b9284a15b401d828905be07bc0fa801b0ba22b3456b83c115960f142ad82c703ad0ae606282810f4e0ae2140c2810076031416f856d284a1e7c2f885f307ce07bc1ee82dd8ba2006c0ebd13b02ca03a435e92e30e3e0b744368b4916f22d6c132847303ad0b7641e883f0f9a227c29f42c587e24b8a04cc4e70132140c5fb846f130e515c78f42818f3e4e0c062879f0501072e273809903960be2140c01b028208d617282ce82130d5411a40c5818a1e7c392828103ea172c40292170d2222fc37d80ef05ba006c3d28b2f02120b1458d42dd8aee0312162d2430256407c056893a850303143cf94b2846b0e7c80f9243015a04ac33041d781d21af478241618f4e0b12062c0c503ea14b447681d709ce0264237893902c1075e2048939018a1e943d38cb30dfa127c1fe84ef09aa15843f980ef046a1744297854f058e11cc20d81d7015a45546c58d8d0fb1075e0eb82811222056a140c7e71f1d075e193920482c344dc90240c58ad20312085c73527d103160778161054614bc3cf837725d2179c1ec913b25c6042c35e93d702ca396438f868b08460a040eb895d0a5e1e9ca7585d1018905863d380ef0ba214bc3cf92e922764b8c49c84090d7a1b340b2871f02c22834062c0c5058b0f741f382c50836150c93c84c2858b323c60c8bd708e6))))) (q (q (q (ReplayFast.packedGroup 6 0x16342d19365006200d401786fb274a1d9a017c3a5059600bc3d180cd00ab4f4c3bc4035801a2b1c5588a6d0f46088a018c00d211649245628caf17de51fc663402b801a00740048a8d0056317c0188c5d0f4600d48dc8bc6806b00347e98627189d00c60068009003a00ac62f85d9151a0b2c908883510520224627402b801a2a3447380fd006231746278747178d00760048fed26ba024c2c6871f1ffa0f140068a8d18be176436287931216207c3e6869b28f652745e340098a0a003400e800914fe00ac6068035186a1e8c0458f89059a241c5dd88f7208647b46134035801a002401582e514fe00742f383d900622eec01a8c2724b2084c06b4035801a0b343b087050b5e03f460f93eb24320e0c02a4031a27605bc0ba83d90bce1dac1dc87a103261f541eb81ec805700340048a7f003a4d747f68c350b9e1e8c0478bbb26d2307c3c68093184e1c7caa191ec8013003400e80350596033c004802b00c600c43c68cbd18f21e8c045403185960f1402c800d0756321c6588cbd17e20b4c0a5803080c700340158009006a0b2c00e80630bb21e8c0459275179d018e006801d006a033c004802b0e0a0214a4985af0a020b2c1e283ab0ee21d84172852f023a321c5f886c705a609943cf837103960974650855d0836161c7bc812b28ce3fac6ae877300c61222042c2cb005e01663d1808b019900be0068cb127e62fc2015c00d0012033c01a82cb003a0b940c583b91fa6410c3d0802b0f3e1e8c6438cb1197a16cc23984cd0e0a00bc2c6859300b205d40b7803d07ae078c0ec839b036a1bcc0c98756805f13bc2eb83b903ba00bc095820b105620cc43e883710c212fc042886c80b3003400e80cf208600d40048fd300561e8c65e87051962133423985b3190e0b9408e87610b1e16342c8859328ce0dc427785d705ca01640ad812b041620ac419887d0fa6218425f8d39010b14cc28a4059a0860f5c14b8063037500be00683b91fa20774056812b041620ac418883310fa1f8443084bf021a00bc28a402b801a0b2c015808b1ffe32f2015c00d010a321a004c00d019e00d4165801d07a205dc7f683690d2a16342cb85cf011e03643c680930e3e1cf408280090f4632f427787050b5e008486e815b0962016409583fb1942145c2ae841b0ff100260068009197a246c5f14009801a0f1436391ed11ea23f4481881323ea2fc4015800881273fb42c6836902ee0f4404940d9801a0074067808f1fda173c2c6836902ee0f4401a82cb267a035c1c4925902b64b841a5812b045e1c7c06c80090f4632c43a38bf081b300349dc8cbc8013003427791ed001223d42ae8903038647d404e8ca0811f3fb42c6946706d205dc04740cf801a00d400e82e50a5e1dac07e935d2276179c1ec92e902b21ebc0b2816f26c21af4345861525c64964217871f032616842d180cf194e1d1c5f140cf801a0b2c1e2876109de1c14067826527d61a6c1a68c70819f003416583c5179e2f7443685d7130211cc41f83830f8d03360068c7111562f3a01ac00d078a007401a8ac70bb200343d191851236241c53688f7208600e201ac00d05ca1dac07e935d2276179c1ec87af15622a6c0b2936125c60b4c1aa92590e3e064c55c832f14da1c1401a883881270a8c1a5806d071243740ef408f9fa2527c1eb4039a3da2ae200ec505001a007446d8c32803b1414006801d059600e446d8cc7011e2fbc13280930b9218ec38f8729190a0f440bb836905460d2c0b8806d0529024e006801d0072236c1658cc7011e2fbca3f8cae811f00342ec87631fa6410c6578cbb09de16b4a3d93fb08e621fc1c187c481130034362947f27f611cc5f18bcf070616b41ed40858c4e31c201cc00d003a0b2c1e282e50ed603f49ae88e70bce0f6465792e90f5e1af42a58981032609945f7401d801a0074540847514fd0076282800d158a003493292610f6a20d437d870f0d4629b4146801c806309943b085b30d3a02dc9f580e123061bec40a858905d614a2015c12b05de199c0ed40218112090c1be401d82122a6a00dc2650c75003600681ef03ea006c00e802b006203bc56682f103de00c40fa801b003a008456c80ef159a1d64567927f05660034099835105ba10a2018c01d0e2600740778031001a00740998039033e003400e81331fa600ac2ea801b03ea2bec48d8ae8807300ac00e801b03ea00348f6870511ea23ec481882f230a0582018c00d003a04cc7e982810056175400d81f515de03bc12b402b8042003400e8133003607d40f7802b15be2cf4140872d0f06067c93f8b43161a04ac59b8b1b104e0cc2010c00d019e007600d81f503ee00348db801d04ea00e493f816d147228dc1aa8021146a1e5c07880f301b24a346ae8253148a04ac1988a3e804307d40fb801b001a007413a803902da28dc93f8a3906aa0084424802b0cb6291a00ec1f7003607d40158a470baa46dc006852f0062024c51b8085148a16a400e8a3f019a28f40478a3b1cc2133c2fa88b712061db408a8a38819b006c8db81f703ea007451f85c5019a21240498a37010a2914018802b148e123405681db02aa05140b5401d83ea006c0fb8093146e021452280310056291c8db800d23da007411888f502560b9c4818d5d01b204540098a38819b006c0fa81f7012628dc0428a45006246dc1dc8fd305ce) (ReplayFast.packedGroup 6 0x34a1f4397801a31fa1c5c00d15d90dde0068a9a869b003453f4347801a2eea1a1c00d15fd0cde0068c3286630034657432b801a2ea2181c00d15610c060068cb485eb003460642f3801a2dfa178c00d18750bbe0068c7085d7003463342e7801a3212170c00d190d0b3e0068c928587003455c42b7801a329a15ac00d16650ace0068c788563003461342af801a32ea151c00d19790a760068be88537003464c4297801a2e8a14ac00d19590a2e0068cc085030034661427d801a2f1a13dc00d189d09de0068a8c84e700345854267801a317212ec00d18bd095e0068b3884a3003458b4247801a2d02121c00d15b508fe0068b3e846300345904225801a29b210ec00d179d085e0068bee842700345ee4205801a2f8a0fbc00d16a507d60068baa83df00345c541ed801a2e520f1c00d16e507860068b9c83bb003452c41cb801a290a0e0c00d158906fe0068c1e837700345b241b7801a30b20dac00d193d069e0068cb0834b00346634193801a2b1a0c6c00d186905f60068bf082eb00346504173801a32320b8c00d154d05b60068c4482c7003460b4161801a2f520adc15b14a21324529415b899a13445c2414f8d5a51aa0a5c5bf1ffa036205cc5d70f26242448587cb0f9a0adc29d40158bc24a3c00a40a3801a2a6c1aa8a8c8063020c1514013813200c4356801302b20412018c37112521df404c8031005202e40518677020900c607b94670efa02643528217021a00c408240b9813203dc3be83711252004c05c80310219030e1b8817725c209440e140b987761a9405c403180260dc4494877d01ee00c41c383d50173519c12340318132004c444837112521df405c812101ee49dc13a803107120e54123829d10020b840b79467043a06ec0618266806300343d181eb06e200c409e82cb056a022c11792e116fd00c600687a3073e07ac0b5876d26ea04dc0188b9c82930e1c8604013801a1df404c80b902421ac4359810d073e004c0a4813d03d60f943138b948293026405c81210eda0d5409b4013801a4d2c34881eb02960f1c0a48b7f00262d920a5c00d0f461dec47a890301ee0f2c0a48b6504720e2a0a4c2cb247504f600681eb16c904de00681eb16fd048600694aa821b0034a5340b9813208641b580f70efa46a409f803d0171041600681eb175502e61f99381201d026607b80ce80a70b1c9134047801a011c8e9800b0f5e05041674047808e474c498916f00a5011e00680c923a6002c0238c5d1752331c006800b198232ec27787630b6a071c2ec847f08e60d143ee87c517de1f3448380ef18661b148c280b90f3e026464f4047a3a6032400685b30ec211fc04b8371240a24c489b916f03c20aac64c8c4519422e2c64987a3038e11cc02391ec80a7003404b806f0a06138c0298c8c819314741764053812e01ec90287e700a501be176827b00f501a60378f1e8073003406c811d158a00bc13a8105156201a40868ac70f46032401c410d805e1e1413a4105801a03640178275020a1e145634105801a03640178275019e29b408e8ac50f46484c064c8f51206461411c8a7e80d3052c88084f71f9e4964a0c810d0712032408281b7246613cc3a680690aa90366017827500ba00bc13a8785005e09d493b823928ce0e1c06c85c9068d0366067802f04ea08e40709277070e12dc0bc927f023a4cf42c788c110e61c7c09080d9022a003409987a319621d1c61a4133801a32bc663947f18650366006933901b104861a9809d040d04760678622822b0034212410da92606f46ae80c902e504260068a8d158a2ae41988a9a820b17140a584f724b2149445e869f037e05f424440fd8656108407e8875089e3e7207ec45b2a050386070800d268103860068a6d058e29fa06ec3b9007a0f5c14d40cf8c9a033a066c00d151a2a6c1aa80cc819f0dc40178275019e069c93b839128ce0ee4a5088c681b303641d283e910aa240c9d3800d186a317c65e8fff190d03660068c33198e4f8c65740cf805e1efc13a40cd801a2a345628ac715362ae43d183308073003454680391589031e1cf818c80c700345628a6d15362ac41348ac6805f018c0a4836f005e48ac845827681271e8c1d4408f8f463e22044c41b0aba3eca042c3712a520de4377866e80c7141400440598bc21812015c2cd00b100761e1805880130034004802b00c64bac62f87a3003a3172031c02b00120034546864d027a06945e38c4f26d23172018c7050b5e0152015c00d001200ac3b083ab0062018c3d18085005e4baca1f8c8717e204f416982cd196216cc34e80b7264a11cc26693f110e20e0c05882af19790216006802b00c61e8c00492eb158d018e018802b0012018c09e800d0c9a4bac0428c7119622f74166808a810b00341d585b326d22f3c5f880550e0a0abc5f14063801a00c40158009153600bc5368063027a2ac2031c00d04d22b1c3d7823e80b30eac1f486ed0afa09f2018c28b001100be326800880570034004802f0f120e7c0158ac5051632141aa87290c9a2fbc16683a90f3e0024326852f06e20abc7a186b9094100be006800900564bac663402b8012007632681a4801314140068009003a0aec1b7924921163ff46198c1f0b1a168c7f680c726ca30345dd8c350e524ce41d2869d0bb21e8ca5e878e803b0074015836f211648ac0638ffd015a)) (q (ReplayFast.packedGroup 6 0x4f5413693628273083c07c412181f204840f88007041e49bc00c816a8243048409bc1f1000d01ae035913a824303e422c83f121f20e640f88247020f1e8c20240d381a602fc083803b018f001c9d6800701ee031c16683f10715031e003827304a21abc0f582430e4a1a043cf86fb27ee031a059c1eb03c100ee08380bf007602ca032c1eb00c100ee3da8829031e0dc4a9793ab007604e41ce846700ca131c09b8121020a04f4169876303d60a2403040658f6a019438393ab070e00ec35786e324ee4e843ad41398d5e1ed435a857300c9047607b824c8167041c05980be823307ac0f640b38f6a03dc059811d02760482059c01306e203dc17280d9026e03dc072835503d6018416680b31d45041e05f80d3047e041c07b80d90219041e07b8487021902fe05b81c101a608fc05f920507de0dc404b81c9020e0bb40e190790a99041e28181b508020aaa05fc0b70382034c05f823f051601ee0bc807a817f02dc0e080d3047e14bc02382670812085c05f80ef05ce0694394852f066e0b1c08386c51b5244bc6d040bf81de125a05bc00b01a6072c005837700161ed408e81dd0746071c1e181f904ee0b4c05b83bb0d6220242b684610df6064c161876302720a3c10540b780161ed405b8119058502de00582250f6a04740fc827705a607741d181c7078604e413186fb0e1e1c1c1058159105620cc0c987cf0ec63cbc42380b704ca1abc05f834c84c71ed4a9440d38316034c005826301f10b16005812284c7002c0c58122849b02d405b821281a7034c0f881c081a7062c24480d3049a08da0abc15720564ed2126c2e70516059c126826704c6085c1888331036a15942eb841b058a0694394919909390b161628f508663139c04d895d0dca1b9c07780ed24d224ca188c2c701de0cda131c28b05ce0c34a6081a50ce60aba126c28b26321cb43a182af0662157c13181b50c5209341fe82ff87ce3e92131c4e701361b9437386eb0cf603bc82d848507b20bfa126c33126320abc0da86292809034e244839501de009c12680d101a60444489424d81de0cdc0d286c50bb61b2c07582e704ce0b4c1cf80ed0786094c4ae82af036a098c01480810e9613f4126838729960cc4208847309920ff48bc84c107ce1f3477e8f3112160c42131c1a50d8a116c0468117098e138c198847322f20f9c100826304ca1ff410b424d8bca09341ae8558891312243cf82e703161234145816709361ca40448267055e4c6411b448d8f3e0b9c1ac83c3072a03bc19b86c5230a243c42d8351042e0b74068833112ba06d42649196872b079c19542bd872a0af2221c25302aa4e2a218c48701b110be7f6908287db0fb4218842f088639ca245cf1502b912263d781a4890f00bc45d8274816f02cc18180bd03b902ce05b80b303d911e613c84790fbe02cc5c244858d0a4a7c36a447b83ce295223bc4771dda3bd42288ef288f302d43ef447788ee3bdc21c8ef088ef111423b433b84b6098419d92da88ef10ec77742f186b20d6c1784467878e0f140c6446384620d6c0b6442d80021da43b5842c880f0d0c20382b0816b02d405b806086f703dc0f880f906f6001a22dc7630ec2069222cd31901f1115e13d835505dd0f2e1e5832a889f2a1455191ed155110b60da87a302e910a62168242876710a443742db87660b6c3858312888710c42208e7c88630fb42178457087e39d2217c45b08b2110a1f6c3ed29b211742238faa885b1cb4003409180b2024432f4429809a0ce205cc7290171109613e817d07160a7424d821c8847079c1c542378656079c11f403386be0b5c1e883b30d6e09c49bf870b010600cc11b442186da1d6a20bc33510491036a42840d1ea211747a9440d888e11247af440ba9ae23721bdd3d7041d0c1610b800b044907de19c8528830f079c030c061159607dc8e9840c80c307dc03090fb10d2163c439406180c22d5c0fb85e1030e1e7c2ff85bd0f462d520c3cb5103ee46840c380610c2e241c47b847516aa47b44688b4e830f07dc3dd806116ae07dc5a391ff16aa1e8c18285e11e2a2d3c0c3837b16a2180c20581f70c0601845ab84e9149246145a2823903e22b2a205c5af00c22d5c3d181f7120e23dc9d8840b09d22b2c206c1f114910dee5a485af00c22d5c3d1861700aa24243e5815708162b2a0c3c1f70bc23c545a391ff2342061c1bd40898bb21a1c8fa406180c207dc3d981f70952178478a840c80c302243cf92e30e3e03a435e81f72a4e2d3c1ec85e103ca059493b8b51242a180c2dd84c7169a11cc2eb84c100c222045a587cb26ed02260fb85e107b24f5c93b8b510f62549c0748603169e3c7c04484e51695102e0fb86fb0e0a2d1c1b7893486f72d540fb85e116a22d3c565855f0f7613bc87d868916962d341fe840b081a2d5c3d1837b16920d8c1e882d7062e07949178462881b2d3c0fb8689169a43ec5a583fd0f762d449ab82c5119a44ec33e84e90822263a205cb55168e0efc33884230f462d5a1abc35705a61c148c04407866e0bd407182ba880b0d0c12391b907150fe60e5837704ee126c0c943f19fa603e21eec6470dcd0bfe99d82ff04b50f6e1d291da87af0a6c1fe830087971e8c0fa43bd8c6e0b1c99583f8814b1a041de80a5203d0036006861a8177003405d43c1801a17ea005c00d0015001e00680068773) (q (ReplayFast.packedGroup 6 0x65c00340098ee2002423a80d280631dc400491bf01a5002623a800b0f6a0024162802f0c4a09d2004c009001603e41b486a30d520f440bb80310d2a091403a40098f6a1b7c3da8009007a1b9a004c0a30ee2016c06986a90d46020c35886af0c82002c01e87b50c4a0da413a875500121c1c050802101ca0474152810301c23a9c7588ead1d3e3aa4751805f08824422051c05b0016048c07c405ba48a00f636c92610ee2016c06984df09d21ee4272819b015e1ed42de903501461c3c20780a1259a00f47b38794807b0fdc01e904b06f20dc4003815d08ee235405a813129e9016e23a805a815f11e494e403d807a107431c405b85be028c05086d924c21ed481a86bd0016016ca9781ff015e03843ad871f0e7e466c05f840d004209d4070841b07be364c6c88f5110fe221405d855d04b2208c33482b0817f058c0b0801b02e902be1b480f880b7002c36c926101f2002c051870f09d610d436c926101421ed41b48625051a1d6c34680af02ee016a057c7690776027419f837c80b709d401080e1023a03947568eaf1d463a34755863100b614cc74f916f1d4d028e36c92610f6a1dc4369843300160084069858d085d0286387889280ab07bc02a8475171901563b89003015e29440508ff924fe1e1411c927700c601545c7887316ba0e3c3d191b9230a13dc1658b4b120e243c5c388f710b616bc7ff93b107d22dac37d83530ec902865c480af03de3fe405087a301462e3a050c0af1ff202845c780a303dd02860578ff903de17847f680630ee2400c43487bb0b460284a9440afa3a607ba051c5df0ed61ecc2708b5d23421e1489d80e701d2549c031915d17121a2c0b786bd170e0f245c285d7244a13bc2d684730b4216f45c68761235e028c528815b10fe1f343e2838106ea0e0c165820081471ecc8d7915d14a2512c5c2407fa37a033a031c2eb23a62a4c0f881eb161e2ddc175814b152501561e183c718d5014e00f83b5041e543c0f4403d883218e421c84451e9100ee3b0847323c64862010c1dd0076008407c805303260e8c05f85b70f4601541a980a30efa4dc410c82db235204fc01e83f30d2203ec3bd824100c623d202ac1dd0076008407c8053032602fc3d185b70ec60ddc1e183a3038e01fc13b82d3285a0b0c02a834d230a241c484890f11ee1e6c41d885b276205ec37d82a906e24e5202ac7a30b6e0e8c1ea80af0df6015408d40af8f4608e40d082b880ff077401d802101f2014c0c980bf0f4616dc1d1837706de01fc06d82390046015407980f10df650340b4407f8f4616dc1a69185120e23dc9d882272571018e48191850699014e02981a90699014e15388a7122e0562010c0f9004208a401d40218eda03e40ee803b0382014c0c987a30b6e0d34a339407230a241c47b8021291a437401e8691053e0a841c480c280a74d7407c403b81f200ec3d7815900a60dbc4824053a6b202fc3b88510807700ec3b6803b07aa064c05f87710f46014c031811a80a7064c01d80bf0f4607741bb80af045e063c029827705a650b4161823900fe06861048022823749dc13a4053817e1e8c1bb85db02361bdc1be8023013a1ca47c481711212106c3e580531f4e059416185450b8213b48e7418f815e08bc01d8193017e1e8c1bb83c70bb61d8c0ee8225075a071c051831f064a1e3c08d86f706fa241c011809d11e223dc3cd8171257209fc1f0841b21d63a9a057c193007602fc3d181dd0b6e0ddc11283ad015e028c08d802300aa1bec9c881398b62014e1ea805303c9046e08d8179252e05aa057c193007602fc0ee85b706ee08941d687a3047204e401182770e523e2416980af121104e63d183d50472008c02a83850df605940f2939100a71654a6a816a8077077411283ad038e014c1818193069a0f3411282650bb61d8c070818f06ee00ec3d19185120e243c3cd885b07d20c8418f8138831f064c1e682650ec6063c16883890f364eac48388510381063e1b4817707a209940c985db25c20d2c117871f02731b14096c3cd09061e4a029c22503ba11fc05e813903260d341e68763044a0eb40e380e1006a495c02980d3101a0da41e88177025904e60c985db0ec60894348869d0382034c3da92cd2a56189413b82c3068a008a049c3b502421d0c36580930ed644ec1ec806b25d219f49968214812704843a183a5039a10a498c872d0d96024c177821d05660b841cb83b90b661a742af84ef0f461dec8ed88fb06a6068444785150d821bec1998824812704841d281cd08520d6409086cb0e5a1d0c98c81cd085204e40c78093034d063e09086cb0e5a1d0c98c81cd085204e41da818f039202b40e6842902ce16cc1dc87a30e861dc408a869d26320a8c0ec83b50ec2082c408881510261fa4447885311fa486437d824d04c60b4418a9319054613bc0e684290abe059c0d8851300ee0fec1fe817509ce11a420c88d284c713bc2af87bd27e216242c084c709220d3c29e83fb0a1e05d420c83ff0361093613281f883b3226440781d9015a082e92b81f981de06320ecc3b5039307640a9896c831f16cc1dc91db07521a740be4139852a0a741718281074a0d641dc869d247504860908377027204ee466819282730f0c0e58359074a1dc43d183a907d204bc42a8857120623dc8c2834d0f2e03cc09c83030b66484c8ed82250d22) (ReplayFast.packedGroup 6 0xd0c1238007230a138c1d3822c82371e8c151410d817a1a7424740c5a27603a497180bb0189039e4608f6681b33d9c2c788c11dbe0f8a059c5dd0aa2482c2c785fe812b02540598f9b01b63ee2059c0e701b23e8a04acfb11f2602cc7d6407b812a0754073807a82173d247a980db1ebd04267a380f31e8901262298048820b1154024410388a20122080c565009103f62ae804881f7112402440f5888e0122079c445009103c6220804881cf10fc02440df887a012206ec43b0091036e21c804881b310dc024405388ba012200cc01900a502461b58090802b055400a40a98152533a060c0c1090d035e8aa840a819f0ed40f440cd821e050a061c0f7029502fe07b80d88177152409340b7a3fe022205ac3ab123902ce225804880e30bc403840b187a6034a057c5af0b6e078203cc56b009101963988844807701e4024402181ee00ec010802f025e48ac11c80d68077019407b8021021a0464057813d26d203dc0108239025e04349a581190f3e4e0c1b783eb020a0f2c3ae80b30bb2071c37d84ef007502be07b8021021a046434e934b023a0b2413288ab21e61e7c37d8100815700e48c586e481530b34a7b40a787c20f947b24029811a021c01440a5838a068c003403d837a00f2050c0fd08de0122044c00b0041020e20d804880fb3c7c370407b858201ec74a82851d9d01ee14182871e3501c6128835504e501b623683ed0091019e24d826904f5018e0f3800680b71e8c0f38246807311a41018048806b0fdc02440218ee2034c16b8021076e1da401a895706c6505c03e80f8806b0f4416b802100061da401a908324860c2c0524035804200d494680f8806b1da41db931f07a253440fe4021876e1da4010836107a24c7c0bb80a929a20af407a40218ee2034a007c3fd0091000e01c93590326003c0108039255a0b0c16b83b5001207042d787a300061bec9d888f5120646141a683cf0339000e0c9800903821e8c02d8225001e00e41b182d700420ed49fe8313041a000c1a680e104ca00d41d780ad0f020c0a01ac039001e008401a819107a25342001c00f00720d8c01083b505ae0c4c00189570476060c124405b80720f44007803905ae0d8c9bf802127aa0ed4138808320de4534038805b00060e6c137829103d1016e1da93b301b900e6031805b119a00e2031c027007100fe2a1857f0a8100e601c81c103261e8c031819300ce00840079319058600e40e0837703960484070836d007e1e5c9118022807f054c10f803f04c1018e007802100c6084402d40678042121c007406383260ddc007802103960d6410c845927aa0b0c1b6937125aa08bc033815701ba1f6c13a40398ee202da007c00f004200e400481c10f4604ea007c277004200e40e58063058604d41ad800f0382042433880de801f018c0078021007251d4921901f014e006486e40638042003c031803900da008c1fc85c506ce3f4449487a880db00843e1800e80c70084353800e80bf02ac3db400f8042018c01c805f001e008c3b683f8801f002403180210072072c13b800f058604d493f80cc801f017c03684f7004217143cb8185001e110a036d19500bd018e975805f844a0d3413b80210072072c1ad835110aa240c8c28193004200e4466405b804200bc0114055837607d403083cb039d012602485e100121eec3448f1500be001c8d0886923a6142c031858f0b4601540e381eb15522a8c550876108e621cc13a85d709de02c41fa88f5120e01b42278f8906de016c03ac90502b101b602487bb0bc21a2402f80070a1601540f591d3154221a42c7887304ea175c0048aa90ec23c5455181c709de162c42088232342018c3d183e507ce016c39c855714ed017e02487bb03ce0c1c02a4049809205c40f5805f08620152024c0ef009201d42988063029a0a6c11581750e52058c1f7893100da058482390d5058e19ac3628f68809301d403d816d00ea002c0da829b008e24e44768409059e05cc0b085af09de1c142eb869d007601246d283e106e2370a024c0491b3a0f9c1f08e2b0ea236f203ac07502ea02243cf80a10fea0a6a050c07502ea02243cf80a12706058a050c231001606d41d2807502ea02243cf935700c60d6415383d925c603a40ac88a702161c7c36480a102da0b4c2268839105a223417482cf037202bc490825b02260f740fb40af841a193caa082f68147229ca3b825f02261b9a050c07502ea02243cf815907b2042c153935704410226044807526b205d2044c231014208c4031835900ea05d400581b50ad203bc0b98163113a0584068830d06460ecc14f40758462002c0da87a300ea0224031835903ce015407786cb02c605b48c280e3121e0b3c42d94c106a20582044d27f00eb028c14d85d900ea002c0da87a30462079c02a808900c6015c07782ad059e058c8c286c50abe13bc6da8f851eea241c7c183f50db612d47be40a38536176400581b50f4608c4216835908c6018c019876d02c2246c0b14075846201d4050c1e700a901d603a8063001606d43d1823101120a6c07786cb02c605b407185db059e1f0c48d81608113002c0da87a30e52059c24d808902da4c641674075801606d43d1823106c605b40f3805500ae49fc16786710535017e11881f102e1016e02d8b2502ea079c0f880550f0e2aaa02dcc9d02ea474c017892c807b)))) (q (q (ReplayFast.packedGroup 6 0x24048916f0d82079441285950b1a165c2cc81290066010403680cd0136012425580628083004c2718113062e00d201cc17f00320d7c3608824805b0f4400c80ed01d600b44c2874502fe027a016c367003203ac076802d02fe06cc0148261035a0134052402d803203b41e881e50b2a163401c81db1d2e00b201cc01907a207942cb858d012249fc01c808d021e044c04d82ad009212ac020800701d23dd47c080dd0109012620a91e50efd01061f080208073024400c804124fe03bc1e880b104be00448b7815f067618f4a5c80390cea004c00380e9009102c600c83d103ca163407680ef005a20940ef804d0676075a048c3d102ee49dc05880910186025c1b285fc816314c400c4091808e0062034c0690006013c048927f0a62102402340a383ce0022048c069000600c40278041046d01a607b8018809f000c182803101de0cdc02a81a524fe0a2c16381cf0f3e01a41b382ad0175010607580d11c4e21bc2c6804080370b1c0a1801b0f3e4fe2015c127054500660018019012200ac0f88272805700ac048800300aa07c4003824702120fc43d1876d080900ae048801900aa034c1dc8071000603e40f8804f048e0ad4128838b0f461c140154091803202c400140198032022605180028033000c048808903e2001c7e9823f21f20e2c00c8745059a0482099c42b0f2a1c5a074c07902020c02034c2f90026257404d84a700d102ee0418f3f07ca3d5a02ac095119a02540018055016302fc051c1eb0011025607787af25c644ec72980951262039204ac0eb0f5e4b8c89d80bb01d21b2400585e70ed604cc3d7818b004e15a4971913b20f203a436680ef0016179c0ac80b107a6028c110830d0cfa1d341988411006a008408983e7026202542038705058e0812099c23d08f904c615d82c704f901563d7800307b2179c9c1936106f607ac9158054825b2ad455980af14f104762e290c71305013e0018fd3026d010693f84990082013c08b8013055a00d208cc7a305c1017602e802281bf1e7c2fc886680d31b940348038815f0e943d184d8809301247ce80af1f1d012602480af020a0462024c04901b6037c73e411982ae39ca057c0f301f6037473540499f223ebc0248e74810b3c040ca8f6e807f002c001400980aa002c0048061010a1e7c1e580e925c6009c11e9359035e050435e871f052e0bcc00982430bae059c0418101007e0472042c05501de06ec005832b0012018404281f5230a241c47b8119025a078c35b86fb0e3202ba096c11900aa03bc0dd808503ea461448587cd120e23dc36285db00160cac004806123da0784474829701da04b406a86ab0d66138c839808308e21312096c29700aa002c19583a526961dec348811d0026026c03e846c823b07b42398083078212f208cc08503ea015407781bb0d8a002c19582f3230a047408c890b0f9a241c47b85db0012018409681e323da0b4c0f080c90486126c14b85e505ba13dc0f6846508e61064262412d85ca08641b6937127ea098482586531f0e0ef4789411d80aa0024030835906aa090c1f781e28233015407781bb010a07d48c2890f10b60f14005832b074a0024030817b07d2078c1ac8219240a090a042c05501de00240309359035e05644538113125d015600180f9010a002608c82f326b2002408c82f304f21db402a4119863a034c08c800301de06ec13282c7023a0d641aa824303c608ac498814d03ea08bc0968296823b046400180ef03760b1c1e183a1023a22741f481ed10aa08f4098411d8232000c0778771063a09e43cf83cb01d2056436682350442078a08cc0f701f20b343b8811904720a5c08e81e325d60f2c04581f4823b03dc07c836b0e5604e208cc1bb0ee209e408e83bf084e046208ec0f701f20dc43b8856302330f2c09e40af815e4ec2085c151008d00fe93c803e8213002411f40e5800e08f4466409d848e0b64003405981063dea010c10b021203740818f508027139c27280030026136c04e8021023a039402c813302ba1b74757811903d61a74030415d89ca136c27380030026008408e80e500b23aca04ec4e709ca136c010879f01f20274a9483710eb6070c83c892a8043136c27284e70006004c01081368267002406982170eda4d640994021804202fa04cd2e30db61e72009c4e709ca004c26d8003013204da009c4e509ce000c84184e509ce004c001405989ca139c00184db00b2001c0adc1f10005055e73381031ce9054e73f8e8101e639da070c0e11daa3b3406d8ec481c3038476180dd1d95038607981031d81030e0178274815712940554091813202fc845802080b303fc04885e10186016407b80e10f660f642a3860326c2066c0a7815881c3038404885e103f60d248d0805906e21eec37795270eb615c49d086b927821b7c250929f05260a6480740e1812203840bc809d0f760362070c371012201643dd87910385017e2dc84f7236a017c2d0409180b203dc00980e080b3016411c80f704ea00bc16681eb010b004c030405980b21df407b85e104720d24097809109c214bc8d087bb0109052e0418e72818b549c06241438bb6092a05cc0fd010602e209dc69d0b6604ec984810c827f061c1c5413da37207d209dc3ad246104c64818130825b175c3628729025904c68c281f4824f46141584123801608dc0f380ed0b6e) (ReplayFast.packedGroup 6 0x6400180010dc200ac043800b0052004407780eb021e44bc129800911f20064001802b0136002c0168029002201c40f38257001a016200dc019000600b401480ef003500ae00580190006000400880ef022e03b4036835d00fa097c12d836d24d1006e1a1809d00360e2a005c01900060044005808d00561794075882501024f92015c0190006023404d8edf082d002e00080ef00da0d7412f836d0056002a016c0190006000403740298032000c00880ef012a229c1ec80eb005249dc49c83730dee011a014c019000603ac89d83d90002039401681810e9600a408b80cb014500b600c800301d644ec03583d9012a1dac0008011007e062409284f9023e06bc3d7815925d20afc37383dd0c8a4e641cd852b077d002e0008117001602ac373400b8e9e0cd4050800b104900ae000833112ba0c3c3a7841680170234005401d80a63d4a00cc01903e207ac00e80bf0011006600c81eb0182002200cc0f708b2006200ec011018e039412380d304a2001c07b80190f461704015838b059a04841398071003a022c0f586fb025e00247ec814502aa05ac202402b81ee0fc40034027835615ba011d427209d0056001801508ea2aca00ac01504ea008c5438027156a000c2f087a30056001c3388887155900ae0138ab50f46005413a8023150e0f1c3b180030bc246840178a9514a60d541698729011e09ac04581c7120e24240b2841f1076079419683d5055229e200ac023150e000c2f0927f152a0d540168ab3002a001c93b8179047200ac1c383910726501ca33805f00fe2ab48c38a52805b12040014023800611d40018023000e468454a8027156a2acc3d188690f7643ec2c785b910e62ab409780fd0e52020c7e2919b1f6500ae0138239015204b2011c027156a000c0f38a530d9e4c6454a8aad016e2acc3d1922300b900560138ab50006079c3d180e314a6126c55685bf004613dc00a838703a6218a00ac5bf049e0054a4488d6804f000c16a8a530f66018c001802707b249dc0618a5323422a54559913b02ca4634a93871f155a00ac543836f00e900ae1aa82d310da48e432c40278f5a16f43b585e10189002e0258116800313a401680090056000400584e30092131c01381150f460f9c0d380ef08e60634132813a804f138c013800709d200b40514027805a13a4013402d89d200b4018802b00021e8c27481f8806300ac00087a309d2138c00983e700624c643148055006612ec1b78363012500c600083e500561e8c27480310072013c015804909d2002c000811509c6069c34e83a50022251c08c82a305a60132027c02b009213a400580010062045427187a3034e1a7423985b304ca00e41f383c50f3e004c26382810266175c0418d91061221fc25f403189d200b602a806b02220c62015c4e9005500062748001005700440694001805613a4024802d002200c400080c9084a108c4a38008800300b42748049002600ac0778011043a00c413e82d306aa0d1c1e283a50ec20004005913b00d60f6404c811101d605941a0871f04a60cbc00483bf1072071ca19839a806313a400984e300564c64004815100c500b6077802b09d2138c0248013005a00c400481e7000e051c0854031802200c417782c7074a4c6449c8457000e0ca403440318022227411180bd00124c6449c8070805b004426381bf05ea11cc2d9869d242623f4425848f021a02b4004915724b24c644a38155000e06dc19c8067031900ae271802b0062001a015c0ef09d20044274804901ee015402784e30026131c0168069005605f410e8205068e079c1ac80e300c202bc36581308057016c909800f005501a60d381bf04260bbc1638359015d00b607b804909d20154027846709c6004c263802d010a016c0d38295056e488c177403189d20154271804901ee004c263809701de119c0278031005a01a4042805b034e02240df405b8b66016a042c17d043a08141a38085053901a62748010805b03dc02484e900aa013c23384e30026131c019802d002201a4044c295056e0bbc042c6c5017101a61eb800f040a09a4159403189d2012407b800b00aa013c1d284e30026131c03480850b6600c4007877b00574064015404f809e034a034c0850b6601a2042c1a7037e084c16380af06a6081a034c46700d21a740be834708e62812034c3a523b1016e909869d08bd015e1f283e1014e3d5c06e8f4e804f01544918027008d01260898048809b16bc3828715016a23ec106882f240a0bec09a800680930124271801309d2013400380350146035c06892f9029e104a026d205064e00d2024c1130026448c12d821b00260ab418d84168083010408c811b00720e7c1ab4041880e0e94a4688f511f6240c417802b00821c1417e4041a30a097201cc7a304b900ce151800f034d00c600782af0d3a0812016c1bf001e0ac2008d359005a23a4008849301860222008c033001203e401882370022079c00fc7a301390046019800901f200c411b85b7076203bc01681e7024602740038343230a007c00884f902fe138c48384991d2e1fb447b85970256074427892b8806700b402b80030eda00cc003824702123f4c0834033805a015c0ad402d805a0024048806900aa016c016800903ce00640778033012201a402a8247056a0d0c19e8272806749fc1af83d100724f6400c82d7005a)) (q (ReplayFast.packedGroup 5 0x140708021002a03fc23d8079001e0bfa006c00b0012004c00e83e702a5002e004801f005e00cc009800b005600340f986df08061084a51400d801a007c00d80130006000425987c106360964a0380390aa6543401e402b8026462a005c61d00e60192001c02d0006002401583710eb61d748cd804b001500ae1b880090086006c3ae802b008a4712015c00311e2002402b8046804700243ad907900160c9c130400382f20024016800303860024016836f005600d40178041007e06f439d8022803b012402680f50039013672b80f31cb900560f8801480933d7c72d80fb1ea1011e0238048809723cc0e24047808e3e0406d8f70808f106406e804680933ddc7b681031ee9011e7b780f31ed9010e00480188007036400140418166000a01fc0e7000500e602f8002806f122c00140358a16000a019c349000500c61838002805f3c54001402da1f6000a015c5dd000500a62dc8002803f1784001401b89be000a00cc603000500462ff8002801b000c2cc85930bfe167c2ce801301bd002e235803480131eec001c02d005200640018001002203bc005802b0136007c00d8031001200bc35e80330686094404e8257000e0ad400694110bb2066427780fd12120e2c3e582c70a763d7c0788f588067028c018c019000603bc0148031225a002c008912f0056412c04d802d003e006c0468087000200fc075810f019e00cc373879f006e109431790bf00f500de713886f0292163445840338dae528c3a940318032000c015809b005a002c00f801b011a021c01480010022034c077803f0dca1b843cf8691082a0084075810f019e01c420382c7084a3f4c713886f000e16342d1812b00a20dfc020401f8032000c015809b00160ab200dc03300560064001802d00360d4c12a8037001200c4348801f08461434031401f801200e4051802d005200640018011003e034a01cc0190006004406985b7005203bc233802d03ce0d0c16383da80630024015825506da0064001809b005a0004373879f00620a7c03d813e806f00ac019801b04aa0db400c8003011a026c043800b005a00a4000801101de00fc2e2811d033e53041c3838d006e1214373879f084a043c03d40378dca1b843a888e32a7e00dc29140338032000c015808700020044077803f208e412c370802f0012067ca60929e805f006400180010dc21a44372879f001600b4014801101a64ae447a890303ce094404e808f04ad006e00c8003005e00cc01c93710e3200240f3801a8073002401680430d66018a019d3192982010a018c00b0032000c0168029002203bc0f3834304a2027412b8273000e08cc06a8422805f) (q (ReplayFast.packedGroup 2 0xdc46a803d035600340128ef7020a3bba006c0091dee1d4c07d84031de50016002800b801200c2002c01300160ab40098003003600040058275003e001401480090021001600381010296001c0808017000a0384010801501fe11ec00780831f1d002e00f80030036001c0098001001200bc005800d002e) (ReplayFast.packedGroup 1 0x120064009801b000a0004001800700ee0db401180268003007c00580130006006c0038005007601dc0008009005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33861 : (runProg 6 (evenMask 217) (s33861,get4 s33861 0) p33861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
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
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h32 h39 h71 h79 h80 h84 h88 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4603,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5519,Z1735,Z1735⟩,⟨(R Z2485 u80 80),Z6616,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z166 u20 20),Z3683,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1106,Z4824,Z1106,Z1106⟩,⟨Z1936,Z5696,Z1936,Z1936⟩,⟨(R u49 Z2682 49),(R Z6873 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3879,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1341,Z4977,Z1341,Z1341⟩,⟨Z2136,Z6064,Z2136,Z2136⟩,⟨Z2956,(R Z7355 u108 108),Z2956,Z2956⟩⟩,⟨⟨(R u79 Z551 79),Z4118,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1479 29),Z5136,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2305 45),Z6440,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3206,(R (R Z7712 u108 108) u116 116),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3542,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z924 84),Z4692,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u39 Z1783 39),Z5557,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2514 113),Z6676,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z218 u7 7),Z3724,(R Z218 u7 7),(R Z218 u7 7)⟩,⟨(R Z1145 u88 88),Z4859,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1966,Z5782,Z1966,Z1966⟩,⟨(R Z2757 u56 56),Z6970,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3991,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,Z5016,Z1364,Z1364⟩,⟨Z2182,Z6196,Z2182,Z2182⟩,⟨Z3011,Z7541,Z3011,Z3011⟩⟩,⟨⟨(R u16 Z577 16),Z4187,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5177,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6477 u88 88),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3267,(R Z7750 u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z969 84),Z4745,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1824,Z5610,Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z6723,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z275,Z3763,Z275,Z275⟩,⟨(R u71 Z1193 71),Z4892,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u39 (R Z2001 u7 7) 39),Z5855,(R u39 (R Z2001 u7 7) 39),(R u39 (R Z2001 u7 7) 39)⟩,⟨(R u39 Z2804 39),Z6992,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z489,Z4028,Z489,Z489⟩,⟨Z1402,Z5050,Z1402,Z1402⟩,⟨Z2213,(R Z6268 u108 108),Z2213,Z2213⟩,⟨Z3037,(R Z7635 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R Z615 u108 108),Z4400,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u109 Z2360 109),Z6520,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,(R (R Z7822 u108 108) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3633,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),Z4800,(R (R (R u84 Z1041 84) u88 88) u116 116),(R (R (R u84 Z1041 84) u88 88) u116 116)⟩,⟨Z1848,Z5652,Z1848,Z1848⟩,⟨(R u49 Z2589 49),Z6830,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z295,Z3823,Z295,Z295⟩,⟨(R u93 Z1299 93),Z4952,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2071,Z5988,Z2071,Z2071⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z7030,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z510,Z4067,Z510,Z510⟩,⟨Z1442,Z5108,Z1442,Z1442⟩,⟨Z2247,(R Z6380 u116 116),Z2247,Z2247⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7668 u88 88) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z722 u77 77),Z4511,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5480,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6565,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4620,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,Z5525,Z1753,Z1753⟩,⟨(R u49 Z2492 49),(R (R Z6632 u108 108) u116 116),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3706,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1114,Z4831,Z1114,Z1114⟩,⟨Z1945,Z5707,Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6908,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z372,Z3883,Z372,Z372⟩,⟨Z1348,Z4985,Z1348,Z1348⟩,⟨Z2151,(R Z6080 u116 116),Z2151,Z2151⟩,⟨(R u124 Z2975 124),(R Z7503 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z562,Z4142,Z562,Z562⟩,⟨(R u93 Z1485 93),Z5151,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2310 45),(R Z6452 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3211,Z7725,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,Z4707,Z928,Z928⟩,⟨Z1811,Z5570,Z1811,Z1811⟩,⟨(R u113 Z2519 113),Z6684,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3733,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1149,Z4866,Z1149,Z1149⟩,⟨Z1971,Z5800,Z1971,Z1971⟩,⟨(R u120 Z2771 120),(R Z6974 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z455 u77 77),Z4002,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1380,Z5023,Z1380,Z1380⟩,⟨(R Z2186 u108 108),Z6216,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3018,Z7545,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z582 16),Z4330,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1506 29),Z5185,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),(R Z6485 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3291 124),(R Z7769 u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z979,Z4753,Z979,Z979⟩,⟨Z1828,Z5616,Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z6748,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z282,Z3773,Z282,Z282⟩,⟨Z1204,Z4903,Z1204,Z1204⟩,⟨(R u39 Z2031 39),Z5886,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2815 120),Z7000,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z497,Z4042,Z497,Z497⟩,⟨Z1408,Z5090,Z1408,Z1408⟩,⟨Z2231,Z6284,Z2231,Z2231⟩,⟨Z3051,(R (R Z7646 u88 88) u116 116),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4419,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1564 29),Z5442,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z6532,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3328,Z7844,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1056 29),Z4806,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1867 u116 116),Z5670,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2613 113),Z6840,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z299,Z3854,Z299,Z299⟩,⟨Z1310,Z4959,Z1310,Z1310⟩,⟨(R u120 Z2076 120),(R Z6001 u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u49 Z2895 49),(R Z7237 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z533 u15 15),Z4075,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u124 Z1449 124),Z5114,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2255,Z6396,Z2255,Z2255⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7683 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z790 16),Z4563,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u32 Z1628 32),Z5494,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2435,(R Z6575 u108 108),Z2435,Z2435⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,Z4667,Z901,Z901⟩,⟨Z1760,Z5531,Z1760,Z1760⟩,⟨(R u113 Z2506 113),(R Z6645 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3712,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1127,Z4837,Z1127,Z1127⟩,⟨Z1949,Z5768,Z1949,Z1949⟩,⟨Z2734,(R Z6947 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u71 Z383 71),Z3899,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1354,Z4993,Z1354,Z1354⟩,⟨Z2157,Z6096,Z2157,Z2157⟩,⟨(R u124 Z2984 124),Z7514,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z569,Z4155,Z569,Z569⟩,⟨(R u93 Z1490 93),Z5158,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R Z6457 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3235,(R Z7735 u116 116),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z953,Z4733,Z953,Z953⟩,⟨Z1815,Z5576,Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6696,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z257,Z3739,Z257,Z257⟩,⟨(R Z1169 u7 7),Z4871,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1975,Z5810,Z1975,Z1975⟩,⟨(R u120 Z2775 120),(R Z6980 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z471,Z4012,Z471,Z471⟩,⟨Z1384,Z5036,Z1384,Z1384⟩,⟨Z2197,Z6232,Z2197,Z2197⟩,⟨(R u124 Z3028 124),(R Z7568 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z589,Z4347,Z589,Z589⟩,⟨(R u29 Z1510 29),Z5419,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z6500,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3296 124),(R Z7779 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1018 84),Z4758,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1832,Z5624,Z1832,Z1832⟩,⟨(R Z2574 u116 116),(R Z6772 u108 108),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z287,Z3797,Z287,Z287⟩,⟨Z1254,Z4909,Z1254,Z1254⟩,⟨(R u39 Z2037 39),Z5942,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2822 120),Z7008,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z501,Z4047,Z501,Z501⟩,⟨Z1412,Z5096,Z1412,Z1412⟩,⟨(R Z2237 u108 108),Z6352,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3091 124),(R (R Z7653 u88 88) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z696,Z4450,Z696,Z696⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5452,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2383 45),Z6540,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z4812,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z5675,Z1871,Z1871⟩,⟨(R u113 Z2617 113),Z6848,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z3866,(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨Z1322,Z4965,Z1322,Z1322⟩,⟨(R u45 Z2095 45),Z6016,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2927 113),(R Z7251 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,Z4095,Z541,Z541⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5121,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R Z2266 u60 60),Z6408,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3158,(R Z7691 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4572,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5502,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2454 16),Z6588,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z920 84),Z4675,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,Z5549,Z1765,Z1765⟩,⟨(R u113 Z2510 113),(R Z6660 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,Z3718,Z185,Z185⟩,⟨Z1140,Z4843,Z1140,Z1140⟩,⟨Z1957,Z5774,Z1957,Z1957⟩,⟨Z2751,(R Z6952 u108 108),Z2751,Z2751⟩⟩,⟨⟨Z406,Z3976,Z406,Z406⟩,⟨Z1358,Z5000,Z1358,Z1358⟩,⟨Z2170,(R Z6185 u88 88),Z2170,Z2170⟩,⟨(R u124 Z2988 124),Z7531,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z573,Z4170,Z573,Z573⟩,⟨(R u93 Z1497 93),Z5164,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R (R Z6468 u88 88) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3260,(R Z7742 u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z959 u20 20),Z4739,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1820,Z5588,Z1820,Z1820⟩,⟨(R u49 Z2527 49),Z6712,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z265,Z3759,Z265,Z265⟩,⟨(R Z1173 u7 7),Z4884,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u39 Z1989 39),Z5842,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2780,(R Z6986 u116 116),Z2780,Z2780⟩⟩,⟨⟨Z478,Z4024,Z478,Z478⟩,⟨Z1394,Z5042,Z1394,Z1394⟩,⟨Z2209,Z6249,Z2209,Z2209⟩,⟨(R u124 Z3032 124),(R Z7617 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z605,Z4382,Z605,Z605⟩,⟨(R u93 Z1534 93),Z5425,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),(R Z6509 u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3304 120),(R Z7800 u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),Z4763,(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,⟨Z1836,Z5638,Z1836,Z1836⟩,⟨(R u49 Z2578 49),(R Z6821 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z291,Z3810,Z291,Z291⟩,⟨(R u93 Z1286 93),Z4915,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2056 u56 56),Z5980,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2869 120),(R Z7021 u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z506,Z4052,Z506,Z506⟩,⟨(R u32 Z1419 32),Z5102,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2241,Z6364,Z2241,Z2241⟩,⟨(R u124 (R (R Z3102 u108 108) u116 116) 124),(R (R Z7660 u88 88) u108 108),(R u124 (R (R Z3102 u108 108) u116 116) 124),(R u124 (R (R Z3102 u108 108) u116 116) 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4480,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5472,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2394 45),Z6552,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3357⟩⟩,⟨⟨⟨Z159,Z3677,Z159,Z159⟩,⟨Z1095,Z4817,Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5688,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6856 u108 108),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u16 Z364 16),Z3875,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1329,Z4970,Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z6048,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z7285,Z2942,Z2942⟩⟩,⟨⟨(R u79 Z545 79),Z4103,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1474 29),Z5129,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),(R Z6424 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3181,Z7702,Z3181,Z3181⟩⟩,⟨⟨(R u16 (R Z799 u15 15) 16),Z4595,(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5512,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2475,Z6600,Z2475,Z2475⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4615,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,Z5520,Z1736,Z1736⟩,⟨(R (R Z2486 u80 80) u108 108),Z6620,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z167 u20 20),Z3684,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1107,Z4825,Z1107,Z1107⟩,⟨Z1937,Z5697,Z1937,Z1937⟩,⟨Z2705,Z6876,Z2705,Z2705⟩⟩,⟨⟨Z369,Z3880,Z369,Z369⟩,⟨Z1343,Z4978,Z1343,Z1343⟩,⟨Z2145,Z6068,Z2145,Z2145⟩,⟨Z2964,(R Z7382 u108 108),Z2964,Z2964⟩⟩,⟨⟨(R u79 Z555 79),Z4119,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1480 29),Z5137,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2306 45),Z6444,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3207,(R Z7714 u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z925 84),Z4702,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1789,Z5558,Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z6680,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3725,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1146,Z4861,Z1146,Z1146⟩,⟨Z1967,Z5788,Z1967,Z1967⟩,⟨(R u120 Z2762 120),(R Z6971 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3995,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,Z5019,Z1368,Z1368⟩,⟨(R Z2183 u108 108),Z6200,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3012,Z7542,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z578 16),Z4315,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z5178,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨Z2329,(R Z6480 u88 88),Z2329,Z2329⟩,⟨(R u32 Z3268 32),(R Z7751 u108 108),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z970 84),Z4746,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1825,Z5611,Z1825,Z1825⟩,⟨(R u49 Z2532 49),(R Z6724 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,Z3764,Z276,Z276⟩,⟨(R u71 Z1194 71),Z4893,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u39 (R Z2002 u7 7) 39),Z5856,(R u39 (R Z2002 u7 7) 39),(R u39 (R Z2002 u7 7) 39)⟩,⟨Z2805,(R Z6994 u108 108),Z2805,Z2805⟩⟩,⟨⟨Z491,Z4030,Z491,Z491⟩,⟨Z1404,Z5056,Z1404,Z1404⟩,⟨Z2214,(R Z6272 u116 116),Z2214,Z2214⟩,⟨Z3038,(R Z7641 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4402,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5436,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u109 Z2361 109),Z6521,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,(R Z7825 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3637,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1042,Z4801,Z1042,Z1042⟩,⟨Z1851,Z5665,Z1851,Z1851⟩,⟨(R u49 Z2590 49),(R Z6832 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨Z1304,Z4953,Z1304,Z1304⟩,⟨(R u120 Z2072 120),Z5992,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7181 u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z511,Z4070,Z511,Z511⟩,⟨(R u124 Z1443 124),Z5109,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2249,Z6384,Z2249,Z2249⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7672 u88 88) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u79 (R u71 Z767 71) 79),Z4554,(R u79 (R u71 Z767 71) 79),(R u79 (R u71 Z767 71) 79)⟩,⟨(R u32 Z1624 32),Z5489,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u109 Z2420 109),Z6568,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4651,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z5526,Z1755,Z1755⟩,⟨(R u49 Z2493 49),(R Z6636 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z178,Z3707,Z178,Z178⟩,⟨Z1116,Z4832,Z1116,Z1116⟩,⟨Z1946,Z5754,Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6916,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3884,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1349,Z4986,Z1349,Z1349⟩,⟨Z2152,Z6084,Z2152,Z2152⟩,⟨(R u124 Z2976 124),(R Z7504 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z565,Z4143,Z565,Z565⟩,⟨(R u93 Z1486 93),Z5152,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),(R Z6453 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3216,Z7732,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨Z929,Z4730,Z929,Z929⟩,⟨(R Z1812 u103 103),Z5571,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2520 113),Z6685,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3735,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1152,Z4867,Z1152,Z1152⟩,⟨Z1972,Z5801,Z1972,Z1972⟩,⟨(R u120 Z2772 120),(R (R Z6975 u88 88) u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z459,Z4004,Z459,Z459⟩,⟨Z1381,Z5024,Z1381,Z1381⟩,⟨Z2187,Z6220,Z2187,Z2187⟩,⟨(R Z3020 u60 60),(R (R Z7546 u108 108) u116 116),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z583 16),Z4334,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1507 29),Z5186,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),(R Z6488 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u120 Z3292 120),(R Z7770 u116 116),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z4754,Z980,Z980⟩,⟨Z1829,Z5618,Z1829,Z1829⟩,⟨(R u113 Z2556 113),Z6753,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z284,Z3793,Z284,Z284⟩,⟨(R u32 Z1209 32),Z4906,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u39 Z2032 39),Z5902,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2817 120),(R Z7002 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z498,Z4043,Z498,Z498⟩,⟨Z1409,Z5092,Z1409,Z1409⟩,⟨Z2233,Z6288,Z2233,Z2233⟩,⟨(R u124 Z3079 124),(R Z7648 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4429,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1566 29),Z5447,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),Z6533,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3333,Z7846,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3647,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u29 Z1057 29),Z4807,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5671,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2614 113),(R Z6841 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z3856,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨Z1315,Z4960,Z1315,Z1315⟩,⟨(R Z2078 u103 103),(R Z6004 u108 108),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u49 Z2908 49),(R Z7241 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z534 u15 15),Z4084,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u84 Z1453 84),Z5117,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2257,Z6400,Z2257,Z2257⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7687 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4564,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5497,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u16 Z2442 16),(R Z6576 u108 108),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z905 u20 20),Z4668,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1761,Z5542,Z1761,Z1761⟩,⟨(R u113 Z2507 113),(R Z6648 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3713,Z182,Z182⟩,⟨Z1128,Z4839,Z1128,Z1128⟩,⟨Z1950,Z5769,Z1950,Z1950⟩,⟨Z2742,Z6949,Z2742,Z2742⟩⟩,⟨⟨(R u71 Z386 71),Z3955,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1355,Z4995,Z1355,Z1355⟩,⟨Z2158,Z6100,Z2158,Z2158⟩,⟨(R u124 Z2985 124),Z7518,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4163,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1492 93),Z5159,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R Z6459 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,Z7738,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,Z4736,Z954,Z954⟩,⟨(R Z1817 u103 103),Z5579,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2524 49),Z6700,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3741,Z261,Z261⟩,⟨Z1170,Z4874,Z1170,Z1170⟩,⟨Z1976,Z5816,Z1976,Z1976⟩,⟨(R u120 Z2776 120),(R Z6981 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z472,Z4015,Z472,Z472⟩,⟨Z1385,Z5037,Z1385,Z1385⟩,⟨Z2198,Z6240,Z2198,Z2198⟩,⟨(R u124 Z3029 124),(R Z7590 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z593,Z4350,Z593,Z593⟩,⟨(R u93 Z1531 93),Z5421,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z6504,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u120 Z3298 120),(R Z7781 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨(R u84 Z1023 84),Z4759,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1833,Z5633,Z1833,Z1833⟩,⟨Z2575,Z6798,Z2575,Z2575⟩⟩,⟨⟨Z288,Z3799,Z288,Z288⟩,⟨(R u29 Z1255 29),Z4911,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2039 39),Z5956,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2831,Z7011,Z2831,Z2831⟩⟩,⟨⟨Z502,Z4048,Z502,Z502⟩,⟨Z1413,Z5097,Z1413,Z1413⟩,⟨(R Z2238 u108 108),(R Z6353 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R (R Z3099 u108 108) u116 116) 124),(R (R Z7654 u88 88) u116 116),(R u124 (R (R Z3099 u108 108) u116 116) 124),(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩⟩,⟨⟨Z714,Z4451,Z714,Z714⟩,⟨(R u93 Z1592 93),Z5464,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6541 u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3343⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z4813,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5678,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2626 u116 116),(R Z6849 u108 108),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z3868,(R u79 (R u71 Z343 71) 79),(R u79 (R u71 Z343 71) 79)⟩,⟨Z1323,Z4966,Z1323,Z1323⟩,⟨(R u45 Z2096 45),Z6020,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2928 113),(R Z7258 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,Z4099,Z542,Z542⟩,⟨(R u29 Z1471 29),Z5122,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2267 u60 60),Z6412,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3169,Z7696,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z795 16),Z4583,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5508,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2455 16),Z6592,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z921 84),Z4687,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u39 Z1770 39),Z5550,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2511 113),(R Z6664 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3719,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1142 u88 88),Z4844,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1960,Z5777,Z1960,Z1960⟩,⟨Z2753,(R Z6953 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),Z3978,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z5001,Z1359,Z1359⟩,⟨Z2171,(R Z6187 u88 88),Z2171,Z2171⟩,⟨Z2989,Z7534,Z2989,Z2989⟩⟩,⟨⟨Z574,Z4171,Z574,Z574⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5172,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2322 109),(R (R Z6472 u88 88) u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,Z7745,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z960 u20 20),Z4741,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1821,Z5593,Z1821,Z1821⟩,⟨(R u49 Z2528 49),Z6718,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z266,Z3760,Z266,Z266⟩,⟨(R Z1174 u7 7),Z4887,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨(R u39 Z1994 39),Z5845,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2785,Z6987,Z2785,Z2785⟩⟩,⟨⟨Z481,Z4025,Z481,Z481⟩,⟨Z1395,Z5045,Z1395,Z1395⟩,⟨Z2210,Z6252,Z2210,Z2210⟩,⟨(R u124 Z3033 124),Z7625,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4387,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1535 93),Z5426,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),(R Z6512 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7810,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),Z4766,(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨Z1837,Z5642,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R (R Z6822 u88 88) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z3811,Z292,Z292⟩,⟨(R u93 Z1287 93),Z4916,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2068 120),(R Z5981 u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2874 120),(R Z7022 u116 116),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z507,Z4062,Z507,Z507⟩,⟨(R u32 Z1425 32),Z5103,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2243,Z6368,Z2243,Z2243⟩,⟨(R u124 (R (R Z3103 u108 108) u116 116) 124),(R Z7662 u88 88),(R u124 (R (R Z3103 u108 108) u116 116) 124),(R u124 (R (R Z3103 u108 108) u116 116) 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4488,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5474,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6556,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3359⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3679,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1096,Z4819,Z1096,Z1096⟩,⟨(R u109 Z1906 109),Z5691,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6857 u116 116),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z365,Z3876,Z365,Z365⟩,⟨Z1330,Z4972,Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z6052,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z7312,Z2946,Z2946⟩⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,⟨(R u29 Z1475 29),Z5131,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2300 45),(R Z6428 u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3182,Z7703,Z3182,Z3182⟩⟩,⟨⟨Z830,Z4596,Z830,Z830⟩,⟨Z1712,Z5514,Z1712,Z1712⟩,⟨(R Z2482 u108 108),(R Z6604 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4616,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z5522,Z1749,Z1749⟩,⟨(R (R Z2487 u80 80) u108 108),Z6624,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z172,Z3688,Z172,Z172⟩,⟨Z1108,Z4828,Z1108,Z1108⟩,⟨Z1940,Z5700,Z1940,Z1940⟩,⟨(R u113 Z2708 113),Z6903,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3881,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1344,Z4981,Z1344,Z1344⟩,⟨Z2147,Z6072,Z2147,Z2147⟩,⟨Z2965,Z7390,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),Z4130,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1483 29),Z5148,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2307 45),Z6448,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3208,(R Z7717 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4703,Z926,Z926⟩,⟨Z1799,Z5566,Z1799,Z1799⟩,⟨(R u113 Z2517 113),Z6681,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3726,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),Z4862,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,Z5796,Z1968,Z1968⟩,⟨(R u120 Z2763 120),(R Z6972 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3999,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5020,Z1369,Z1369⟩,⟨(R Z2184 u108 108),(R Z6208 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3015,Z7543,Z3015,Z3015⟩⟩,⟨⟨Z579,Z4318,Z579,Z579⟩,⟨(R u32 (R u29 Z1504 29) 32),Z5181,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u45 Z2330 45),(R Z6481 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u32 Z3274 32),(R Z7753 u108 108),(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z971 84),Z4749,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1826,Z5612,Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z6726,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3765,Z277,Z277⟩,⟨(R Z1196 u88 88),Z4896,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 (R Z2003 u7 7) 39),Z5862,(R u39 (R Z2003 u7 7) 39),(R u39 (R Z2003 u7 7) 39)⟩,⟨(R u39 Z2807 39),(R Z6995 u116 116),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z492,Z4031,Z492,Z492⟩,⟨Z1406,Z5088,Z1406,Z1406⟩,⟨Z2215,Z6276,Z2215,Z2215⟩,⟨Z3042,(R Z7643 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4403,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5437,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u109 Z2362 109),Z6524,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,(R Z7832 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z4803,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1857,Z5666,Z1857,Z1857⟩,⟨(R u49 Z2591 49),(R Z6833 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z297,Z3839,Z297,Z297⟩,⟨Z1307,Z4956,Z1307,Z1307⟩,⟨(R u120 Z2073 120),Z5996,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),Z7207,(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,⟨(R u84 Z1447 84),Z5110,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2251,Z6388,Z2251,Z2251⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7677 u88 88) u116 116),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4556,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u32 (R u16 Z1625 16) 32),Z5492,(R u32 (R u16 Z1625 16) 32),(R u32 (R u16 Z1625 16) 32)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6572,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4652,Z883,Z883⟩,⟨Z1756,Z5527,Z1756,Z1756⟩,⟨(R u49 Z2499 49),(R Z6640 u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3708,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1117,Z4833,Z1117,Z1117⟩,⟨Z1947,Z5756,Z1947,Z1947⟩,⟨(R u113 Z2720 113),(R Z6920 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z376 u7 7),Z3885,(R Z376 u7 7),(R Z376 u7 7)⟩,⟨Z1350,Z4990,Z1350,Z1350⟩,⟨Z2154,Z6088,Z2154,Z2154⟩,⟨Z2978,(R (R Z7505 u88 88) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z566 16),Z4151,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1488 93),Z5155,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R Z6455 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3232,Z7733,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z4731,Z934,Z934⟩,⟨(R Z1813 u103 103),Z5572,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),Z6688,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3737,Z247,Z247⟩,⟨Z1153,Z4869,Z1153,Z1153⟩,⟨Z1973,Z5802,Z1973,Z1973⟩,⟨(R u120 Z2773 120),(R (R Z6976 u88 88) u116 116),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z465,Z4010,Z465,Z465⟩,⟨Z1382,Z5027,Z1382,Z1382⟩,⟨(R Z2188 u108 108),Z6224,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3023 u60 60),(R Z7547 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4335,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1508 29),Z5192,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),(R Z6492 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3293,Z7773,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,Z4755,Z988,Z988⟩,⟨Z1830,Z5619,Z1830,Z1830⟩,⟨(R u113 Z2557 113),(R Z6757 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,Z3794,Z285,Z285⟩,⟨(R u32 Z1215 32),Z4907,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u39 Z2034 39),(R Z5930 u116 116),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2818 120),(R Z7003 u116 116),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z499,Z4044,Z499,Z499⟩,⟨Z1410,Z5093,Z1410,Z1410⟩,⟨Z2235,Z6289,Z2235,Z2235⟩,⟨(R u124 Z3082 124),(R Z7649 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z671,Z4435,Z671,Z671⟩,⟨(R u29 Z1568 29),Z5448,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2381,Z6535,Z2381,Z2381⟩,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3649,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1070 93),Z4808,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5673,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u113 Z2615 113),(R Z6842 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),Z3857,(R u79 (R u71 Z331 71) 79),(R u79 (R u71 Z331 71) 79)⟩,⟨Z1316,Z4961,Z1316,Z1316⟩,⟨Z2083,(R Z6008 u116 116),Z2083,Z2083⟩,⟨Z2916,Z7248,Z2916,Z2916⟩⟩,⟨⟨Z536,Z4086,Z536,Z536⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5118,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2260,(R Z6401 u88 88),Z2260,Z2260⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7688,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z792 16),Z4568,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5498,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2450 16),(R Z6580 u116 116),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),Z4671,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1762,Z5545,Z1762,Z1762⟩,⟨(R u113 Z2508 113),(R Z6652 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3715,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1131,Z4840,Z1131,Z1131⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,⟨Z2743,Z6950,Z2743,Z2743⟩⟩,⟨⟨Z392,Z3974,Z392,Z392⟩,⟨Z1356,Z4996,Z1356,Z1356⟩,⟨Z2159,Z6180,Z2159,Z2159⟩,⟨(R u124 Z2986 124),Z7523,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4167,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1493 93),Z5160,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R Z6460 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3258,Z7740,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z957 u20 20),Z4737,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1818,Z5580,Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z6705,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z262,Z3756,Z262,Z262⟩,⟨(R Z1171 u7 7),Z4875,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨(R u39 Z1978 39),Z5838,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2777,Z6982,Z2777,Z2777⟩⟩,⟨⟨Z475,Z4016,Z475,Z475⟩,⟨Z1386,Z5040,Z1386,Z1386⟩,⟨Z2199,Z6244,Z2199,Z2199⟩,⟨(R u124 Z3030 124),(R Z7598 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z594,Z4351,Z594,Z594⟩,⟨(R u93 Z1532 93),Z5422,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),(R Z6505 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z7789,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3614,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1029 84),Z4761,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1834,Z5636,Z1834,Z1834⟩,⟨(R u49 Z2576 49),(R Z6819 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z289,Z3800,Z289,Z289⟩,⟨(R u29 Z1267 29),Z4912,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2041,Z5968,Z2041,Z2041⟩,⟨(R Z2839 u103 103),(R (R Z7016 u108 108) u116 116),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z503,Z4050,Z503,Z503⟩,⟨(R u32 Z1414 32),Z5100,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2239 u108 108),(R Z6356 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7655 u88 88),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z715,Z4467,Z715,Z715⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5468,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2385 45),(R Z6544 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z4814,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5679,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6850 u116 116),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R u71 Z349 71) u103 103),Z3873,(R (R u71 Z349 71) u103 103),(R (R u71 Z349 71) u103 103)⟩,⟨Z1327,Z4967,Z1327,Z1327⟩,⟨Z2107,Z6024,Z2107,Z2107⟩,⟨(R u113 Z2933 113),(R Z7259 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4101,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u29 Z1472 29),Z5126,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2268 u60 60),Z6416,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3179,(R Z7698 u108 108),Z3179,Z3179⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4584,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5509,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2456,Z6596,Z2456,Z2456⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z922 84),Z4688,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u39 Z1772 39),Z5553,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2512 113),(R Z6668 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3721,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1143 u88 88),Z4847,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1962,Z5778,Z1962,Z1962⟩,⟨Z2754,Z6954,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z421 1),Z3979,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1360,Z5012,Z1360,Z1360⟩,⟨Z2179,(R Z6188 u88 88),Z2179,Z2179⟩,⟨Z2997,(R Z7539 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z575,Z4183,Z575,Z575⟩,⟨Z1500,Z5173,Z1500,Z1500⟩,⟨(R u109 Z2323 109),(R Z6473 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R (R Z7748 u108 108) u116 116),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3577,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z967 84),Z4742,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1822,Z5597,Z1822,Z1822⟩,⟨(R u49 Z2529 49),(R Z6719 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z267,Z3761,Z267,Z267⟩,⟨(R u71 Z1186 71),Z4888,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R u39 Z1998 39),Z5846,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2787,Z6988,Z2787,Z2787⟩⟩,⟨⟨Z486,Z4026,Z486,Z486⟩,⟨Z1396,Z5046,Z1396,Z1396⟩,⟨Z2211,Z6256,Z2211,Z2211⟩,⟨(R u124 Z3034 124),(R Z7633 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4395,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1536 93),Z5430,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2358 109),Z6513,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,(R (R Z7818 u108 108) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u84 Z1039 84) u116 116),Z4767,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1838,Z5645,Z1838,Z1838⟩,⟨(R u49 Z2587 49),(R (R Z6823 u88 88) u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,Z3813,Z293,Z293⟩,⟨(R u93 Z1292 93),Z4919,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2069,(R Z5983 u88 88),Z2069,Z2069⟩,⟨(R u120 Z2880 120),(R Z7026 u116 116),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z508,Z4063,Z508,Z508⟩,⟨(R (R Z1437 u20 20) u60 60),Z5105,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2244,Z6372,Z2244,Z2244⟩,⟨(R u124 (R (R Z3104 u108 108) u116 116) 124),(R Z7666 u88 88),(R u124 (R (R Z3104 u108 108) u116 116) 124),(R u124 (R (R Z3104 u108 108) u116 116) 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4494,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u32 (R u16 Z1616 16) 32),Z5476,(R u32 (R u16 Z1616 16) 32),(R u32 (R u16 Z1616 16) 32)⟩,⟨(R u109 Z2409 109),Z6560,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3363⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3680,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1102,Z4820,Z1102,Z1102⟩,⟨(R Z1920 u103 103),Z5692,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6863 u108 108) u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z366,Z3877,Z366,Z366⟩,⟨Z1333,Z4973,Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R Z6056 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2952,(R Z7333 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z547,Z4114,Z547,Z547⟩,⟨(R u29 Z1477 29),Z5132,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6432,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3183,(R Z7705 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4599,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5515,Z1723,Z1723⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6608 u116 116),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3503,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4619,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z5523,Z1750,Z1750⟩,⟨(R u49 Z2490 49),Z6628,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3691,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1111,Z4829,Z1111,Z1111⟩,⟨Z1943,Z5701,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z6905 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3882,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1347,Z4982,Z1347,Z1347⟩,⟨Z2150,(R Z6076 u108 108),Z2150,Z2150⟩,⟨(R u124 Z2973 124),Z7493,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u79 Z557 79),Z4135,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1484 93),Z5150,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2308 45),(R Z6451 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3209,(R Z7719 u116 116),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,Z4706,Z927,Z927⟩,⟨Z1800,Z5567,Z1800,Z1800⟩,⟨(R u113 Z2518 113),Z6683,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3729,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z4863,Z1148,Z1148⟩,⟨Z1969,Z5797,Z1969,Z1969⟩,⟨(R u120 Z2764 120),(R Z6973 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4000,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z5022,Z1370,Z1370⟩,⟨(R Z2185 u108 108),(R Z6212 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3017,Z7544,Z3017,Z3017⟩⟩,⟨⟨Z580,Z4319,Z580,Z580⟩,⟨(R u29 Z1505 29),Z5182,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R Z6484 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u32 Z3280 32),Z7761,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z972 84),Z4750,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1827,Z5615,Z1827,Z1827⟩,⟨(R u113 Z2554 113),Z6730,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z281,Z3767,Z281,Z281⟩,⟨(R u32 Z1203 32),Z4897,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨(R Z2809 u56 56),Z6996,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,⟨Z1407,Z5089,Z1407,Z1407⟩,⟨Z2230,Z6280,Z2230,Z2230⟩,⟨Z3043,(R (R Z7645 u88 88) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4415,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z5438,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u109 Z2363 109),Z6528,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3327,(R Z7835 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1051 29),Z4804,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5667,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2612 113),Z6839,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z298,Z3850,Z298,Z298⟩,⟨Z1309,Z4957,Z1309,Z1309⟩,⟨(R u120 Z2075 120),Z6000,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R Z7228 u88 88),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z522,Z4074,Z522,Z522⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5113,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2253,Z6392,Z2253,Z2253⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7680 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4562,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u32 (R u16 Z1626 16) 32),Z5493,(R u32 (R u16 Z1626 16) 32),(R u32 (R u16 Z1626 16) 32)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6573 u108 108),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z900,Z4655,Z900,Z900⟩,⟨Z1759,Z5530,Z1759,Z1759⟩,⟨(R u49 Z2505 49),(R Z6644 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z3710,Z180,Z180⟩,⟨Z1119,Z4836,Z1119,Z1119⟩,⟨Z1948,Z5759,Z1948,Z1948⟩,⟨Z2731,Z6931,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z380 71),Z3886,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1353,Z4992,Z1353,Z1353⟩,⟨Z2156,Z6092,Z2156,Z2156⟩,⟨(R u124 Z2983 124),(R Z7511 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z567,Z4152,Z567,Z567⟩,⟨(R u93 Z1489 93),Z5156,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R Z6456 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3234,(R Z7734 u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z4732,Z936,Z936⟩,⟨(R Z1814 u103 103),Z5575,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,Z6692,Z2522,Z2522⟩⟩,⟨⟨Z256,Z3738,Z256,Z256⟩,⟨Z1155,Z4870,Z1155,Z1155⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨(R u120 Z2774 120),(R Z6977 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z469,Z4011,Z469,Z469⟩,⟨Z1383,Z5028,Z1383,Z1383⟩,⟨Z2189,Z6228,Z2189,Z2189⟩,⟨(R u124 Z3026 124),Z7559,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z585,Z4343,Z585,Z585⟩,⟨(R u29 Z1509 29),Z5418,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z6496,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7776 u108 108) u116 116),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),Z4756,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,Z5620,Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z6761,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z286,Z3795,Z286,Z286⟩,⟨(R (R Z1224 u20 20) u56 56),Z4908,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 Z2035 39),Z5938,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2820 120),Z7004,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z500,Z4046,Z500,Z500⟩,⟨Z1411,Z5095,Z1411,Z1411⟩,⟨(R Z2236 u108 108),Z6292,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3085 124),(R Z7651 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4447,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1590 93),Z5449,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z6536,Z2382,Z2382⟩,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1076 93),Z4811,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5674,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u113 Z2616 113),Z6847,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z3861,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨Z1321,Z4964,Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6012,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z7250 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4087,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u124 Z1455 124),Z5120,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2263 u60 60),(R Z6404 u88 88),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7690 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4571,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5501,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2453 16),Z6584,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),Z4672,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1763,Z5546,Z1763,Z1763⟩,⟨(R u113 Z2509 113),(R Z6656 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3716,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1138,Z4842,Z1138,Z1138⟩,⟨Z1956,Z5773,Z1956,Z1956⟩,⟨Z2744,Z6951,Z2744,Z2744⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3975,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1357,Z4997,Z1357,Z1357⟩,⟨Z2161,Z6184,Z2161,Z2161⟩,⟨(R u124 Z2987 124),(R Z7524 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4169,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1495 93),Z5163,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R Z6464 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3259,(R Z7741 u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z958 u20 20),Z4738,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1819,Z5586,Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z6708,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z263,Z3758,Z263,Z263⟩,⟨(R Z1172 u7 7),Z4883,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R u39 Z1983 39),Z5841,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2778,Z6983,Z2778,Z2778⟩⟩,⟨⟨Z476,Z4023,Z476,Z476⟩,⟨Z1391,Z5041,Z1391,Z1391⟩,⟨Z2204,(R Z6248 u88 88),Z2204,Z2204⟩,⟨(R u124 Z3031 124),(R (R Z7612 u108 108) u116 116),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z599,Z4367,Z599,Z599⟩,⟨(R u93 Z1533 93),Z5424,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2339 45),(R Z6508 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3302 124),(R (R Z7797 u108 108) u116 116),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4762,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1835,Z5637,Z1835,Z1835⟩,⟨(R u49 Z2577 49),(R Z6820 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z290,Z3803,Z290,Z290⟩,⟨(R u93 Z1281 93),Z4914,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,Z5976,Z2045,Z2045⟩,⟨(R u120 Z2868 120),(R Z7017 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z504,Z4051,Z504,Z504⟩,⟨Z1416,Z5101,Z1416,Z1416⟩,⟨(R Z2240 u108 108),Z6360,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7659 u88 88),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z717,Z4476,Z717,Z717⟩,⟨(R u93 Z1594 93),Z5471,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6548 u116 116),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1091,Z4816,Z1091,Z1091⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5687,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6855,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z353,Z3874,Z353,Z353⟩,⟨Z1328,Z4969,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6028,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),(R (R Z7272 u108 108) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4102,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1473 29),Z5128,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z6420,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3180,(R Z7699 u116 116),Z3180,Z3180⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4588,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5511,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2469,Z6597,Z2469,Z2469⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3540,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z923 84),Z4691,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u39 Z1782 39),Z5554,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2513 113),(R Z6672 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,Z3722,Z189,Z189⟩,⟨(R Z1144 u88 88),Z4848,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1963,Z5781,Z1963,Z1963⟩,⟨(R Z2755 u56 56),(R Z6959 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3980,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,Z5015,Z1362,Z1362⟩,⟨Z2180,Z6192,Z2180,Z2180⟩,⟨Z2999,(R Z7540 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z576 16),Z4185,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5176,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u109 Z2325 109),(R Z6476 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3264,(R Z7749 u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z968 84),Z4744,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1823,Z5608,Z1823,Z1823⟩,⟨(R u49 Z2530 49),Z6722,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨(R u71 Z1190 71),Z4889,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R u39 (R Z1999 u7 7) 39),Z5852,(R u39 (R Z1999 u7 7) 39),(R u39 (R Z1999 u7 7) 39)⟩,⟨(R u39 Z2801 39),Z6991,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z488,Z4027,Z488,Z488⟩,⟨Z1401,Z5049,Z1401,Z1401⟩,⟨Z2212,Z6260,Z2212,Z2212⟩,⟨(R u124 Z3035 124),(R Z7634 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4399,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1552 u96 96),Z5433,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2359 109),Z6516,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3319,(R (R Z7819 u108 108) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),Z4799,(R (R (R u84 Z1040 84) u88 88) u116 116),(R (R (R u84 Z1040 84) u88 88) u116 116)⟩,⟨Z1845,Z5646,Z1845,Z1845⟩,⟨(R u49 Z2588 49),Z6829,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z294,Z3818,Z294,Z294⟩,⟨(R u93 Z1293 93),Z4920,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u120 Z2070 120),(R Z5984 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z7029,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z509,Z4066,Z509,Z509⟩,⟨(R u84 Z1441 84),Z5106,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2246,(R Z6376 u108 108),Z2246,Z2246⟩,⟨Z3105,(R (R (R Z7667 u88 88) u108 108) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4495,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u32 Z1617 32),Z5479,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u109 Z2411 109),Z6564,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3373⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3682,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1105,Z4821,Z1105,Z1105⟩,⟨Z1924,Z5693,Z1924,Z1924⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6868 u108 108),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z367 16),Z3878,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1335,Z4974,Z1335,Z1335⟩,⟨Z2133,Z6060,Z2133,Z2133⟩,⟨Z2953,(R Z7346 u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u79 Z550 79),Z4115,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1478 29),Z5133,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2302 45),Z6436,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3205,Z7711,Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4600,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z5516,Z1733,Z1733⟩,⟨(R (R Z2484 u80 80) u108 108),Z6612,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33861 ok33861)
