import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s31558 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 8633859947400709554314) (lf 963865983540641808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 1441819) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091627) (lf 8781623065464292442182) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79791760605864921497911300) (lf 94568939094032) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 918826688061112360) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 972874285662797832) (lf 65426915254343) (lf 65426915254343)) (lf 16577880243)) (node (node (lf 12147925125) (lf 107214463828020) (lf 12147925125) (lf 12147925125)) (node (lf 136901614280873) (lf 900818887963639860) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523604055) (lf 828753600431046670) (lf 8523604055) (lf 8523604055)) (lf 9372063017957162926262)) (node (node (lf 8412526037914533249156) (lf 1135019264605519939) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 9298276023513268551766) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 8781532974780047196196) (lf 15638257831) (lf 15638257831)) (lf 3449251))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 100062001020944) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756131049612) (lf 1130538759554515012) (lf 129756131049612) (lf 129756131049612)) (lf 9298240007368016167116)) (node (node (lf 909820592747806859) (lf 117660831105040) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11363716799950764785684) (lf 9150548923247225389096) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804653068487) (lf 7969885227341442498568) (lf 135804653068487) (lf 135804653068487)) (lf 16980549875)) (node (node (lf 5972877321) (lf 100062001127478) (lf 5972877321) (lf 5972877321)) (node (lf 1564861) (lf 8855355989767643299894) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 7969669061156398088212) (lf 1876163) (lf 1876163)) (lf 136905641238745)) (node (node (lf 100617059360903) (lf 131954482479200) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 1130522262853320712) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 107763280150566) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 1080973869248479248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 794641) (lf 1130538762373087342) (lf 794641) (lf 794641)) (lf 132507192090799)) (node (node (lf 3154239499) (lf 139651063988240) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424759956) (lf 94564442964012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 792716007184711692) (lf 6510288969) (lf 6510288969)) (lf 66528440377431)) (node (node (lf 1564815) (lf 13087014976) (lf 1564815) (lf 1564815)) (node (lf 8389107757) (lf 1144026463994478656) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 8560027923010472411158) (lf 7047258149) (lf 7047258149)) (lf 2056435)) (node (node (lf 101716168335525) (lf 1135039060579942512) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 1130511268005314572) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803241) (lf 1044943977013116998) (lf 136905372803241) (lf 136905372803241)) (lf 3375405))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 136347495694352) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 792716006916276232) (lf 1728659) (lf 1728659)) (lf 7584194665)) (node (node (lf 12013707411) (lf 1080958479508570156) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 9371765740242601426990) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608356753915930) (lf 6051198666989325418510) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204444672215)) (node (node (lf 88255274414894044227608610) (lf 109962102308936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325175) (lf 1135017065582428232) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 118757322850326) (lf 15369543845) (lf 15369543845)) (lf 14093884496544902398014)) (node (node (lf 6789194545579406164104) (lf 1144006672784883728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7047028745) (lf 1071946878649925659) (lf 7047028745) (lf 7047028745)) (node (lf 16040943787) (lf 13289062470) (lf 16040943787) (lf 16040943787)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 1135002771930857488) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 129754720993307) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 134154915053656) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 109960357789828) (lf 107214463729680) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 900812290893873192) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 882806691161735176) (lf 65426780905495) (lf 65426780905495)) (lf 68727597867123)) (node (node (lf 5838659591) (lf 98966986031156) (lf 5838659591) (lf 5838659591)) (node (lf 136351858458792) (lf 963869282746941492) (lf 136351858458792) (lf 136351858458792)) (node (lf 2089183) (lf 972874286065451022) (lf 2089183) (lf 2089183)) (lf 66528440393817)) (node (node (lf 56628540153895) (lf 117654187327555) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953832472922519257092) (lf 1135043453861691488) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16577781959) (lf 8781541981979301953572) (lf 16577781959) (lf 16577781959)) (lf 3383707))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 1144014369366392848) (lf 130304007577741) (lf 130304007577741)) (node (lf 581647) (lf 16845946950) (lf 581647) (lf 581647)) (lf 9298226494919463764140)) (node (node (lf 9887797105876965343236) (lf 13087014928) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702591025331) (lf 1134999473396383784) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571222) (lf 8560262102494514708488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980582645)) (node (node (lf 153937533648916) (lf 1144014371850010678) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564851) (lf 963870382258569270) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 90169885884436) (lf 1892547) (lf 1892547)) (lf 1121531563521933528)) (node (node (lf 8486322024707362447522) (lf 138546787385379) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 1130534357481406472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 108864000622662) (lf 132506789404873) (lf 132506789404873)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3228021) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 963882476215304208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7584096333) (lf 792710509358055432) (lf 7584096333) (lf 7584096333)) (lf 140203773485231)) (node (node (lf 95667109314694) (lf 963862690173468712) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 8855355984270085161004) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 7969732107153134878732) (lf 14564384969) (lf 14564384969)) (lf 69827109511223)) (node (node (lf 1335331) (lf 136350381572160) (lf 1335331) (lf 1335331)) (node (lf 1548461) (lf 136347495694400) (lf 1548461) (lf 1548461)) (node (lf 7852564549) (lf 101166882144278) (lf 7852564549) (lf 7852564549)) (lf 14020088513050675347516)) (node (node (lf 128104984289447) (lf 1135043453861691459) (lf 128104984289447) (lf 128104984289447)) (node (lf 4899528713) (lf 1130494775464869902) (lf 4899528713) (lf 4899528713)) (node (lf 9150666052579048063144) (lf 1108004267401068632) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408175))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 1135039055815114768) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352149) (lf 82472499068936) (lf 14564352149) (lf 14564352149)) (lf 132507057856689)) (node (node (lf 14161436819) (lf 95668450885678) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669463) (lf 918829987938271278) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 7305586271203111387150) (lf 1728715) (lf 1728715)) (lf 136905775308983)) (node (node (lf 99517413531813) (lf 1135017070347386952) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028284) (lf 9150548943038434689100) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986815079) (lf 7969741127546529169444) (lf 7986815079) (lf 7986815079)) (lf 140204310388927)) (node (node (lf 8560118009301034123400) (lf 918828887084204048) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906183) (lf 1130531060959739942) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930667) (lf 15839199340) (lf 68727060930667) (lf 68727060930667)) (lf 3506497)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059428) (lf 900818886352863248) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5167947789) (lf 1507451) (lf 5167947789) (lf 5167947789)) (node (lf 132507057823917) (lf 135255768875116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1006739467) (lf 4496818192) (lf 1006739467) (lf 1006739467)) (node (lf 16308920467) (lf 9371846801737359360040) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215052822) (lf 1071957875511640072) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 13724936103172250681444)) (node (node (lf 14429642899) (lf 1135006073083625524) (lf 14429642899) (lf 14429642899)) (node (lf 499739) (lf 1144013269855109172) (lf 499739) (lf 499739)) (node (lf 942183) (lf 12349194254) (lf 942183) (lf 942183)) (lf 1693419988264583256)) (node (node (lf 88859811084653856798556166) (lf 1117010368419266646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758963909) (lf 1130480481410842632) (lf 13758963909) (lf 13758963909)) (node (lf 1908841) (lf 8781623046772594769956) (lf 1908841) (lf 1908841)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 6442975248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 630857) (lf 1071984262045827099) (lf 630857) (lf 630857)) (lf 8523751535)) (node (node (lf 13758472331) (lf 136350381572112) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447573) (lf 783720899605282860) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 129751499767816) (lf 1777753) (lf 1777753)) (lf 16712114357)) (node (node (lf 221195) (lf 112155286855744) (lf 221195) (lf 221195)) (node (lf 2056371) (lf 1135007169977778230) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 11812372500) (lf 1925283) (lf 1925283)) (lf 1121531562716496056)) (node (node (lf 1384489) (lf 139646433230883) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 16845438984) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608430249) (lf 130854233178222) (lf 128108608430249) (lf 128108608430249)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 105015240155303) (lf 1135019264605519888) (lf 105015240155303) (lf 105015240155303)) (node (lf 6510157841) (lf 792711608869699592) (lf 6510157841) (lf 6510157841)) (lf 1080995317913796782)) (node (node (lf 1140957193) (lf 783720904101576748) (lf 1140957193) (lf 1140957193)) (node (lf 11437260579116744491030) (lf 1116987273641721900) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354006221000) (lf 101166882062348) (lf 136354006221000) (lf 136354006221000)) (lf 69826975260727)) (node (node (lf 1368227) (lf 138551552344128) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 8855355999663247949896) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 1107982275423682582) (lf 16443580645) (lf 16443580645)) (lf 139105000128748)) (node (node (lf 101716705222821) (lf 1144052852273938499) (lf 101716705222821) (lf 101716705222821)) (node (lf 5973286981) (lf 1130531059349127182) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052578913616040) (lf 15839133804) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849705) (lf 1144052852273938448) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443449493) (lf 8560027915313891016712) (lf 16443449493) (lf 16443449493)) (lf 132507124990128)) (node (node (lf 3556941829) (lf 95663954616366) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651925158) (lf 1135002771931267118) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 828752500919402510) (lf 6510321741) (lf 6510321741)) (lf 140204310323415)) (node (node (lf 125906229469349) (lf 112156629106723) (lf 125906229469349) (lf 125906229469349)) (node (lf 21475369022) (lf 1117004865827766348) (lf 21475369022) (lf 21475369022)) (node (lf 7449927751) (lf 1062946280089419812) (lf 7449927751) (lf 7449927751)) (lf 1148555359906676926)) (node (node (lf 7181017131) (lf 1116987273641295888) (lf 7181017131) (lf 7181017131)) (node (lf 119310502109321) (lf 12349472891) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722466349) (lf 16510287990) (lf 62129722466349) (lf 62129722466349)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1135006070465789968) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 1130531062973005892) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590605)) (node (node (lf 13624254603) (lf 112161125400592) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 9150503887250951602216) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441649815) (lf 7305793433487435923464) (lf 119311441649815) (lf 119311441649815)) (lf 13724936103172250566708)) (node (node (lf 14429905047) (lf 100066497396790) (lf 14429905047) (lf 14429905047)) (node (lf 516123) (lf 900819987475267638) (lf 516123) (lf 516123)) (node (lf 106994141370981130044981282) (lf 118756785979406) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 136905775554745)) (node (node (lf 96218610196615) (lf 1144031961552699459) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490495621) (lf 138000521560072) (lf 13490495621) (lf 13490495621)) (node (lf 66528037642313) (lf 101166882275366) (lf 66528037642313) (lf 66528037642313)) (lf 3457297))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 139646432968720) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 794697) (lf 16846225512) (lf 794697) (lf 794697)) (lf 8523735143)) (node (node (lf 918828891447050372) (lf 138546787147792) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 9371756731943835041836) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882121) (lf 135249057988616) (lf 66526426882121) (lf 66526426882121)) (lf 16443547829)) (node (node (lf 12617678988) (lf 117660831105088) (lf 12617678988) (lf 12617678988)) (node (lf 4362575917) (lf 112156629106752) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 6125057705276382412822) (lf 1876069) (lf 1876069)) (lf 1040507)) (node (node (lf 57727112224777) (lf 1117024659922944112) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 138000521592844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 891820490170613828) (lf 136904835899593) (lf 136904835899593)) (lf 3260711))) (node (node (node (lf 2617434119) (lf 3473785) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 1117010363385823248) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151123) (lf 78074452492296) (lf 5839151123) (lf 5839151123)) (lf 1974385)) (node (node (lf 3422724115) (lf 94564442800163) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 7379517380278345973806) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007709) (lf 891813890684928012) (lf 1007709) (lf 1007709)) (lf 140204444672243)) (node (node (lf 29140078370853) (lf 918844280247222339) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 9150548940839411433544) (lf 8523341879) (lf 8523341879)) (node (lf 15906676933) (lf 12349259798) (lf 15906676933) (lf 15906676933)) (lf 2089087)) (node (node (lf 101716705222793) (lf 92365419511824) (lf 101716705222793) (lf 101716705222793)) (node (lf 48933166948361) (lf 16845537300) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 891820490707484740) (lf 16040960235) (lf 16040960235)) (lf 3359035))) (node (node (node (lf 1140924421) (lf 3506559) (lf 1140924421) (lf 1140924421)) (node (lf 131953275027628) (lf 810740298346299432) (lf 131953275027628) (lf 131953275027628)) (node (lf 134154915823764) (lf 7969741112153366380552) (lf 134154915823764) (lf 134154915823764)) (lf 16577896691)) (node (node (lf 12147925139) (lf 1135002774548742190) (lf 12147925139) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 819754094670823476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338135) (lf 8560027918612425900046) (lf 6510338135) (lf 6510338135)) (lf 9372063017957968363734)) (node (node (lf 125906229436549) (lf 1080976068271767619) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 1080981565830070358) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1107986674409717796) (lf 6912794663) (lf 6912794663)) (lf 3293443)) (node (node (lf 11611234443) (lf 819750793317302288) (lf 11611234443) (lf 11611234443)) (node (lf 972888033719779464) (lf 138004548419692) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110016824881924623630630988) (lf 118760409858116) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342661))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 95663954444304) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 2056368) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 118760544075846) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 110512261111943) (lf 95668450738192) (lf 110512261111943) (lf 110512261111943)) (node (lf 3557187603) (lf 92365419708456) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 1044931879700856840) (lf 48934106488855) (lf 48934106488855)) (lf 16309182643)) (node (node (lf 1237015) (lf 918833285130903604) (lf 1237015) (lf 1237015)) (node (lf 101717040857256) (lf 9371846808334429126708) (lf 101717040857256) (lf 101717040857256)) (node (lf 1040479) (lf 8560036925811680657422) (lf 1040479) (lf 1040479)) (lf 9372058511608756486326)) (node (node (lf 8412526040113556504708) (lf 1144026466477916236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1117024657037197408) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 7969885242734605287460) (lf 16577847527) (lf 16577847527)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1080963973643681808) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 16845930564) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9298240007368016167084)) (node (node (lf 1155085) (lf 6442737680) (lf 1155085) (lf 1155085)) (node (lf 11363716799950764670996) (lf 9371909852132142661672) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804116066455) (lf 8560181037701221892104) (lf 135804116066455) (lf 135804116066455)) (lf 139104664576181)) (node (node (lf 5972860937) (lf 107214598307894) (lf 5972860937) (lf 5972860937)) (node (lf 1548467) (lf 9150503894947532996662) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 792723704303091732) (lf 1876131) (lf 1876131)) (lf 136905641238713)) (node (node (lf 127005875364007) (lf 136350381572192) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839069255) (lf 1130531058946473992) (lf 5839069255) (lf 5839069255)) (node (lf 108807456308923179341512744) (lf 8560262118987189125158) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277079))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 1117002666804314128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 925713) (lf 16846274670) (lf 925713) (lf 925713)) (lf 140203907735783)) (node (node (lf 9961448974183116652550) (lf 900812295390167080) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002839869819446395028) (lf 900814489917128748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967257) (lf 828744804203675660) (lf 8120967257) (lf 8120967257)) (lf 66528440377399)) (node (node (lf 1826959) (lf 131952334995520) (lf 1826959) (lf 1826959)) (node (lf 12685058221) (lf 117654187327552) (lf 12685058221) (lf 12685058221)) (node (lf 7852630117) (lf 90170020102166) (lf 7852630117) (lf 7852630117)) (lf 2056427)) (node (node (lf 128104447402149) (lf 1144046257687216240) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 1130531059214909452) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 1107994371796418630) (lf 132506789159081) (lf 132506789159081)) (lf 3391789))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 138546787385360) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309215443) (lf 828744803935240200) (lf 16309215443) (lf 16309215443)) (lf 132507192107241)) (node (node (lf 14161191059) (lf 1135001675037114412) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 918829986595995694) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827027) (lf 792714907807285262) (lf 1827027) (lf 1827027)) (lf 140204444672183)) (node (node (lf 88255274378863047984037892) (lf 109957605818435) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 1144024264971386952) (lf 1564847) (lf 1564847)) (node (lf 9003074085041038983332) (lf 127553416003606) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 14093884496544365527102)) (node (node (lf 8560118009301034123428) (lf 783720896249823248) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57730333745161) (lf 16845668388) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 14497022040) (lf 15772246187) (lf 15772246187)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 1144009971319816208) (lf 59927477723173) (lf 59927477723173)) (node (lf 5167996997) (lf 138004548485228) (lf 5167996997) (lf 5167996997)) (node (lf 130307900154029) (lf 135254426697816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900812293645844612) (lf 100066497314832) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308936883) (lf 8855337967672552390696) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151174) (lf 891813890416492552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727329415221)) (node (node (lf 5838921751) (lf 98962489499700) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 1080962874132398132) (lf 516157) (lf 516157)) (node (lf 1585320401457348696) (lf 11812323342) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 66528440295513)) (node (node (lf 30239724199943) (lf 117660831187030) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681079912863791333380) (lf 1144050653250650208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 9076689887159191650340) (lf 16577781927) (lf 16577781927)) (lf 3178761))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 109955995140112) (lf 130304812884133) (lf 130304812884133)) (node (lf 909327) (lf 1130533263338471512) (lf 909327) (lf 909327)) (lf 9298240007367613317292)) (node (node (lf 81000834017446539126980612) (lf 131952334995472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 1144006672785342504) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 8707836055084459556872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104933028021)) (node (node (lf 153937533648904) (lf 109955995164736) (lf 153937533648904) (lf 153937533648904)) (node (lf 1564843) (lf 9150548930943806783542) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 101166882127892) (lf 1892515) (lf 1892515)) (lf 1121531563521933496)) (node (node (lf 8486285992611741450374) (lf 138549404860512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 1130537656016338952) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 118759605272664) (lf 132506789404841) (lf 132506789404841)) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3277173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318524510375) (lf 112156629106704) (lf 97318524510375) (lf 97318524510375)) (node (lf 6510190609) (lf 76974940848136) (lf 6510190609) (lf 6510190609)) (lf 140203773452463)) (node (node (lf 9346855575561) (lf 92369916264488) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 9298077842039919706156) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 8781388846397831544844) (lf 16711885015) (lf 16711885015)) (lf 66528440279127)) (node (node (lf 303139) (lf 136347495456832) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 138546787385408) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 891809493309505558) (lf 7852564517) (lf 7852564517)) (lf 14020088513050675216444)) (node (node (lf 101716168335497) (lf 1135043458626453624) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 96766552924174) (lf 57730333745223) (lf 57730333745223)) (node (lf 8855486620552901755048) (lf 14496956504) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 1144046255204073488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400389) (lf 792723703497785352) (lf 16443400389) (lf 16443400389)) (lf 132507124990184)) (node (node (lf 945853788350218387) (lf 918829992434565166) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135801968418967) (lf 963865984212058158) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056403) (lf 8559964868217642598414) (lf 2056403) (lf 2056403)) (lf 140204310421719)) (node (node (lf 95119098552453) (lf 1144024269602144328) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223028284) (lf 9298122895628379537484) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274567) (lf 91270471270436) (lf 7047274567) (lf 7047274567)) (lf 1148555360443678942)) (node (node (lf 8560118009301034107016) (lf 963864884028997648) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502125705) (lf 1130533259983028262) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478765) (lf 1108016362565845102) (lf 68726792478765) (lf 68726792478765)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 98962489376784) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7315496973) (lf 2056376) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091597) (lf 135256305746036) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 80396297311661228071944203) (lf 13086752784) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8929043885775664726162) (lf 7896125290236420390952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 1098979473275912200) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 112434676557187077582389300)) (node (node (lf 118209782145171) (lf 1135006070465912884) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007677) (lf 918834384642506806) (lf 1007677) (lf 1007677)) (node (lf 942187) (lf 7305793436785970806798) (lf 942187) (lf 942187)) (lf 1693419988264484952)) (node (node (lf 88859811120682653817520134) (lf 1135024764781297750) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 1130481580922486792) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227529) (lf 8781695104366632828964) (lf 62129454227529) (lf 62129454227529)) (lf 3522827))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 131948912050192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 794701) (lf 1130534363923857512) (lf 794701) (lf 794701)) (lf 69826572574767)) (node (node (lf 11610988677) (lf 136347495456784) (lf 11610988677) (lf 11610988677)) (node (lf 134702859493557) (lf 7527082324569524437036) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348809) (lf 9076870015751124008968) (lf 53332287348809) (lf 53332287348809)) (lf 16980549861)) (node (node (lf 1220749) (lf 112163272884288) (lf 1220749) (lf 1220749)) (node (lf 2056363) (lf 1144014369366736950) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 891813891221798932) (lf 1990851) (lf 1990851)) (lf 1121530463204868280)) (node (node (lf 22542605918217) (lf 139648916504672) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 1130481581190922252) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136905372803301) (lf 134152768061556) (lf 136905372803301) (lf 136905372803301)) (lf 3326245))) (node (node (node (lf 1543626759) (lf 3408249) (lf 1543626759) (lf 1543626759)) (node (lf 97318524477583) (lf 1144026463994478608) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583899665) (lf 828740405888663560) (lf 7583899665) (lf 7583899665)) (lf 1144046262788374702)) (node (node (lf 1224988445433233416) (lf 819749701120606252) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11437512784544503578662) (lf 1135001672419639340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778333) (lf 972874285931233292) (lf 778333) (lf 778333)) (lf 69826975162455)) (node (node (lf 1400995) (lf 139648916504640) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 9298077857433082495048) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 11812388886) (lf 15638241477) (lf 15638241477)) (lf 139105000128700)) (node (node (lf 97318121808009) (lf 1144052856904466556) (lf 97318121808009) (lf 97318121808009)) (node (lf 7047028805) (lf 1130533258372415502) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 15973351534) (lf 1925227) (lf 1925227)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 132503030833321) (lf 7379472340983537303592) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443285653) (lf 90169080578056) (lf 16443285653) (lf 16443285653)) (lf 132507124957360)) (node (node (lf 1243022085866012676) (lf 107214061436974) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076653869361651925142) (lf 1144009971320225838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 7231862345302922264590) (lf 8389402717) (lf 8389402717)) (lf 140204310323383)) (node (node (lf 125905424130181) (lf 112161125564492) (lf 125905424130181) (lf 125905424130181)) (node (lf 21475369020) (lf 1135019264605683788) (lf 21475369020) (lf 21475369020)) (node (lf 7449927719) (lf 1098975077108449316) (lf 7449927719) (lf 7449927719)) (lf 9408965512754617893054)) (node (node (lf 3154468875) (lf 1135001672419213328) (lf 3154468875) (lf 3154468875)) (node (lf 128106595131529) (lf 16845832368) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792429645) (lf 9076689904751377694788) (lf 68726792429645) (lf 68726792429645)) (lf 3227973)))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 1144013269854748688) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1130533261996294212) (lf 130305886822541) (lf 130305886822541)) (lf 139104127590573)) (node (node (lf 11476787339) (lf 112155286855696) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 9298077839840896450600) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 7969876220142187741192) (lf 135804250415255) (lf 135804250415255)) (lf 139104933028083)) (node (node (lf 963870385950048390) (lf 107214598045750) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007679) (lf 9298059833138968330294) (lf 1007679) (lf 1007679)) (node (lf 1892581) (lf 135249460641806) (lf 1892581) (lf 1892581)) (lf 136905775456473)) (node (node (lf 127005338443943) (lf 131948912312355) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369609413) (lf 138001058430984) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642281) (lf 11812519974) (lf 66528037642281) (lf 66528037642281)) (lf 3490065))) (node (node (node (lf 10000343173) (lf 3391851) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 918844280247222288) (lf 1433647) (lf 1433647)) (node (lf 925769) (lf 1130534364192292972) (lf 925769) (lf 925769)) (lf 7449927727)) (node (node (lf 1171471) (lf 138551552344080) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 819749696624312364) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 6051171644292049518604) (lf 5973401673) (lf 5973401673)) (lf 9298276040563618513076)) (node (node (lf 1237135) (lf 6442975267) (lf 1237135) (lf 1237135)) (node (lf 8389140541) (lf 1080976068271767616) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 792723704437309462) (lf 7315726437) (lf 7315726437)) (lf 1007723)) (node (node (lf 1333088032240467976) (lf 1117024657037197379) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1035945575395639430) (lf 101164465217548) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 1044942877501489220) (lf 136904835899561) (lf 136904835899561)) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3539321) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 1135024762163740688) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512451469747699730) (lf 792714907404632072) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 62129856946281)) (node (node (lf 5570224147) (lf 94568939520044) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 7527091332868290822190) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 1071957875780075532) (lf 761883) (lf 761883)) (lf 136905775538391)) (node (node (lf 29139809902597) (lf 963880277192015907) (lf 29139809902597) (lf 29139809902597)) (node (lf 8523341871) (lf 9371909869724328706120) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 7305793441184017317910) (lf 15906676901) (lf 15906676901)) (lf 69826975227999)) (node (node (lf 128105521225897) (lf 1080956277062172688) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259970569) (lf 16845553686) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 13154844740) (lf 15906726091) (lf 15906726091)) (lf 3391803))) (node (node (node (lf 2751602697) (lf 3539327) (lf 2751602697) (lf 2751602697)) (node (lf 131953275027624) (lf 7379517376979811090472) (lf 131953275027624) (lf 131953275027624)) (node (lf 134154513055892) (lf 91268592222216) (lf 134154513055892) (lf 134154513055892)) (lf 16443662547)) (node (node (lf 12147925125) (lf 1144009973803499566) (lf 12147925125) (lf 12147925125)) (node (lf 101717107974313) (lf 918833285130879028) (lf 101717107974313) (lf 101717107974313)) (node (lf 794719) (lf 8781388847497343172622) (lf 794719) (lf 794719)) (lf 9372063017957968363702)) (node (node (lf 6641602578041397330052) (lf 1117004865827602499) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 1117010363385905238) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 12349374500) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 15772000427) (lf 95661806960656) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 138004682637422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630956) (lf 127556503011396) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162439))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1080959575597105168) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 138001864130628) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 127556637229126) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 110512261111941) (lf 98966985670672) (lf 110512261111941) (lf 110512261111941)) (node (lf 7717953587) (lf 7527172394363048755240) (lf 7717953587) (lf 7717953587)) (node (lf 65426915254295) (lf 1062946278210371592) (lf 65426915254295) (lf 65426915254295)) (lf 9224480056519836713138)) (node (node (lf 5838659603) (lf 963869287243235380) (lf 5838659603) (lf 5838659603)) (node (lf 136351858475188) (lf 918833286473154612) (lf 136351858475188) (lf 136351858475188)) (node (lf 17114587351) (lf 91268994875406) (lf 17114587351) (lf 17114587351)) (lf 2039929)) (node (node (lf 1368103) (lf 1144026463994478659) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1135039055815114848) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 8560181053094384680996) (lf 16040911047) (lf 16040911047)) (lf 3514795))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 1116992771199516688) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131000460) (lf 1130522267014070342) (lf 129756131000460) (lf 129756131000460)) (lf 8855504637150434525356)) (node (node (lf 24740152582149) (lf 10939531280) (lf 24740152582149) (lf 24740152582149)) (node (lf 101716973740197) (lf 1080956277062631464) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 9076689871766028861448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16443662517)) (node (node (lf 153933104447496) (lf 1080963977066709046) (lf 153933104447496) (lf 153933104447496)) (node (lf 1548459) (lf 9298077847537477845046) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 7305649324896429572116) (lf 1925351) (lf 1925351)) (lf 136905641107641)) (node (node (lf 127005338427527) (lf 136347495694403) (lf 127005338427527) (lf 127005338427527)) (node (lf 6912925767) (lf 1130533257969762312) (lf 6912925767) (lf 6912925767)) (node (lf 108807751456828358694338600) (lf 127554489745446) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3178869) (lf 13221601413) (lf 13221601413)) (node (lf 11142328842320922066958) (lf 1135017065582231568) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510190665) (lf 16846323828) (lf 6510190665) (lf 6510190665)) (lf 132507192058031)) (node (node (lf 11745222795) (lf 918826688060915747) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 9371846803936382615596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901705) (lf 792723703766220812) (lf 8120901705) (lf 8120901705)) (lf 69827109511271)) (node (node (lf 14966513807) (lf 131948912074816) (lf 14966513807) (lf 14966513807)) (node (lf 1548469) (lf 1117010363385823296) (lf 1548469) (lf 1548469)) (node (lf 7315693637) (lf 9076545764274534137878) (lf 7315693637) (lf 7315693637)) (lf 2072701)) (node (node (lf 101716705222823) (lf 1144046255204073539) (lf 101716705222823) (lf 101716705222823)) (node (lf 40136939708425) (lf 1130533258238197772) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835670185) (lf 13288996934) (lf 136904835670185) (lf 136904835670185)) (lf 3457325))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 8781442908838841073806) (lf 139646433230864) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 8781325793804024987656) (lf 14430134419) (lf 14430134419)) (lf 132507192107185)) (node (node (lf 12013723795) (lf 1144008874291871788) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 95663954591790) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 6051207674188580175886) (lf 1827019) (lf 1827019)) (lf 136905775440087)) (node (node (lf 88255274414891845003001860) (lf 109964249792584) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 9372081006510169096264) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 135249997512726) (lf 1892455) (lf 1892455)) (lf 115457101795695841518534718)) (node (node (lf 8560081976655523119240) (lf 810742494416699408) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 138000521805862) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 1108013064030961768) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 819754091852234768) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241755205) (lf 130854232637467) (lf 6241755205) (lf 6241755205)) (node (lf 139104396091621) (lf 134155988795496) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109962438189190) (lf 100060054863888) (lf 109962438189190) (lf 109962438189190)) (node (lf 12282388627) (lf 9150485872852442087464) (lf 12282388627) (lf 12282388627)) (node (lf 103366625961301253300994070) (lf 972878683709308936) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727597867061)) (node (node (lf 10256777044238822162438) (lf 107214464090164) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499763) (lf 1116991671688233012) (lf 499763) (lf 499763)) (node (lf 942181) (lf 972878684111962126) (lf 942181) (lf 942181)) (lf 66528306077785)) (node (node (lf 56628540203047) (lf 1080981569252753494) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 1144052852273938528) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 108862657576996) (lf 15503777959) (lf 15503777959)) (lf 3211529))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 112155286831120) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449665551) (lf 16846094424) (lf 7449665551) (lf 7449665551)) (lf 1957999)) (node (node (lf 9887797121270128132100) (lf 131948912074768) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322573461) (lf 9150666016837537234984) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061472918) (lf 118756383326216) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712114405)) (node (node (lf 153937533632520) (lf 112155286831139) (lf 153937533632520) (lf 153937533632520)) (node (lf 2056383) (lf 1080963973644025910) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 972874286468104212) (lf 1990891) (lf 1990891)) (lf 1121531563521802424)) (node (node (lf 8486322021408760414342) (lf 138546787385411) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497927) (lf 1130538755527983112) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 127555698294888) (lf 136904835915977) (lf 136904835915977)) (lf 3227941))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1006706695) (lf 1006706695)) (node (lf 97318524510351) (lf 1080976068271767568) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583932433) (lf 5534662808028219293704) (lf 7583932433) (lf 7583932433)) (lf 1144046262788374758)) (node (node (lf 1140973581) (lf 92365419733032) (lf 1140973581) (lf 1140973581)) (node (lf 65424633258007) (lf 963864884700430380) (lf 65424633258007) (lf 65424633258007)) (node (lf 136903762043081) (lf 792724803277864972) (lf 136903762043081) (lf 136903762043081)) (lf 66528440148023)) (node (node (lf 319523) (lf 138549404860480) (lf 319523) (lf 319523)) (node (lf 2072765) (lf 139646433230912) (lf 2072765) (lf 2072765)) (node (lf 6778560549) (lf 972874286602321942) (lf 6778560549) (lf 6778560549)) (lf 14020088513050138345532)) (node (node (lf 128105521160359) (lf 1144050657881211000) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 101164599435278) (lf 48933166964745) (lf 48933166964745)) (node (lf 9150634525732254580904) (lf 15570698344) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3506479))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 97318524526761) (lf 1135043453861691408) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443449541) (lf 828752500516749320) (lf 16443449541) (lf 16443449541)) (lf 1085498367919587504)) (node (node (lf 1220629) (lf 963865988708352046) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 1080959575597514798) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056395) (lf 6125057700878335901710) (lf 2056395) (lf 2056395)) (lf 140204310421687)) (node (node (lf 125905692598437) (lf 963882481382768716) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028284) (lf 9371909871923351961676) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274535) (lf 101166882258980) (lf 7047274535) (lf 7047274535)) (lf 1148555360443678910)) (node (node (lf 1400875) (lf 94564442800144) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 16845684774) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 15973417070) (lf 68727060930637) (lf 68727060930637)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 11068532865973856059404) (lf 1080962874132037648) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871749) (lf 1130512371275055172) (lf 130305886871749) (lf 130305886871749)) (lf 139104396091565)) (node (node (lf 9597722763) (lf 109962102112272) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 918826689403387944) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 1107986672530669576) (lf 135804250415315) (lf 135804250415315)) (lf 13724936103172250681396)) (node (node (lf 12282159239) (lf 1135014320561684532) (lf 12282159239) (lf 12282159239)) (node (lf 516147) (lf 100062001102902) (lf 516147) (lf 516147)) (node (lf 876611) (lf 7969885230639977381902) (lf 876611) (lf 876611)) (lf 1693419988130267224)) (node (node (lf 88859811120685952352403462) (lf 1135024762163740739) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 1130485978969063432) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500738633) (lf 127554355527716) (lf 66527500738633) (lf 66527500738633)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 136347495432208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 925773) (lf 1130537662458789992) (lf 925773) (lf 925773)) (lf 8523735147)) (node (node (lf 13758472325) (lf 136352529055760) (lf 13758472325) (lf 13758472325)) (node (lf 101716973625493) (lf 810742497369554988) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 130851011411976) (lf 66526963769431) (lf 66526963769431)) (lf 139104664461493)) (node (node (lf 1548437) (lf 117658683621440) (lf 1548437) (lf 1548437)) (node (lf 1126004373065187498) (lf 918844280247222336) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990819) (lf 12349243412) (lf 1990819) (lf 1990819)) (lf 2056315)) (node (node (lf 57727112241189) (lf 139646433230915) (lf 57727112241189) (lf 57727112241189)) (node (lf 963880284776317062) (lf 1130484879725854732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789388489) (lf 135252279689334) (lf 132506789388489) (lf 132506789388489)) (lf 3162407))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 117654187327504) (lf 131403519221927) (lf 131403519221927)) (node (lf 7584096273) (lf 8781289765007005958152) (lf 7584096273) (lf 7584096273)) (lf 1144046262788341934)) (node (node (lf 1204243) (lf 918828892922937388) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1144008871808598060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761939) (lf 1098975075497836556) (lf 761939) (lf 761939)) (lf 69826975162423)) (node (node (lf 1466531) (lf 139646432993344) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 9371864833728054919240) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 891813891356016662) (lf 15638241445) (lf 15638241445)) (lf 139105000063164)) (node (node (lf 128104984289445) (lf 92363272028176) (lf 128104984289445) (lf 128104984289445)) (node (lf 4899512329) (lf 16845488142) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 16376004724) (lf 7449976939) (lf 7449976939)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 97318457409704) (lf 774711501327269928) (lf 97318457409704) (lf 97318457409704)) (node (lf 134154915823812) (lf 792724803009429512) (lf 134154915823812) (lf 134154915823812)) (lf 132506990739632)) (node (node (lf 12147925139) (lf 1080959579020197934) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 9372026949020989390894) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 7305649321597894688782) (lf 8389369933) (lf 8389369933)) (lf 140204310192311)) (node (node (lf 99517413499013) (lf 112156629106755) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 1144026463994642508) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 11812503588) (lf 7986798663) (lf 7986798663)) (lf 3162371)) (node (node (lf 7181033515) (lf 1144008871808172048) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906121) (lf 138001864065092) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792429613) (lf 108864805060676) (lf 68726792429613) (lf 68726792429613)) (lf 3260741)))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 100059853537296) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756131049668) (lf 1130534361507938372) (lf 129756131049668) (lf 129756131049668)) (lf 130307497500845)) (node (node (lf 13624270987) (lf 117658683621392) (lf 13624270987) (lf 13624270987)) (node (lf 11363464594523139899412) (lf 9371864816135868874792) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804116164807) (lf 8560172030501967134728) (lf 135804116164807) (lf 135804116164807)) (lf 16712114419)) (node (node (lf 1543675913) (lf 918834390481076278) (lf 1543675913) (lf 1543675913)) (node (lf 417835) (lf 9371846809433940754486) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 792716007721582612) (lf 1925349) (lf 1925349)) (lf 136905775456441)) (node (node (lf 100616656707719) (lf 131952334995552) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758931077) (lf 1130511267736879112) (lf 13758931077) (lf 13758931077)) (node (lf 62129453998121) (lf 1107986674543935526) (lf 62129453998121) (lf 62129453998121)) (lf 3391763))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 963880277192015888) (lf 25841409253391) (lf 25841409253391)) (node (lf 598033) (lf 1130537662727225452) (lf 598033) (lf 598033)) (lf 8523735087)) (node (node (lf 25839664226315) (lf 139648916504592) (lf 25839664226315) (lf 25839664226315)) (node (lf 6936804533563976614036) (lf 900814488306450476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901719) (lf 792711609138135052) (lf 8120901719) (lf 8120901719)) (lf 2023543)) (node (node (lf 1564823) (lf 10939531328) (lf 1564823) (lf 1564823)) (node (lf 4094074925) (lf 1117004865827602496) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 7305649325995941199894) (lf 7852597349) (lf 7852597349)) (lf 2072827)) (node (node (lf 1333122667058085896) (lf 1117024662070427760) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1646665) (lf 101164466003980) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 13154779204) (lf 128108474212521) (lf 128108474212521)) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 1144031961552699408) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761491) (lf 81372987424776) (lf 1761491) (lf 1761491)) (lf 7584211053)) (node (node (lf 82814444134824463330082835) (lf 94564442988588) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 819750796135940142) (lf 135802102669491) (lf 135802102669491)) (node (lf 680011) (lf 12349177868) (lf 680011) (lf 680011)) (lf 136905775538359)) (node (node (lf 55528894341157) (lf 963880277192015939) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 1080973869248675912) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 8560181045397803286550) (lf 16443547845) (lf 16443547845)) (lf 14093884496544902529118)) (node (node (lf 128104984289417) (lf 1116985074618007568) (lf 128104984289417) (lf 128104984289417)) (node (lf 7047159881) (lf 96768029392923) (lf 7047159881) (lf 7047159881)) (node (lf 15906726059) (lf 1071965575314260038) (lf 15906726059) (lf 15906726059)) (lf 3473723))) (node (node (node (lf 4899086345) (lf 112161125400643) (lf 4899086345) (lf 4899086345)) (node (lf 131953275011240) (lf 7896026211044618059816) (lf 131953275011240) (lf 131953275011240)) (node (lf 134154915709076) (lf 101166882029576) (lf 134154915709076) (lf 134154915709076)) (lf 16443662515)) (node (node (lf 1220741) (lf 819754099167117364) (lf 1220741) (lf 1220741)) (node (lf 136901614297269) (lf 98962489475124) (lf 136901614297269) (lf 136901614297269)) (node (lf 8523620447) (lf 90169483231246) (lf 8523620447) (lf 8523620447)) (lf 9372063017957968232630)) (node (node (lf 8412526040113757855906) (lf 1117004870861127756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 1135024762163822678) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 7305793448880598712356) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 11745452171) (lf 900815587817930768) (lf 11745452171) (lf 11745452171)) (node (lf 8560262138234951729288) (lf 138005085290612) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016382146554406048989228) (lf 134153572876356) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211591))))) (node (node (node (node (node (lf 1106053) (lf 3490127) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 1116988373152940048) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053954476615417994) (lf 127555697704987) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 127557845188696) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 92368171745412) (lf 98960543219728) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282405043) (lf 7896107275837910876200) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003799) (lf 11812274184) (lf 65426781003799) (lf 65426781003799)) (lf 2007157)) (node (node (lf 3691175943) (lf 98962489376803) (lf 3691175943) (lf 3691175943)) (node (lf 136351858475176) (lf 9298077846437966217268) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827031) (lf 101166882078734) (lf 1827031) (lf 1827031)) (lf 66528440393833)) (node (node (lf 30239724216359) (lf 117658683703382) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512800755778) (lf 1144046255204073568) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040911015) (lf 8707755005684329529380) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511117) (lf 1135007169977434128) (lf 103915728511117) (lf 103915728511117)) (node (lf 909383) (lf 1130531063107223622) (lf 909383) (lf 909383)) (lf 9298240007368015970476)) (node (node (lf 42334217707533) (lf 6442999824) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740181) (lf 1116985074618466344) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 108860778528776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104933028069)) (node (node (lf 1261056275651919880) (lf 1135007172595253302) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2056381) (lf 9371864823832450269238) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 8781388850795878055956) (lf 1990887) (lf 1990887)) (lf 136904835801273)) (node (node (lf 6715398561535624495238) (lf 136352529055840) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5839052807) (lf 1071931485487063048) (lf 5839052807) (lf 5839052807)) (node (lf 136905372803303) (lf 107764488994884) (lf 136905372803303) (lf 136905372803303)) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3195253) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 1144024264971190288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5167980561) (lf 16846340214) (lf 5167980561) (lf 5167980561)) (lf 140203907735727)) (node (node (lf 11745222791) (lf 918841537642201128) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 918828888426643500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900407449987498056) (lf 7305649320498383061004) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 69827109511255)) (node (node (lf 122058542596238) (lf 131954482479168) (lf 122058542596238) (lf 122058542596238)) (node (lf 16980091061) (lf 131948912312384) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 91269531746326) (lf 7315693605) (lf 7315693605)) (lf 14020088513050675347548)) (node (node (lf 97318121824393) (lf 1135043456478969976) (lf 97318121824393) (lf 97318121824393)) (node (lf 5973286983) (lf 16845471756) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063176) (lf 1062968271127281752) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359023))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 1117024657037197328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443449555) (lf 9076473698983914684424) (lf 16443449555) (lf 16443449555)) (lf 132507192074417)) (node (node (lf 14161207443) (lf 819750800632234030) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 900815589428756526) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 828744804337893390) (lf 2056415) (lf 2056415)) (lf 136905775440055)) (node (node (lf 88255274414894044026257412) (lf 1135017065582231619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2089151) (lf 963882476886474828) (lf 2089151) (lf 2089151)) (node (lf 7449944167) (lf 7305658340891777351716) (lf 7449944167) (lf 7449944167)) (lf 140204310388959)) (node (node (lf 8560118005452542083208) (lf 94562295316496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 1130511269750145062) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 15570763880) (lf 1941613) (lf 1941613)) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 11068316684945203691532) (lf 98960341893136) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7315497029) (lf 1507355) (lf 7315497029) (lf 7315497029)) (node (lf 132507057823949) (lf 135255500439656) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 109962438189188) (lf 10939269136) (lf 109962438189188) (lf 109962438189188)) (node (lf 16308953267) (lf 9298059825442386935848) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 1044936277747367944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727329300533)) (node (node (lf 12282159251) (lf 1116999922052169780) (lf 12282159251) (lf 12282159251)) (node (lf 499755) (lf 1135006070466150452) (lf 499755) (lf 499755)) (node (lf 876647) (lf 1098979473678565390) (lf 876647) (lf 876647)) (lf 1693419988264583272)) (node (node (lf 88859811120685952419553314) (lf 1080981565829988419) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940561512599404548) (lf 2056219) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266164902) (lf 8560262117887677497380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3260771) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 117653516058640) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920488879004368910) (lf 1130533264412213352) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 69826572574823)) (node (node (lf 11610988683) (lf 131954482479120) (lf 11610988683) (lf 11610988683)) (node (lf 103916265447589) (lf 9372062974519473537064) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 127552476479496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641205941)) (node (node (lf 221203) (lf 112161125400640) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 1116992771199860790) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 1062946279015677972) (lf 1925315) (lf 1925315)) (lf 9187586568371679461560)) (node (node (lf 8486322024707295297670) (lf 138551552344160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 9127026696) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915945) (lf 129754721550444) (lf 136904835915945) (lf 136904835915945)) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221931) (lf 1117004865827602448) (lf 131403519221931) (lf 131403519221931)) (node (lf 7584096329) (lf 6051171642093026263048) (lf 7584096329) (lf 7584096329)) (lf 9372026984762366017710)) (node (node (lf 1140973577) (lf 107213658783784) (lf 1140973577) (lf 1140973577)) (node (lf 65424633159703) (lf 1080958476085887020) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885001) (lf 828753600296828940) (lf 16711885001) (lf 16711885001)) (lf 69826975260759)) (node (node (lf 1351843) (lf 138546787147840) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 918844281589432392) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 1098975076168925206) (lf 15906709733) (lf 15906709733)) (lf 114852565098911132447113276)) (node (node (lf 128104447402121) (lf 1144052854756982908) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 1130511268139532302) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579047833768) (lf 1099008063262589036) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849709) (lf 1144050653250650128) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564237461) (lf 7969732104954111623176) (lf 14564237461) (lf 14564237461)) (lf 1085498367919587504)) (node (node (lf 3556941843) (lf 95668451147822) (lf 3556941843) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 1116988373153349678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 137453853360330) (lf 792723703900438542) (lf 137453853360330) (lf 137453853360330)) (lf 135805995245751)) (node (node (lf 99517145063557) (lf 963882476215304259) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223028284) (lf 1080976068271931468) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986864231) (lf 972874287541846052) (lf 7986864231) (lf 7986864231)) (lf 1148555360443547838)) (node (node (lf 3154485291) (lf 1080958476085461008) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 12349472795) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 16376070260) (lf 68727060930605) (lf 68727060930605)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 11068532865973856010252) (lf 1116991671687872528) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 112713566560397) (lf 1130522266879852612) (lf 112713566560397) (lf 112713566560397)) (lf 132507057627309)) (node (node (lf 11476770955) (lf 109955995164688) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 8855355982071061905448) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 12349145096) (lf 135804250415303) (lf 135804250415303)) (lf 13724918087124272316468)) (node (node (lf 14429642887) (lf 1144013272338382900) (lf 14429642887) (lf 14429642887)) (node (lf 516139) (lf 7896107283534492270646) (lf 516139) (lf 516139)) (node (lf 942147) (lf 8781623034677966864398) (lf 942147) (lf 942147)) (lf 136905775554793)) (node (node (lf 100617059377319) (lf 1135024766928781398) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369576645) (lf 1130494775062216712) (lf 15369576645) (lf 15369576645)) (node (lf 57731139051561) (lf 9076870031144286797860) (lf 57731139051561) (lf 57731139051561)) (lf 3162383))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 138546787123216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630801) (lf 1130538761970434152) (lf 630801) (lf 630801)) (lf 69826438324271)) (node (node (lf 13758734477) (lf 138549404860432) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025317) (lf 9297969755648862617644) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288983) (lf 134149546344456) (lf 6510288983) (lf 6510288983)) (lf 16980549813)) (node (node (lf 1548429) (lf 117653516083264) (lf 1548429) (lf 1548429)) (node (lf 4362575925) (lf 109957605818432) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 107762072190996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1024123)) (node (node (lf 57727112241161) (lf 139651063988320) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035937878814244998) (lf 1130494775330652172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388457) (lf 1507504) (lf 132506789388457) (lf 132506789388457)) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221903) (lf 1080981565829988368) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 9076437670186895654920) (lf 1728595) (lf 1728595)) (lf 1144045712696983726)) (node (node (lf 1543675923) (lf 963864889196724268) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 810743596881182766) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761931) (lf 11812306956) (lf 761931) (lf 761931)) (lf 69826975031351)) (node (node (lf 1351717) (lf 139651063988288) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 963880277863219272) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 972878684648833046) (lf 16443613413) (lf 16443613413)) (lf 1139548161054703804)) (node (node (lf 101716168319113) (lf 963862685005709328) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 1130533258775068692) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176133265261412394) (lf 16510222454) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506487))) (node (node (node (lf 1140924423) (lf 3473791) (lf 1140924423) (lf 1140924423)) (node (lf 1080961229026328744) (lf 783718700582027304) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 118761350267028) (lf 828753600028393480) (lf 118761350267028) (lf 118761350267028)) (lf 7986913395)) (node (node (lf 1220755) (lf 1116988376039227438) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651826838) (lf 7527091336166825705524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 7969732108252646506510) (lf 1826911) (lf 1826911)) (lf 135805189939383)) (node (node (lf 125906229502117) (lf 112163273048140) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 9298276018015710412876) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 891813892295540772) (lf 7986798631) (lf 7986798631)) (lf 3187075)) (node (node (lf 11745468587) (lf 810743593928343568) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258756) (lf 138004279984232) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792233005) (lf 8560262135479863541828) (lf 68726792233005) (lf 68726792233005)) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 918834384642424848) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713499443340) (lf 1130537660042870852) (lf 112713499443340) (lf 112713499443340)) (lf 139104127393965)) (node (node (lf 13624500363) (lf 117653516083216) (lf 13624500363) (lf 13624500363)) (node (lf 11363716799950764785700) (lf 963862685677174824) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116164759) (lf 107761266884616) (lf 135804116164759) (lf 135804116164759)) (lf 136905641320629)) (node (node (lf 5972877333) (lf 100066497658934) (lf 5972877333) (lf 5972877333)) (node (lf 94905178124558540946620442) (lf 918834385984782390) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990885) (lf 828744804740546580) (lf 1990885) (lf 1990885)) (lf 136905775325369)) (node (node (lf 127005875314855) (lf 131948912312387) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 1130512367248523272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487820872) (lf 12349390886) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 109957605818384) (lf 61026049777679) (lf 61026049777679)) (node (lf 925793) (lf 16846258284) (lf 925793) (lf 925793)) (lf 140203907735787)) (node (node (lf 3154255887) (lf 139646432993296) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424759972) (lf 918828887084367916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769417) (lf 792714907673067532) (lf 66526963769417) (lf 66526963769417)) (lf 69827109511283)) (node (node (lf 1826967) (lf 6442999872) (lf 1826967) (lf 1826967)) (node (lf 8389107765) (lf 1135019264605519936) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 7969732112650693017622) (lf 7047258181) (lf 7047258181)) (lf 2089211)) (node (node (lf 1333122667058069512) (lf 1135039058432458864) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 4899528773) (lf 138001058463756) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 972886382975057990) (lf 136905372803273) (lf 136905372803273)) (lf 3457321))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 131948912312336) (lf 131403384938639) (lf 131403384938639)) (node (lf 1990867) (lf 6051207670890045292552) (lf 1990867) (lf 1990867)) (lf 7584211049)) (node (node (lf 10134659219) (lf 107213927219244) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 9150404811357684154414) (lf 105015777091751) (lf 105015777091751)) (node (lf 614427) (lf 7305793435686459179020) (lf 614427) (lf 614427)) (lf 140204444672231)) (node (node (lf 88253503491431971867082756) (lf 963880284506996808) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564855) (lf 1117002666804510792) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 9002983967960930648086) (lf 16443547813) (lf 16443547813)) (lf 14093884496544902529086)) (node (node (lf 128105521160329) (lf 1134999473395925008) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973286921) (lf 96768030105636) (lf 5973286921) (lf 5973286921)) (node (lf 16040943819) (lf 1107994372333289542) (lf 16040943819) (lf 16040943819)) (lf 3350935))) (node (node (node (lf 4899282953) (lf 92369915805712) (lf 4899282953) (lf 4899282953)) (node (lf 1466419) (lf 819747497601056808) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 891809492369981448) (lf 1761367) (lf 1761367)) (lf 16577880275)) (node (node (lf 1482901) (lf 98966985769012) (lf 1482901) (lf 1482901)) (node (lf 136901614297257) (lf 7896107282434980642868) (lf 136901614297257) (lf 136901614297257)) (node (lf 778327) (lf 792724803412082702) (lf 778327) (lf 778327)) (lf 9150697582724241866934)) (node (node (lf 8412490009117514285188) (lf 1135019267223158860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1144031961552781398) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 7969876235535350530084) (lf 15638257863) (lf 15638257863)) (lf 3416479)) (node (node (lf 15772016811) (lf 918829986595848208) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258696) (lf 138005219508342) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016824868412175078228012) (lf 8707836089169320017990) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p31558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d0a7bbc5db09dd3dd60388e7a8943141c257449d894212727b9c7bd0a321f7c41943e980de0fa2234c46909dd128e1bf806f09460ee27b8c5490d2d1e5e42e87969edf0ef40444f6d8076022a7b5c1fd04c13da601f80888fb321c43ec831e9ecf093c19a4f65868a0cd27b1c6790df13d862a785d90cc618927afc52d0ca1202e0a8880a9ebb00ec0434f5b8afa17227acc4e909ca12927abc039010d3d5601c80889e8f0fcc7a34f5385d2046a7a7c37d008a3d3a7a8c2e9060d0ac6184830706be0ac415383349e2f17542fe43e98afe0dfc1f48f169d4f094c7534f1f86ee0b3c78f8f390f771eec3ff4f4f88360e7a7a6c41709dd127624e84ee9e9708ec0644f498db214da42fc3e50b9520b642f882d0a311fde0a881ac8ef71dec3fb4f478aa617327a2c09501913d0e17381ac9e8317643284f3f88fe3cf6164811a9dd307fc19a47f19dd21fc279dc02b14cd3ce60a6857903253ac62c08eb09e6f0ddc0a6857903260ea4164847f0dfd15d61bb857509020ea279ac1d901193cce113821b06693cc673887fc8f77206c3dd4f2f89ca1072796c24f0cd53cae296864e9e531694793cedb1069299e1ba8549071912b6533863114dd12ae25584e309593a260388e889e4b11742544f238cf2157429b4f21859e3c5278fc57509120ea23c7c81b0f1d0bde030808a85eb0bd419482f69e3b154439085cc9e37154439185cc9e2b053478a4f198ede195a78bc49907713c562b680590325210633c87190dfd0ece1bf83b28f4721043d143b783be0fd404642c780d60eda080c16f02020b0e16383230585202e038880a956f0cec19b8339156d3c4e01c8087002202e2755c6e31d5518ae0a7804302f5189e315851d0c4d3c4639b84f5014e3af42fb82151e1f21a43e2c8430f893c362b585a49e1707bc1234f098ac2060a783c6790d753c1633c855d0d753c0e08780e5058a0c12780c35d05dd38a612387391c51058e0a5802f041a058a77fc0ff05811c0604a80b88dfb1bf429387009dfb05440d7c58b035d3bee06481f9012a08da77cc50709493bde16a8ef590ea1f5642b87d49de71bec37c82ed094d1a1622f8684908f1ff442f88469de3054c0fc80229ddf005429b4eed86ee01741d4484b9082212a775c1510b0e14da3c5c6550f153ba642f878c9dcf195441a4ee58a6e1d0433f84ee82cf052c017854102cd3b8e18f87e110e21f62770c14b1cd2059a431c35306d51dfe431877f103e142a42ac8670e221e063c088549dbf0cec3a4438b86ea0e2a76ec7a91db721743fd4ed98296058a3a4c7370e913b5e03080889dab078c0f5819901113b4e39b833f0e9119ee3a0867a9da30dd429f83d3071519ee33d84ee9d9f14fc1eb85a49d9b1adc3a94ecb8a120d9c3b84ec98eaa142a763c391083d3b1639f85050dea1dba761c5bf0ce93b061a98ea09d7f1acc35085369d7b0d042fb874c8eab0dbc054c825104e1fa2047c73d0d521d5a001c73d0ea61d5433c85570a6d00060018001082202a2046c08f000e023275dc06101193ae62ef8406877701bc1dd4eb78e7e1b643b784e30d093ad6437881c8f4b215c3d243bb86fe128c2c483ba9d670d943b94eb182a20b940e681ac9d5f15040b14ead82a2071417281ac9d570d843b64ea98ca2176411b446b88d613ba753c1510b0207240d54ea5851e0cd2751c6b10e5d3a8619d836e9d3f217441a4e9d81be046a74dc3391c351dce39f87729d331174277477b8ef6213274bc7ab106d3a562b08049073d3a4e40d87f68f57217c3d547b38afe3a3a3bec77d0f650946128824b06693a46277832702710ed61bf83b49d1f0dfc1db4e8d8b0a16341314e8986fe3a223a3c7370e8d3a2e39f81af0b0e162c3b94e898b1a0eda743c58b03593a160a881ae9d0707dc13682669d0303f407b80229cff14b435d4e7d86fe0eea73dc37f0b1a0eea73cc1510b1a06ba427c45d08f51e564278794900721c440147a190821e8241fc84f107d39de73b8b850c2e2b4a73bc6130c3e2b3a73ac3471ce71cf43aa4e7190be1fc2405c58d03592016438880a8f071e0c40247c390ca1f0a737ce21103d39b673584929023209c408480d8f022032735c811104e1f5a734c7f710361ec23b6c73f0ed938763f8885f106d20f628c8e1d1079399e346833f0e9539962ec86229cc71f4442b88668ba307dc13145cf8b9e146c2e84e618a4e14b43264e5f8a3614743264e5d8b061bea72dc7390a0618c43ae4e5985f20cbc1354e5782a6055419a4e5583ee08d270dc7390c62386a729c40509dd394639e834b0c3e1d5a3c4c7890fa60b52727c3511c591e6e71a836a8f0b1e143cd4e4d82d20d0c1174e4b854239263f187cf90ca1f3a723c381070613ba722c2a51c75390e34384789c830dfc2c2806f076d38fe2f782149c7b0a1c71dc1f706860cd271cc0ed025138de39b868d06d61d2471ace210fc538ce3c4880b091d38c61a18237046a38be0b4827a9c5b0a0416a4e2b8f52195642e87b48ca7194c29286548fd70dac3c3c7870fd520ae39c85030ec51dde3bb882b0a3138a671287629c4f091c712c8770f97210c3e547c790e21f1a711c45d08f13886432886290df21c44374e1f8a3220d470ec85d1055386e1aa85030ec638661b7837390de21c43f0437186e60c2c1b84e178806107270ac35106e1) (ReplayFast.packedGroup 6 0x3a12664c25f1d1532ee7be8f1e8bbb016c7bd40918d3614da000ccfd08520244214800084430884061c5dd01851e4e2858793103d1e5e09982c280033eb47e180010f2e072c0318fad1976021a52cc4b714b11e5e3cb8d7683ff07fc29b4cc7906e167a65dc03f1cf60fda3cbc00100c639ea1c6c5e10187025c10040c19c3a167a000cd7519fa000421480919f5a0fb46c6400188520002012ce71070d00066b58fad00023f1401280c3012236141f58d8e8123024402a838d07d634f46bb8d67018234940998cc7019a349a060c56d06ea01540a680d7006a33e46638cfb1da21fbc32a8005018206521c6cd8300ca0e32061cf9f0186033466483eb198d00966c6806500490e16032808684ef103c76840c381220e1403080c307d6331c0188fa081870e346c1409181220fac7e340919b060f9c6bf40258856364c73e870b0b1216146cb40019f8a3eb41de800107ea0fb41f9809119da33dc67a8cf31f0e15e40128ce509060ea43fe8e71023e338406181331975030e0188f02804b15e40308f9f1f2e32ec00580250822046c16483890fde19540ca823b1d9a199c13d40919f5a00041f68ccb08520242055c2291e2502467d6800107da0fd46c18fc501223e7c69e811f02663492048cfad00020fb41f98d7d1f8a0ef4663841100620244066805507121fbc3f98d890f2e1e5433380c3015608ec10182769b0f0d8419a4d819c7a0c1a6b3c2c9059e0c1c38f8d8a9a4f024478f803108221fbc3f987970f2a030c055823b040609d267dc409081e3c4c1148d8699f30dd402a814d1f1100060008cfc999710a46b3400180023ef2417c53b0cc2167a000cd6b1f5a0f9c03283bd000233e4679856d0a7e33c44178cbb1e3e39c441b859f0cbe33ec2c28e7c80033eb403283eb1af600041c6c42b1cfa16146c840019b02019479f8065105e0dd402a814d0856364c73e85851a4e332c01a838d019a02440004d819f5a0f9c0328d809f2b14fc7ca4fc787e235f27e2cd7503b235ea7e1c3eb1b19364e2158e7d0b0a364a6c0c42b1cfa16146c04f89812200c47c44fc181f203aa78fc0311e3d3eb667e808d1aea3eb40ec84291aed3efe19082f89f7b10a46c64fbb8afa1c742e64fb983ba02327dbc03f1f6b01940444fb3806a299a7d8c57d0e2e3d8a7c4cf891e3d3cc679883a89f5f20d42cf4d89885610a46c44fad80ca0ed271fc0651c7d3eae21c88a49f5314240a34fa7880a028272cc35d1cb13e9619782f89f471c8423d4fa1885236146638d7d1ace02441ba8f1f029a0154000c7ef0fe600143ca80009f1300143f74f7d9c3a3c8a79bcf230a7e00d441b8e711f053c8e29f85a28f771eec79c4f1f88223b42788c7330cf21cc2781c41107113bce2ac839e9d9b10a42138cfa9d7b20043de81909d5f0954745c5870355399e2c683b89c7f15fc1dc487180ba3cda432c0df1e0521762c58ef290af160c7c441ad838a06b2421c3411e2120ee0a88e8a90671d0c2774831868238fa417c0391f25209e02f8f92904b0f2c7be481b86fa3c8a40cc05d1e3d205e0a58eae90131cdc75e48078e7a3b323a7c7370e9d05860a5816082bf052c0af4165829605921c3c375070d0e261ba8388871f0dd41c74195829a06521d4c377075106460a68190831f05340c7475f8e721d7a3b2c7390ec91d8639c87608ebb1ce43ae47ed8e6e399a3a5c7370e951d3639b874c8ec71ce43b1438d87ae0e32049c7ed0125138641384e08fff209c41247df904e201a3d3c8270f4d1e463ef87908ef3206c3bc47dd90361ffa3dfc8430f7d1e6642187988fa3215c3e845d790ca175a3c9c8650f251dd6432877481bb219406e47d390e21f4a22dc85d08b5001642e80048baf20ec2eb4519906614623edc8310a311e76417851889c320642704793902e138222dc80908b50c7e3ee831e8eeb1f6c18f40dd8f3a0372049c793012500163ba80048ef31de40024f9f80c23d5a79cc05d1e710b1e1bf82c69e13053c78446858e821a120b1c54702c53ae61c08eb89d5b01b4756420182a608023b5c73f0ed51dbe39f876e8ee31cfc3b841ab82a206aa0d4c1510351101e1c084068307053c0c14181829e06020bec14f02f905fe0a7817e834f05440d345e58e8617923a9c73d0ea51d4639e875087730dfc1dc429382aa0a4a0bdc14f02f51d5e39e8756873f0df41cf4e8780da3a1a251c58909453ac60368eb09d4f01a47534ec586c23b12765c73f1d9539e60388e789d2b0df474a4f8780ae01746764f85865e0cac1784ebb87ae3e1a11cc1d91d75064e2b6814d1f0a064a119c233064a08e27cec0651d1d0e3601a838c9f3716147474f958ad23e147904e9f80c63e523dac56b0f6a3a7c7864f4f8ab23d3a7ccc27b1c7609f27cbc061010d38f61ae8e3c9e7f07647ae47fb80c6072c7a147bd8fbe1ef23dac14d06ee1ed43fd81931e7e0ea27cac1c7010d3e4e0ec80869f23021c7c7c00901913b9e77385a29f1b00fc1f882f69f17046c00580869f130df433c8f230c921c0a7c3c0351d9e38741c64f859dce1692743c15105da3a1a16dc15105ce162c0d441ad82a206b40d582db04a13d0e0a88f42871b0dd429f838c9ef70ddc7bd4f8386ea0e327c0c14d03253dfe2c18f40835f01b40a882ed035d3df629e870d1e193dee24183a89ef301ac73e4f438b16)) (q (ReplayFast.packedGroup 6 0x4c4049510584da44127f1c3591fc53b3601b8ecca16307248584fcb80ba3f2a42fc57f10bd3cee1ec8f3a8e9f0d043a741c38aaa070a71bc33b1c6d435e3cd8ed2855b0ab486b4d2580923492733c0711ccd3c260248f08a20f160c37f510586ca192c0cd85d0a2073a547a7822ea203067402f81e4a1ff03f409c50ad850e03fc85650fd832e3c027f1c5011fc543ee36e86e7212d43e628083550d8e414c1b850f786720da287ac4fd0a1543ce07f86b108f143c687685370e820a2c71d50ef83ee1cfc1b286471c763fd61448ff4a1db066c32285d0a1d7191c7654e2f850e0d0c71e8e2f05793ad62858eb50ec13f4e1ae8fd29f8f14247e350e9865e0c8c0b482309feb098c13380951fe9439e195832104e6185c11a50e58c3e39ca871c3650c8e1db27a4c6df1e9143861b385091d961dbc3218f48a1bf0af486ec0f51de13ea61b38fa8a1b700f40e990baa1b3105427742d98aae42a216bc2d9062a0b5a86bc0e11f4133ce0278cf2818314fc79d870d018143567388fbc9d3b018474e50d3898a130c25e8b56a1a315a438385a4a19f0a6c0b250cd899a1cc2865c39108013b9e77381909eb7076c7ad4e698a9a39a2864c54d006e4322734c0371cd14326533829b1afd3bbe00b8eee9cd30e2c7348ed8a18f3a5c40b50c58a7e0e2a116c0430459430e02490ba9ee31dec7b850b18cd21604858422d8ab608b40bf50c18afa3d1a7adc71d1eb542fe334854f0c493a2e334854f1d1542f62c18650a177089481f50b99c563b6285bc53b036e168a85ac72509a1365e0388d96a1671f143f350b18a9e172a857c69b0ea539fe73f8622a15b0bf416042bb808e0aea855c051075142a62ec8eeaa14f0df41bf83fca14b15a438585a4a14705d411750a18d521d4a84fc5250c5142763be851887df0fbc39385cc9dc33b841c541639c56058a84dce8f21330f9c1f281e4900f0d1c40350978c06183c29b509587060dfc25350938ab2155c23a509189e64032847c5070dd20464254508d869a41a4739869b20f5163e2df86e5075619140cd858ea1170d44168908986da421e3ea87e4a10b1d0c2ef84eea107044408b8022a103184c22e84c9072241cc23a8e171d7d41fe22e84aea0fb1174264847685770aec832507b8c1a180429b46a38d461ad429b507989fa3f7475a850aa0ef11742648391084a04cc23b4e2983de02fc71450758f06203a714c35b0c7a38a27eec3591fb941ce2d483ab07ed41c605a8138842f13a427284a88427085c1878212a0db09c4836506f8d5241a2836c19704c941ae0ce82f4a0d30d343a94eb99d7213ba833c339205d41962af8182a0c70d94134c6e10a0a1dba132c26906560992830c6130839417e0cb82f4a0b7191c82d505d9f0a098a82dc3650ee1416631e8246a0af1a341a085ef0e92219c43487d10f8a40d282ac36b20a70dcc3b0505184ce07141354e278c7a389c3b2504f82ae083a826c58b0351412e27987eca09307bc421504788ca03aa822c27f0669410e03481a6a08313b419a503f8ab605fa795c5271e5540f627a874c9fd31c447f48760a07735d46e8817d8ab605f281cc6e30edd40de43a88671fbe134c3a6503582b2084418e829ea06718cc3af50318abe156c3ab4fdd89fa3f72817c1ef04291d3e2fb84f50e9d40b61a68e72a05721bc7ff480989ea2022813c7c30f9e409a814c3150541409e10a831d0541409635e82f8a0471b3416a502183423c0280fc6ed0de6407630886050a6d3ff62808ffca0370d543b04fff8a063ffa80cc811091d405e66482f4a02b18cc3b15013850e0b02808c79b0e95403e0ce82eea01b0dac805ce350e9939ae73582d49deb0b5477a87609cc70cfc731874aa013161c0d450078c8e0d94131806904cd40164378762a0070a3423080eaa0031e1c42d4fff8c621d8a7fec6c70ec13fee0b482be9ff311742534ff7830e0b4a7fac06900453fce2c483b29fe318f43b14e639cc60a827f7c8731c421fb27f6c5031fbd3fae3888fe98f0221d27f3c46709dd3f961d184909fc71b5c3b04fe182160b527efc3591fbb1b243b04fdb85021f6243cc78110cd204640888789fb3157c0be4fd7880e13ba7eac04702f53f4e0cb82609fa315540be4fcf82fa05ec28d800703553f3603783b49c7f0fb471f485f8aa6217a7e5c57903213f260708292999701a4665431f848e1f2c18f4fc786ce1dba7e2c06b1f3533260348cc88f831f643e082149ebf149c7af4fc3808605fa7dec54d19e93eb600381808387070c0c04fa18cfa0a4a7c4c1ab1c7a1fda7c3c0470abe0aec0c04eb981323ae27bec7e306d93dee10083349e9717841004f3f847e33ca69ec1c31a7939ee2a98e7a9e7b0ad40c04f0380de1eca766c54d07153af620185e49d1715fc2e541ad80e206b23c5c573009e033c11f80810f16064273dc3e5073d365e2c681aa9b27086419a4d919f1e02226c6c47f09a1362e1c58e1d0b453626143835d05e5361601e808a9b0715540bf4d7f8ff21df40b24d7d9d7a0ea26bbc54d1db239a47c14d679e4e0ea269ec5810aaa1fdc0d581811c7a05fa693c561030134962b0817e99fb088c0bf4cfb807a05ea67cc03d010d33de12b80c899eb00dc7c14cf38ada06dc0c84ce58caa339479c80191e7933962bc805d0caa3d2c0c84ce18c2e19ba665c25f0b0e) (ReplayFast.packedGroup 6 0x1f8c3f387c70f861e646ee8ab51c2e07bc5828391084a028c10780bf02ae034c120807500f6061453c85c303cd377621b914e8387191c0e18ab51c2e2c148a98a7906e21f9c3cc8391084a028c05a807b01a610ac2148c91070a37720e1c64706ca07dc13785d10692395411880b3038619ba88bc0a3083d44462fb91169d7b07ec75e5101899e408e1c8847d08ea13a409984229c57133c8884077961e2bf419d8831204601dc2f3914d1c562b5c1a98ec10fc21f8c3e38e210e9a13d45828617225a2ad2715c5e715fa0cec484890d0c8e0d941b887e30f8638843a684f5160a185c55a8309060a170c138819720da098c0f6832503fa085410880a302ae04e48808e8083830d443cd4077961e453457e833b03822ad470b8371160a1f843f187e70f8e1f0c3cc8391084a028c184830503620b248a98ad706a607bc83380bf041e17d4120824701a615cc03c807702ca38ac7c051538c8e45462e182710cdd07060e0914f960a0b8e1c880b70849070657e833b03822b5c76087e31c422424486873f09ea1d2c343834906120c147e385c30de61bb416e82e3066a07ec29b816d072e158a0e0c64704de07dc1b28263200e07047a1910f8a123aca0e0c1f704de07041a48230a0472bf419d8909121a45342df9023221e0db47e385e70fc61b6436f8e21212e1d3427a8b04a29b110c585514b869202dc11a51498dc63f1a887cafd2046443c1b48ab50fc21f1c8758ad7225b07bc884d1091d95443e57e902306d21f843e387d31f8e1b84371910f1611446e3168ecaa21f41dc56b8af91f8e1af4181810b04e60b54336831d221318b48a250778c8e09bc336502386a643ac56b483190622c4270bc33b1012210c43683170fd5217e1af833490632e345a6885f1716385c2f38831170e408c817c7e306e1408e2f38b4d067626dc4d987c31c421d243a6868709ea2dd430b8391068a03fc09c8ad508f6028c05880b508c2117c10a90670046425c0f68af3018e19140d2836304d520c65a6833b10620dc43f187c31c4240f43a48b750d0e0d1407f914102720b0c56a80a3223520c65a6833b136e26cc1b887e10fc61f4c3e18e21221240f45ba8391068a03fc8a0813920fa11ec56a80a3016202d45bf84e308c2084c418902f0046055c18b831d15e6031c1628363050e051c59981032045385e5a6833b225a41dc1b887e31c420d1407f8139221e16d42e185a91b6e385c1618cfd808633f270bc9b71366385a887cb8b06e21f8c71080ff068a443c16082871bce37bc383870d1be2378c26486fca21f1a1c19d874b09ea1ae43528b75221e4504579866b15aa0d4c0f78ec10c5a1f843e39145817e091a83bd12d169a0cec4db89b306e21f8c3f38e210f7e41dc2c885b50b8616a48a28e178d0e1a943a5853709ea2dd41c88e16a28b0d1407f8aab060e01ec14381bf02ae0b1283bcb4d171644b41b887e31c4203fc3f28781228a2b544048b7520ee0e4433a841d16fe13a423b847b09621a1c35c86a50e22443c366827505f62cca8a2c343169a0cec1b887e31c42450407f8b75027213d43a58687228a451e1a1816904e643a4162514586860c1c14382c5044619d2896d145228e44b45c35147970e37a42f6914116e945165c38b4d06760dc43f18e21221240f45ba839101fe11ec8a1c4e9083945061a180ff227302dc09c503d8bda40f2884c68705720acc3a5874909ea17bc09c8b75016e2b5242fcb8d10be442489c513f899e03fc888513d83fa3f4a89dc0bb018a031c0698023014603ec09c51398d6216fc89b51338c5a090a893c3930ac544461c8847ca2132d3417e8b3306a24444884485f971a217c89386b1226636dc13e85c5226f133c3995135868a42b2899cdb7044a44c607f82c2a25f14dc88c81a305e1449e5c386b1224e44b656a912b8bde37a2894c1710a6d449e1a18b87182637a46db85ed16ea02dc09c912704f63cfc0b4832f046d449e1a1836303ee38ec1558236a24b21b4891c78706e1442e2f78dd090bf2d3418082fd15562ccc03d83710d621f943d287e10fa60d44267912116fe042c0958125221603b435e848108fa1ca442f83f3194d448622e90f2a23f08cc11b81f704f5447603d812aa237055c10951198dba1b9c29b5117814e085288ac1330579443e4db89b321da19aa884c5bf169a0cec18082fd15562ccc03d835106d21f943d2812b02162dfc26691090d621ca436d86e5221d44262668b4d06760bf4599835106d21f843e987c7060216fc35887290d7a1b6c3729108a22705a40f55111896216fc5a6833b0d621ccc394830105fa0da435e8aab16661f843f2807b0f8e1f4c3d2910b16fe1b6c3729109221f26dc4d9909722214426555910915e6061c169831d017e0902884c5bf136e26cc884910f0a6d44361a1910ca21f16fc8879111886e2dd2887c39307ee109420083ad1ead4436137817703ee08c2885caab0962042c16a82d7024a09fc0c380ed08f22bcc23e84eb06c60e641cb8e3b02fe0d1416251098c8219aa876c6410c8a14da060c3e3018142de2b690b6a1230cec84841ad8b1a06b265dc3d3197542b635890aca02b0d6c80a50d184de43b2867c53d21a13fee2a590ce9c53140c71443ef8aa60fba79fc3431ff535de0278f3e8e7700dc6bb445b86f6116a2ebc73b0bad037609780dc8127))) (q (q (ReplayFast.packedGroup 6 0x2b1c07f9067068a46ee0518138a37308b416251b78d0e0b128dac7a5025537763798ddca36707f401151b18332031c13251af88ae123a8d6c41b080146ae8838007007e39f41ff519984c6464c1335195906201dc0e1881b232a43ac8cc51a98806101410051a787220fea154ce5705520cd28ccc2750b8614241b38ecb0e7e18fc3219198a34b07f413551a386ca1cfc37986ed03fd4686022840083ff395c0ff8334a33f09fc19782d3030a09aa8cac83100ee070c40d91972329467619a919b871a080404f842085530aa4152828b224e14da8ccc3451cae03fc09c8e47071a0cd4152828b072e14da8cbc5c30ce9360e0218d82a32b4654761830690cb0d4c432519585fa45628c9c0690fed462653a8e171529460e69282c49c8b10dc59c481b9c8a206c7a8c6651d9521961a88adc9037206c7654841803a032240dd1830c86191c33183430e7e0d9c7e38e5723123ea41748f51077606bc0b481e50106206c1fb849b1082219408d481b85d218141be881b203a2194375811aa3130d9c7e386430c8e198c308918919960c1c0b481e50106032404d80951c9946461458334a307190c33183430e7e0d9c7e38e570db21c7c80e918186fa0dfc1fb4e45a30239148c14397872e1ae42b1518f8a3e146c37f518b8b120d0c72b8335046e0a2c14480b3015e1bfc1d680229c8b3b2c1398e450cce190c1a1873f0a120d9c7e38d931ea2051c77d917d00d60c1c1fd83972311460e7229181230619bc2da85c30b52462a8c6c3351cae07ec29b518b8a120d9c3b98f51028e0c1c8c4c3430e7e0a1c376833503f207ec77780c8a30f02fc479518580f62a9a8c1ce450c8618fc39f850906ce3f1c33a85b50b8645547a881f9028e032477786ed060d39161a1873f06ca09bc0fb8e45046146062df86750b7e41dc18083430e7e0d9c7e38d930e3e45fc7d483bb07fe0fdc01f8f96a2ff3bec8be806b07fd45f602f8efa9b270d0c1528d92a2f7006408d51798cfe14da0e1c1c3229d45de0c38d9aa2eb2d1c2268b38a29f110c5a3510788020fdc0328e7c9eff018c0d34d8180be3ea20e1c33b0386179c8a78d810c4e0dc43f18e210e921a1c8ac82fb072203fc83e847b08be3f1c8838eca9b03179c19d83710fc638843a4874d0d0e13d46c082fb02d20d0c8a0897312ee03fc1628fc71d960a2c2c185d90dfe14dc2ac907c9b0336047e38f7f1d95437607d90dc9b031cfc6c051718e7e0d948b882a7868604e41538e3aa2e3110c2a3514f8bce0cec1b887e31c421d24343914f227e189a8a7c5e706760c041b887e31c421d3427a873f068645c413d914f0a120d9c7e38ecb1c8e395c38e85d91b9a3d242ad861d1aea06d454a517188860d0c8b4c73f06ca459e71d82a7027210dc2a3c0b716dd070e19d81c30a8e0dc43f18e2122ce0bec8b8827922d145ce1c8841ca2e3459c17d854706e21f8c710833b0e7e0d948b481d903b614247e38ecb049e095c0a3834522df0eec2c1833505161bfc24d83fea2d337447e38ecb0b0645bc81e85ef22d22b1a8b7d14d22d30e4407f907d0dfe210422f847aa2cf151c8acd1590e7e0c1c1438361068a14247e38ecb066a3d442f0814722c7026c100515986ca1cfc1838287068a14247e38ecb066a3d448ac454786760ef41a183710fc21f8c3e98e2122c6459c17d81690a8e45a48b5916d816e08dc0fd8fc7217a3b2a8b5c33b207a1cfc4b98977163e0d4428483671f8e3b2c2c187b18d7a0d0c07f81390f623cca8b4c33b15da0d4c2848fc71d96160c8b4914116dd45a635e8b2d134226741a184f50e961a1c07f8139058a1ec605780b304fe0a2c14482d50dfe008c08183ad09923fe22a3c16903620d0c10190e91ba208cc1188d750266054c0fd85471f8e3b2c16281610b061a1c40d87b10e9636f474984f5070d45962c19164a2cf0d0c39f8307050e0d847e38ecb066a1bcc8b2c1fb0ca1458e39f836503ee38f48aa826d060d45561a18231190b0a9419a41c386760c0417e81c304fa0dc43f18e2122aa321413e8aa5165a2bb40c3914ea2c314243b5515586760c0413e83710fc638848aa8301190b32147e38719227d321681e8ac7152a17bc03d8c8522bf3c4c8aec34522b703fc09c5155860209f41b887e50f4a1f9c3cc82fd165a0d148aa515984ba051a8aacaa500f6455409c80ed1f8e0494370915782162de28aac365154a01ec05180d3017610a42848fc7028e0eec7cf8c7ea29b10dc5b741c386020bf419d83710fc638840e1827b229a0d0c05b8139056a08ca8a7cd9b05b63f1a8a6c3710fce1efc3f087c7068645345b78a95163e2ba403d8351030e06f40dd8157046207b432f8242a29b0dc43f387bf0fc638841a1833b09ea40f43a58aa5165a2bb4343807b030e06ec0ab823304620cbc09982c483871cfc1b2914d0386453a8a9c64b0a6d453e2218b6ea29b40f439f8365086e2dbc0e1c1f7068602dc71d82a5046d01de4188b0f15fa1cdc19d80770386179c8a6914f156a385c58290eb15ae0d4c76081ef0fc21f8c3f287c70f8638843d290670e9a1d2405184db0d0e3b1c1c887d909d209fc23a847b0962132407680bf161204a41208103021606141b382ef15f1453e2f3833b0c2e2c1427a912da24a1d326eec6ed0a6d070e57e8b0f106201dc19d914d03862b5c1a98ec10fc2) (ReplayFast.packedGroup 6 0xd0c0bb86af057d407e1a182730ed305a43b450078d7a3f1a3b4c2bd058643a434387688ecf1f4c3e381870ecd3d962e0827302d2078a420c2891c751e5e0638f6480ef0e5c1c9807710621e5c42090eb15822b948248b3906c20a1c39f90070c7e190c1a283352336183c8df500795822b948248b3906c20a1c49e89410e7e458437986ed212e0d1419a91a922e521061cb883100ee0e4c3cb90eb10812f3607d907090832b04572904916722c541ab81ef06ce0d0439b873f017e0d144208ecb0c5a18fc12387c9179a341c3ba866504fe4672420cac115ca0d9c2848b15027602fc803835703de0d0439b8ecb0c5a332c12387c910822fbc6a48d991e8b0b2c3ba48418c8618fc2e18ae51582412459c8665237e2104893855d03ce10940418f44a00f2b9458a8a8304ea061c68390431b311e5e3cb82870e7e0d841a1833503f624f44a08fc7203e477a3cbd0070f2e0d9c28485c304e6476a3cbcb1515ca02fc1b3850906862a0c0c3807b1d96332c6808d9918ee19948be805f02ea021a3b3cff7063a09022acc0b300450e5e4188077072615643b391070f2e0e5c76551cb89ea11e48c3c6870e9545fe07f849f872241f21cbc34506ce142439f863f072e0cd410080110032026c04f8147023613bc24f8fc6872f0a2c1b385090c8618fc39f8fc722fe16d44208db70cca0e5a8bfc3451cae473433f85371c2e25da420c17104ea36da3cbc79710823b2c32183670e7e0d0c19a81fb1cae14247e3917f0cf21ae48e5517f86860afc10c8db6a22b0d0c10e911490833b2c321863f05160cbc1b3873f0686395c7e386ff1082478c7778537003a461c0648d109083190c31f828b06ce1cfc1a18e570a1202cc0578eb91c8e420c24a8537203a3ea42da817722fd1e5e1b3873f0686395c28488571d9618fc321879723ba1abc870802110811e5e1b388570e7e0d0c72b832f0512210435781770f2e478a420cfc70dc23b2c321863f06ce1424777884123cb046c0a351e3868618440bb823690833b2c321863f21c23bbc4204eb9816e3ae2883d1071d9547860648fa8a20f478428486430c7e0d84143873f068a395c19a838d0402007404d809f028e04648f18fc71bba16d46db827502e2441c2ae91c2a3c711a409c51e18a12190c31f8361050e0cec39f83431cae3f1c37691dd0d0e44941b0873f0686395c284863f0e92179c72391df9bba16d40bb8396a33f03d407d8022a2db0d14144913b233d45ae3438710a00f09bc32391610a120d9439f834303ee38ec2e88e57200e0a2c2c58f8921d2391c80e5137804603ec0bc82bca2630e442124eff9a4a11f23d8c3451dfd1da62f387488ecf156487588308ab30e4c03b88310ab244dc7658fc723be475c6db873f0ed21d9c2c187b104f605a48b58687226145ae13d816906860cec432836f0fc638843a485e722da0cec432836f0fc638843f087d322d51ec619d886506de1f843e9899d13422cb46db87b104f1477e7e387690e7e475c143834322ca0cd28eec343057e05dc8e5483b835e20ec0348fa8a3b705a40f181eb010620ea89bc0770726156489b4ccb999620ec0368146a3b3042c09451d784f236da8eac24723a71f2c3f390f6a26f44dc2e2827b1b6d47260c38d98a26f1ac489b45598ab23b2c41851c5865e0c940ff51c3865e0c9415f4f65818a008a729c0c7033209aa2acc83100ee0e4c2ac83650c9647148e18fc70ece472428f85210a463d948e986ff23aa156c2a78db704fa095c12a81e7010a1cfc72951d59b6e09f40b885bd224d474e14383650e7e474a7b2c5230a42147c3b3864b06ca1cfc2af85511b6e09f412b8255049e079c0428f650dfe394e0a39083093e394a7b2c73f050e3d928e4c6490c960d9439f91c90516474e6db824f1ec9470e41880770726470a7b8cf711f65474615f82c1008e05fa8e7c35106dd473646d88df0a6d470e3248559239a188c2ab855b0a9e1ccc16191c3099a1b8c6db827d04ae09540f38e9d1f5147361b28857238a19243258559239216e4357912702e209f46db51c98e7e14248e491cb9c8e14da8e4c3451cad471e4ce89a10a6d47162ac84431d6d46562f78ac69d6f2dbc70b8ace90af0a2c34f8eb68ab31564765481b8512008a2acc55906ca1cfc40d861d03ee0d0c05b8e3b046e0aac09c481b8c92192c1b2873f0a12391c8e045598c920d948ca826d04ae206c31082250aae15642a782c301f614247e3814707763e5c1fd481b903607dc1a18857238a05dc2a88797046d4716324864b06ca1cfc8e04857a32a095c1368856a3871abc39551c1868638ec72b828b0a6d215e1b285091f8e051c1b2873f1c760a2414583bb0686395c71e86490c9607dc8e0852102ee08dc0998f9f016602bc16183fb2106215a8e0ceef0a6e046c1be849b07ed4656324864b03ee0d0c1b2873f232a18842ab8177058604cc117519583ee0d0c118814f02ee38ec1458537103726842268976872701dc41881c3103646548758ecb15ca2b041b386430c7e412459c89410e7e46fc30785b5072619d42128275071a074415482b3224d46fe39f91bea37b02ec0695195906201dc0e1881b232a43ac8de8ecb0c1e180c39f8643237f14241b38fc70cff0d1472b8e470a6e0a2c33f8335235213ba8ded0eb0bce0cec1b887e30f8638843a684f515d2)) (q (ReplayFast.packedGroup 6 0xdb43f087e310de3884415c74d09a613d43b08b1f0d922dc22d3c21904de0a9433181f71c9a02cc05b834302d208c414a8397220620ac1a8833b0f36169a415c26f1246247c8778b328b4f0d0c11885e70b4d1a4e1a182310bce0cec1b887e31c42169e3a480ff0d0e11ec23e845d09a1143e17e9202854b0864137850f054a38f417e8bf2854b0864287833b06e21f843f187e710de38843cc87bf0d260d542d3807b0d6209bc0fb83631056055c0ba82a5037631f40c28087018e0982415c26f03ee0d0c1178231014602dc2f3861101fe034c3a682c5017613d4145826104ce25dc85442a586c607dc1a18157056a0a940dd8e3b030a2e641308139018e3d5a2d3ca7f1fc62a7c41583630b4e01f490e8a8890af02cc117482b8c5a20aa2d3c26f03ee099c8cc80bb0b4e034c7d78ce115291a4e10c826f21d60a541cb92090bf70234643450f84de08f611e8c031c7908f61838db6843319641018295047a26bc42b8219036205a413983010b823d940f580630e0a35b46d6854102c21eb43d787ab107e212c41b85a10a1e14442b285690ace17ec3498e851b6a36c46d78db30dba0b6290dc103028d059e2a080bf087a034c2cf8e9702cd478e31e921a843308f442b8af106a60dc43f0886f0432478c5c652318dd2489608c82f2a3c73fc45784219955201ec8f182fd0431478e3e38af123d23b2c316921a90af08f45c48af106a61964101829506e21f843f2886f0f4a215c0d8816904e6478c6db82fb16621b243af923300fa48c40e69224a46718b464381df0ce5478e1398b8d23c60bec6db51e384e605a44d789ab06860d9c284883b2462478c25884bd098a2df45b080ff22b6117483e80af0166426484184a6a46301d403e81e50b862d8242bc23d15e20dc43f0886f06a63fc411e8aa900f62e241b887e50f4a0d0c8f88b8d10ae0d848f184bd16fa141437a845d22b63ae43b951e3868604b4076913918ff10dc5b94857971a47a418391f31b3d08f663f835510ae09cc0b481b106761964101829523c608f41b683bd0b861f8443792259aea37342a081610f5620dc2d185690ace1d7a8fece4d065e0af263fc85718fe478e17d834302d20a1c8e5c0ff05793d1605b91fc98ff0a541cb823d90ae219419d836d0fc638843f287a50fce1e6413987370686450407f915b203e028c0598c7f09ea2ba45a7807d01a6321c60081cb03be02246cd8dcd00c208f49128f451aa542b6869812a98ff1d343a585e70d0e451a42bc34318fe42b48f1885718fe0a1c8e5808d06be0d0c03d9230a3970cec1aa836f0fc638849178aef21f22bac8a080ff08ba13248e58ae8a4632ec46438f3322b548be19d922d86aa477a10cc2870686325c6098db706be0cd410c82bd01f63a7c7cb82eea3c70dc43f18e21052a0e5c63f843d050e0cec1a18b630e7e0d8419a914101fe04e45a7821d09ea461c162485798fe0cec53b835310ae477e1b791bd8fc221bc7f848579196233c1438343052a0e5c5558a890e7e0d8419a81fb237a0bf475581770c86215c29b51bd80fa0cec5538369098a1f9c3f28ea38f321e9409580ff020604e47d480a3237931fe19d834310ca0da43f087e510de1e9463f8ea3060e477c03d922d1fe22b745738fe315d6448409680ed2272478a890c4b1224148b67f88add1fc62bac90ec4cd22413ebe27a84130e9906f60de81bb0a823eba90bc6d10daa3ebe3bb8faea3bf21941b487e110de477a751cc7f10ca0cec1b487e110de485c03d921d1d4648ae0468c96a44b2c641ee8447025a489458f4ea38b7e3fc456e8fe315d6133475192298d7a47ea90ec86506760da43f18e210fc221bc64b808d1fe22b745778fe31fbe2bac269874b01fe390e22e84c91c85485e432833b06d21f844378c7f23bf3fc453b4c83a09a39e40d3806d095531fe14a8397011a219419d83690fc2485c9138307243a488403d83670a121dc43b786430d7a1c7438f86e1190632041d991df18fe0f2c5735227811a31f4911c07b00fa2a2290bc295072e023490b921d00f6488a912c0ed2271477e21e80bf23bd488e6c99221887a2d8a6c9c73f06ce47cc7658d9318f6199c90fcc73036a32ba90ec43d1511486e05f8248a42f0a541cb808d242e486603d8c96a42f2a2490ac07d192d480e14381771c7a1d04901466386ba07dc1a1816905f6065c11885d10cc6078a909c10b0dae0b5a908c03b0579483e905811aa41b14241b3883aa4170a2406f82bca3d347a45985209906201f45b1520786761d2a902c6f50ee51aae3559068a0671b248195203850e38f41ae8743225d480670d8b84a3ff032c64b51fd82d209cc11951fb8a061d82759c64b1d6547ae3e38ecb0c5a47aa870c6af02e20b0a833cecb0c7e43827bed06706721f0c7be51f9866a055c0f6820ea3ef391c00151f588862e120b7c16f0579332e1b2864b04c6162c8b0483b9076332c8b051f386ce1424804883b22c147c639f873d171947be3098e72a3db2b4c8e991eb95e22b4c0f79144a3d32aa40c38af0a3cf386c5964ff18a063fc28f1c44715d1477e4328b1915ce1d9c54451dd89a61d828edc5c50e6546fe3f383689feb0ca41978ff4a33b055440d519b84de45f60fb83650c8e438c8cc858b0ba11da61a1826d0ed1449e552903d1529441e70d8aa4a1d31d0c0fd833482ef) (ReplayFast.packedGroup 6 0x2b9480491f31efe324431e8b4c99ef00bc49e894119ee0a1c1778e2f822a36ce08783431aca3bc40118335015e13b409d80a09acb0d0c0ba80fb057933de01780ad15ca2a0c03d8b1502be33dc680c05f1f2133de5418c77962a174e0c380bf1a01057e0c38c76815b02b40e381c9005e09cc5a38ae5128205a40d8834302be2d3431985d3050e06740cf82bd21d2193c62190dd0669174e5a38ae5169a18cc49f893b0686080c14a8b151cf21e5467b87310ba601f459b84cd16861b5c0858d6500da483a2e9ccaf196a31cc6538cb90a82161c327856b0da205842e9909c99ef2b941ad81850d7a21c63af88770f96478a3cacb15168e2b945a6863316921b246f68df10b0e21c20afc93d128209cc39f920d050e1e547178f3f16923b145a18471097a378a056c02f127a25040b4834302be0a1c3ca82ef1e7e0a9415e8b49021e04645a18471097a30b4056833482bf09cc0af8759005e2d1c57286330ca637b20afc15f19ed1e6e059879a99ef00bc5a68ae516923f1c3708b43162a05a40858cf703ce36cc2e28d6380fa2cda67bc16903620d0c101829503ba33dc6a3d20b1a8533de6a3818d19ed350e030811a99ef3b2c7d48d631a86017c2a081610f5620dc2d283bd0112002467b4db383ce171438d8b37097632b20afc02f15ca2c541398b470e0a057c3ac86c90c6637c46f6858310e33cac37d415f84e600bc5a68fc71d9645946d9802f169a1cfc1a18fc71d96459419a828b02d201d40f385830e0a24f44a081b104060a5403e8079166e367c6bd815f0b7a1ea429b86551db61764438918b1bc136ce0178b4d1d963f1c2c18273168e24f44a08169192e07746f38599166e020c042879b1e8238c26d8c02f16951ebe3d7808699c301847c54baf8016046a4d4c1a304c520ee13382610b0e20ae03187f68f5f3d5c85147ad8a1e190432290ed0e8247023cdc343026602bc40d82bc8ab3393405785588f2b0a1c79f834302ee1a7c15347698a1e1814878469383d6078c0318efc8b8f028c8ad452f89621ac439942a7a1d214dc88c819f05e10a9608a900e837b114c2d2402f837a00bc8fa423d889a2dca017c02f03ee0cec1a182a706aa14bc1b687e10fc621bc710823d02d209b418082fb046208642f3882a847b0a9c19d852f037a00bc11e82fd1c360d5419d836d0fc221bc1a18aa5165a01ec7f18b790a0e0d8c15285c718050a961b1834322cd08f60de82a706aa0cec297836d0fc638840178343060e08f41ae8e3d09ce0a9403d85c79762456c0598f9f104e051a297c2a706aa00bc19d852f0f3603fc3b4452f8a5e0cec1538355037a0dbc3f0886f005e304c71e8e1b154a2cb403d8fe3192e2de42d3d21d011914be19d82a7037a00bc1a18c131c7a0d8c71d8e571c3614ba152c33b054914be1b1833b06aa0dbc3f387990fc21f4c43789a1154a2e0c596807b0d921d7c316916c854f00bc0fb8343052a0e5c29782a702d209b418082310432440c34942a78a5e0a541cb802f067606f404683710fc638842d3903d054a01ec2e38b75176202dc1b182a68b8f40f48b845a7868645a45c3452f852a0e5c01781f7037a0d0c2d3816904da08c472680b701663b542a786210a5e14c429285d90b8e3fd43588f3e8b4f44940de8295072e023419d92190549036603d8187190e3dfc6cd402f805e06f419d8e1b245e2bb2056c0fb1de100be1a185a702d200bc14382fb239500be432833b06d21f8c2d3816903620a541cb87370686080c0178db7060230046ba914101fe456c69880b30066057c3d787a101e603643ba81ed0d263bcc118402f90ca06f419d83690fc638842d3816903620a541cb80ad0602076c0ec81c5135206f419d83690fc638843f387990fc20a541cb8343040636c46578bb1175e31cc63d8541020e15b40b087a90f5a19543ca8db3005d02b643281bd06760da43f287a50fc638842d38169052a0e5c1a180ad1eca338403a920900fa1cfc5ae896112ca40f42848367169e20ec19a80b703ce0a2c71885bb0b5e182c29b4ce182d233827b2c3431b67086c8ad4ce18d62325c16181dd01da33843994db1965a40f48a08b1e9b5f03b4670c4b1025902b643281bd06760da43f18e21052a0e5c05689a980fa2d7481e9141169d02b60de886506760da43f18e210b4e05a46bd8c13181e1f9c3cc87e103620a541cb83430406325c0ee81c71bce367c2a0856d02c21ea43d686550f2a02b4083802f065e44548ad4107970e2e2c2cc8b62805f1f4c39b8fc706ce1af419a827f005e1f62056cb2d16321664597402f85aa040c0838fa9032202ec0f980d3005e3ebc056466380fa321a2d3c1bd06e21f8c7108295072e023413d833b054a01ec64342a5a282449a10cc343227202dc15a822e837b0d0c10c81f704de0a944d589af0a1e06f40b482310c0a0d8c878450f8c2244320dec2a51552169c1aa89af1356086413781f706e21f843f3886f0f7e08f438281bd0a1e2cc20dec07b135a26a432c83630a061d843b186d10daa18b431a8263030a10f40de45a7854a26bc4d5821904de07dc5c685a71c9a02cc87745a784320a948f88e3d04de45f45c642a5843209bc0fb829506760a940b48e4d0166169c18085c11daa0e5c1aa879b01fe407a2d3c21903ee09bc1a182a502d208c42f38e4d016e198c19d85a706aa)))) (q (q (q (ReplayFast.packedGroup 6 0x43842dd80ed024d38f607f8c769c7718b43394e238a06389a6d8c0a70bee084a6a2c07b155133fe8d4833499ef184c3ab4ced86aa0dba665c07b025932f64378cb586b63fc2648c1ef041d31de2658e2298ab017c0434c539ffa1d8457586bd24491f5e28381468f5f01ec09247ad8cce1cca3d3c35b017e4162093c1e700ea049a3a7c3410e9e3c3c88847958a0e04640a347698c861db23a3c4eb08ed18ce2848e4685bf185481642db8a0e262a10cc1a504d5063602f806304c105de39e8fc71d9614242c191f682eb321c6cd81b31ae902b61a1817510ad00be40380ad06c602b41b380ad06560ca46d8802f169a06340c2817705be2c5416d8169038a0c040e58b490d920d0c11885e7045e08640998b39058a13d4343874710c2219c3e9878103560b5a16dcb4d15ca2a0c80490431efe01ec62a4177831a00bc056832b06520d0c16d8169057a05dc1af81330f2a09cc726417786860ca40b482bd1e7e2d345728941065605dc34f81331c9a08dc13990a9168e15663198dec85b7063401780ad05b6365c54183291daa01ec1af814120123244629842d19150b6e017818d150632d4676418d831a00bc5a68ae5015a0d3c1948db106860b6c1af8b150ab205a413981d906022d1c5a486c9206621cc43a8e210faa1e04807830d05aa06ac387c0ff058906ae34382b903561c422acc02f015a0d7c58a8ae5069e2a0c0c385588cc71b5c08592131a8a1f5c38c87a7058a03b4092455999ee2d3216dc2db02d202b41a1832923950b6e0178ae5015a2a0c1af814118ed06360178b4d15ca02b41a7832b065236c41a1835f02822c540c682db02d20c047268231169204cc10c85e70d920b1459c868709ea1d1c430886710de1e04819870f168e16447c542db95ca2a0c0c38cfe831b00bc0568141197a2b92056c02f015a332c3d7818d128224f439f82db1c7606642ac418d9f121ebc665802f015a07dc33182fb034206345418ef31c79198e7c487af199600bc49e8941015a07dc33185870ed21eb43264663805e02b43d781f7199624f44a08443168e198c8cc85810ce5319e36b810b18cd3e263d78db69a07139c0a34ccb805e250449e80ad0f5e17443d6914e8f5f00bc056826f229d1da63a185d922a9198e0fb834302d21da4118430f965e1b1c59442db83ee1cfc6658e3d1f12464c0368fa8831b0d0c3d74167850e0bba056c02f015a059c0c68ae505b60c0417d8b49162a48345a686c9061e198c03481470a0e02fc68146639dfa375a187c1af1bad06360178ae5015a06340d8807b190e0c3c05f8d1a861f0d0c7ab915a831b00bc5728167015a36c414a8a8306020bec58a818d061e0e4c5a68b371b02198a187cb4902d20c3c5a38f911692018402f8083028e2cdc28384c5017e134468c418d805e059c57280ad1b620a540c68393166e01f464383431b25063654182fb162a0c045a48169061e2d1c0c68f9183ca170c7c7c663166d063654182fb162a05a40ef818c9f173fc44398e210e8e38be2f386749b67117423b418d8686080c14a8d9b1b9a35d40c6854102c21eac41b85a3077a364e044803922b536060308d808ab30cbc14485589a37321c02f8d0a8f3701ec0c3879b00be33fe05f8cfe99d3321c438cd31023a354a3cdc18718e906ae090811f18b9059e056802f0686250449e8ce9035605a40b38287033a0af407d879a82cf00bc5728b1506ae02b467481ab02d206149068167169a07ac2c08e8500d201b40a3850716861b5c4384d038dfa346a0d5cd03050e2b940c281ab00d201b47d482f3169a1af41ad887083570a1c49e89410356162c6d982f29a072b948218cbc99d300bc6748b15050e0bbc49e89411c5d33a60178ae5015a340c0b481e102cf059c017893d12821e6c02f808300ca01840a38b370a0e2d0c05f83a3021633a23cdc16906861e6a681c02f15ca02b48e48a82997b02fc683479b8f36393419790de98a331440688cbc989331440668c48996b018c65a4ced80f631f265ac3431eba3d5c0438175057a1666197822e82cf05a41a1803b007247f2056c02f015a059c0e282db85b62b942cc8fc7169916660c28f9082cf02b4017816705f62b9413d8a8300f6166467686671d962d3431e8cb499db3e3c01782fb150601ec43bd21f18f516661a18167015a00bc17d827b1b620a5404680770b321e1614382f90dab3e7c8ad459995ca0d6c14383430d7a0ba443b814709ce13dc05f833503da389a0b3c0ad0b320c1c2cc8ff5005e02b40b3807b15ca2c540c3827b1b263e2c5a64167815a3e3c2cc8ff5005e01ec3828ae5162a061c1ab827b0cb236c41018295011a01dc2df8877017e478c4388d0319da1f3436a878502cd3e3e1a18223056a04e243bc05f1f1e209a2ccc0ad1b6200bc14a827303b607641808ae5162a2d1c5a4830f07262cdc03e8599195d0c3e1ab8633206621cc43b8e210f96403c1879144a01f40f48a08b389feb00bc5414faf866a13b40504f9186b633da7c5c35719ed3d962be86fa9e570d6c7fe4ef380f62ec2718cf411df5389664b8d5900fa042c0908a89153e13346f148718c7a21c267bd1e31c4a3fc2056c02f015a2a0c572893d12820d0c03d8cf71c620a1c8748ed51de60bcc2c581ab00d23ea45a6865718ab18f405f8c549de70a1c7174ed586863a7c0ba92109c63) (ReplayFast.packedGroup 6 0x2e3270fc29501b236dc2fd83070362321c0e581d71aea077c6e6854106c60d146018e57005e44ec761910706e21f843f3886f0f32387c083c831020d387e70b83411c36387a89dc5fb1b6e0c1c64381df1b9a075c6ba8541039603641b183451806395c0d8802f052a1964761910706e2385c3f087e710de1e647128e1f9b3615b40a680d906c60d1472b83551c3e248c58f8503179a1d8c3e0862d04c9387e1aa85031fbe1d843b189a50b421b4431a8e1ea20f0d1406c8941162a2d342e3843722b62ce401c90958162420c8b84ec395822aec56a8ad1067638ee1aa850306da0dcc7ef47c1868a02ec3cb80d301ea46ea3d7c363068a141c84a84a9028e119489d45fb805e36dc18082950bf629d46a28f4b0682364c1aa90f70fc221bc3d7807b220d1ebe91185bf1c7517ee06c85fb0f5e43ac8fa47af9b6e00bc2fd8ad316622d2c1a890f70fca1e943f187c30fc21f4c19c8b8d24020c0455483450f82040c09587af096203b421e843716c22dcc2df8bcd1d8604e47cb91ac8f830c04554802f15a60d147cf8b7d02161b5c3d78d5105aa03b438c831d04fe1f041624f9f935e26ac06c917118fd17ee6db8301052a3e7c3ac83930bf53e7e0178db7060203648c58b151576247c4918b3306760d5467687e1190e385c4378f9f163e354c5e69171010e2ca428180650ec212246e2518b9b6e0c0401780d906c60d1414a8c03190e395c04683931f3e354c085918b23220d048be8e1b13422de48b88eb6a3232b04567833b1c35462e04685bf23153e7e180834500c23e7c7ae8138a3170d646a9810b22fa38543f0886f1c77140c71d8762a2fb03644a08b431c8a45c61b18507028e031c0628bcd2266008c07a9046a2db03b409c51698a5a149437f5167872211da8b2c0230f2e07f47d75021822a40828aac43d16b945162ab8622a2670a241988155179a44a6723879682f303ec0bc82c2a24f38643b1511582a60544131510d886e2a52885c34522b6440e07f8f0ea1e310f490b50ef857a3e440bf50df8ab6188a86ecee9057e05c48e350a983360992851c6d70ec91a7e14386af0d3e44ba774c7431dd1427622e84c9072211d282cc115021e008a821c7f700da0982807c74123211fde13382610b0e1fda7a5cd450726488a79fc09b1e95364e03d8a8294eb01ec53a4c5180f629fa624ce5702ed1e6e62480cf18a1171e5a190391fc6042c8da887482ef40b40bb85d91d95036640385c7005e036417d879b15a62bc45a58aa906a60ce403d8f3e8f3700bc2e380d905f60bf48ac802f0b8e036417d827506be0bf41438345052a300c19a8db106e21f84437879b1b26403c6438e292411403e17d8295011a38a41c94d939de62b523cdcab115e62bbc70b83551ffa2ba457591a90a0e3a6206cc0d90f3600bc5698b4b067221941b491eb0fc11f061a28157056a46ec107479b8b8e1e6c06c8759052a0e4c80787c103de0d046c9886506d21f843e391089e7f0da43f38799068a456c05180bf01a5314e1a28c529b2703643ac85c7052a0e4c79f4ccd9b0202225e6c345179931d61a28c8718a736046c9479b81b2483401783450b8e0c0413a8c5315e22aa48f48b3100f61e6c63a8f5d1eae46ec6664c53805e171c180827501b21d6414a8393011a488c64340d9852a389406c8c531c52410a629d043005e314a821caf315ca2bbc56e85a786e21f844378fec81b3169c01785c70602410c06c8e29155503662d3802f0b8e0c0482180d91c522cca822cf5d1eae04e206cc02f0b8e0c042d3827501b1410e13a8abb01b229d22d3caf315ca2b741b887e110de3f8c57585c7005e0c0453b807b04ea169c6435039969212f45a14fe18d9a3f82819c45d08f611e42648f4e90232044245416f868a03ec0b747b18d6e1ec280fc18522653a8e2e280888f830d140178ad115822b0c76087e70fca01f42628ea281871f040619044a0130d7c9184ff592e625dc0114f8990da3e243c38ced16293e2e35887b09f132184436886f0f0e3f8c6768b429c7b1ac471e4f0f9f223f0c15e4db195ca2b047148b4c8cff20247878db08b8f0d142e3873f0cfe40b41b38ecb1cae17640bb467f805e19fc8eb4f4186c240e233fcf410b8e1cfc3ac802f068a0a5428483671d963f1c316863f0c863e247fa920d20120e5c7c5867f203e16dc0b881e71b022f34044501f84ea489a807c43d15cd402643291ec9feb3b2c1a2873f06ce0a1c19a838d22b53e4615e855f05813e2e7c581ef06a618b48e991449f1710dc5744f89805e0a545698397087a2b0a7a0c5c7005e3e247658fc70b0609e45608f411696442c5a34f899696171c3ac829500ee3cfe21e8b368b8f201c2e34ef386aa46f41b84ed580de046a2e3c5c7052a389641892208b8f00bc2e38e2918a72b04569922f15a9171e5788af318a6171a152c35f0549171e572802f15620ce467687e110de38943f387991c2e171c5744e2595de3fb456e82870f61171e1a285c7068a33740998ed5058202ec09d828701a62b7403a807b00fa3f8c7128ae715d613348ed485f850e217a76ac8f311de0d1409980b501620b04194828715ba3f8c57585072106051a629caf3005e2ac4572833915e233b43f18e210fc221bc1aa86870e961ac42698aef1fbe2b74143835f18a5393607f87b105860a2c894412782e2)) (q (ReplayFast.packedGroup 6 0x21bc08391f483872e145a581ad9c362e32083cb31135e26ac06c90eb18fe2e345e68fe30f822df436a90831f3d029612c80d9052a06b4052810703860cec1b887e10fc621bc71081c708a648241c991e688a72f341b183450e7e14247e38ecb1cae391c154824f0c963ea436a900f21061bfa1c9c259035a02940e1810706e21f84437829524120cec70d8fed1705071e19d802f052a189c75b903d158e2c7c5b885ef00fa1d346f48b4f09a63f7c1c941c3805e041c03a80d906c60d1414a8ac1128224f46b18b470bde10dc59c81c70e7e14247e38ecb03860aa412786490c9637a47d4900f0a6e153c8b741c7805e2b041a08b491ac62c5414a92090d9240dc07f8391101a41f481c8f8916861d34085850102c31354247410781b20a541388c51230a364c1b887e110de3fb403b9222814b03640d68363068a096414a845304e202943ac873f1f8e3b2c72b8257049e192c7d4900f07761bfc083839718a631642148ca6820f03644a09175179a198a052c0d904b2114c13881ad068a00bc2e380a51576247c4918b2f1666385c87c8b1f16522f3442140a584b203640d6845304e2171c1b887e31c4206c411d802f052a1ebc0838c4d038a076c0ec81d118b231ec6578c7300aa15b42a081910f6e1eac0b08165014a00cc625813318b9041e017825901b206b422982710b8e0dc43f18e210f5e0d443f0886f06c60d1414a8c971826071c0ee81d31cae367c6f38a7516ba041a53acbcd068a04ec09f8a7496bb356416791fa94eb1b54030920b1c8e008a3d7c33b0c4e1ebc75b81d9207a465465845c7868a03644a0893d162a45d45a68bcd0b8e210e84a915a88a703640d68307192e114c5e68087018e01946f084291a21114e1a2802f1c3d06b612c80d9005e0a540d6827108a6210c58a807d16322e541cb484384b206b418080d904e20d1422988430d620d8c14a8a7524121cfc2848fc71d96395c72386df0c92393253ac33b06a20dbc3f0886f1fc601f453a813b019e344253acd590242386c6f18b79099a2d72229c259035a29d458a802f01b209c45968295172a0e5c2298b18972b2cb455d85ef06760c041aa8ced0fc21f8c4378e210d621d3426987610d7a03fc39581d5058529d612c8a7503590aa61b18345049a0aa253ac84306760d441b787e50f4a1ac41808c9703ba074c3998daf0585210e06c8271229d1ebe313917506763adc1a8836f0fc6388481e912b158d0b3621580d2855344cc19a41ad81b200bc12c827d21d60a540d68a7518a2364c904834119da0d443f087e310de388415485030ec618b45ca9222855301ec8c441ad81b200bc12c827d21d606b458a8abb16660cec1b88e170a060d543f087e3163e21bc71087630c5a2e5421e8b18835b0964017827d059a0364875829505520cec1b883510fc21f8c3f387e510de38843cc87a51086385c3d78e2501b231345e681ad1f2e3164281842b0ec506b61b185030ec206b43b14c4d979a0d8c1a2824d028644cc4138bb1066906b63168345028e139c5ca808d18d23164167842d18f606b46534b958b7e19ac2f387490d0e44fa3d7c0d921d62dd42818fe30ec22d9c35e87af0206448409547af92e603643d784cd087a2d3a421c0d9005e237c46d8ad51fc62b3421b8ac7179a45c43e086638daa420a154c93d150610dc06c802f04fa43ac1b1834512822d3459c8bcd0cc604ec7cb86d521062d0c36b82a9166e3f3425d83a319421c7c65242a98b7e2e545d682a910852e561dd871f07fd210e659842b18ad1b560fe80b11f4d198e21b8b39179a0364017827d21d62d344a08363068a45f48b8810b0daa198c1268143104e44cc5ca83348cc70d8c0a384e70cc51b560468b3718ce12ec1d18ff30e3e3282331c10b0b7e0aa43318c4d08563192331c10b1f263a7c03286630da90aa6332824f0c82191415446638cd609ac86d832f000206d433146d59aba10a467542cd81b200bc12c827d21d60a5436a82cd162a2aec48f892306e2385c1aa85030fc21f9c58f886f0f322f343b187c108563442166c0d9059a2a0c46588cf221a0dc45e68c970fc23e5c43791711fc62a7a36ac83124550b3601780d921d640941b18345192e304c0468e570b7e210c1b887e10fc61f9c71087bf0daa21bc607835906821cdc6ac85030ec21af416782cd0e5606ec3ec8687219b081c3a4484381b210dc59c8bcd1f2e021c0638842a04b2b0456a835106e2325c28187e1011a21bc2df8fe30ec22b3435e90cc99cf028c8b64843805e45f40858c6319ce210c5e6808700ca10a46aa484396723c4c0538cc28bf701ec5524259805e0a546db85fb05f60bf412c8d451e9646146c9835506e21f844378ffd244601ec8c4917f153d09660178db70bf60bec17e91591b6e17ec1a2802f05f60bf406c835d050e0a546018c87066a02340f6883104b2210c68dcb4b171243e45be81191f3d210e17d802f190e03644218d1b1d870bec1ae828706aa0dc43f0886f0a061d8435e915f179a3e5c04381a105f1387e789915a9a37321c59c8bcd010e346c03284291b8909661ae8ac115a20d541b890f90a061f84566886f0f2a04643b08259204917ee2fd80d1019e335c6858133027621c263ac503165a3f7c5c145fb81b217ec87591f50bf61d646db8295072631d22fdc5fb1c3e2cc45a58b890b4e) (ReplayFast.packedGroup 6 0x2ce4301834905fe170449e89412256181430891190e561cc4153828f203a067c26781e903c60bd401e8ed6854f0d7c17f893d12821a74153460395ca2b040f7874e8b5f0bfc2e0893d128200bc89590fb0c2e180c307872b0b5e14dc1479128a257170433a5129928224f487d835f05fe0bc40cf869d212d1d3e3a786870e66133c2238b36a24f453c6d8c2731b61303639c80bf0c7a303418f512183de0cf43ba510d8c2e452a883c0430271439617f90fca1bf03b415045af85fe16bc0cf81e903c600f40c150dd8f861dd414b82109c4b38945a450db83ba36da857c34b21c942b61a590aea1470bfc178509582da08ca844c16d03c541962ad8620a073027420350378032004c0645025873a012a68dc6e11a354086277841708f53f6e1ab8fda9fe712f48ec467d8cfa1aea341c68308ca0a4a7f6c0ed05393e7e140829e9f1309b40cb835d0ba13bde1aa91269cff0d6473f86d702163bda7b3c3630a5614c432691149d473a8c0f042918e820a4419a4f4b85fe446482c905e9d870cdc6764e7f8a02428a712d0391686387e36387109b5f0cfc81e4d938b8a1eca6aec14f02a2078a6a2c63d0c622bb243cc10b10f1349e14682f29a37132c7924d03970e3f8c5bc4ceb86a20d545994cb984121f62659d0d908e929d60f18a7503d1329657e8e1b1615328633c86fa98ff1864634c6a70ea1319e1b09204812339cc3a986070c320242632c57f0a6d3166354875098af001c0644c5386be1e52628c35306b62d32625cc4b1fa53136103829e98970cbc87e4baf88c2117c1494b9586a243da5aec25d1e7d2aee33c86bb0b6e157c0f14a75807a4192491c1971f0a417c09d8fd290f30d6436b8ef71fc5210e2ab8e7e906315540c047c1851e1a74342424b84963e12124ccd70c5635d2122c249062e09123d7d16709d23b1a2b1c39b0ac51e168448e4e8d3f1ab434e81c68d33055c11946958cce3b2a331c28110e621d43e787d50f020a8416a811f0e2117c628d86ba8b8f1af480d40498092349a297c00b0026021a286c6ad0a6d114e1c1837d08e90c3e021804105790aa67ff8ace84b309641878b3284b309645c586cd16fd096636486d716f5094634c850d0d2908f61aa8ffe842b0ce410841c78c92454a0b3c167175e02e20e1c339042906b60a1912882f3110c8a641678022001c05c41078dfa37c206cccdd23fe3442017c807005d029621184e908f501de2219154805f03640178259014a0a1c1ae8077068a041c17d827d02ce47c40d68b8c82cf01dc052810705fa346a083c0d9014a0a1c1ae8077068a3ba44d789ab04b24084083873f04a20cd40b382f103fa043c89b8ddc820f0364052828720420d7403b83451dd226bc4d58179032e43f40b782f1027604640879165038e04cc34f82c080ef0364052835d050e0964017823d05f609f41a2810700ee1cfc0d6c5090c8e0cd48b0824d05d2051a083c35d05ca06b203bc107014a08f417d80d906ba0a1c12c802f00ee114c19d83710fc61f0c297811903860d148ad80ff0552028c16284eb23f114be1a280d906ba0a1c017852f028e093419a84eb055114be27182a888a70bec06c835d0a5e0ba408c84528a5f00bc17d8d9301b20d7414384371672313415481ab89c6051a03bc107014a08f417d80d906ba06ac174811908a601dc4d989a321f2261a03bc02f020e029411e81ab0232070c1a0868701b20d7417d82e908a60dc43f18e210e96134c70b87e50f4a1f84437810f027e04ec0818077052a14bc7a58b8b106242b2297c3550ec618b4135833303fa391c0118bcd16e243e45b34453868a364c5a48b4d16861e141c9c6c7197106ae11e82b9056e1a1c03b8107014a0d1417d80d906ba0a1c14a82f90d7a0e4c19d83710fc21f8c3f2886f1c421e043a584d30272406c7ab8f4b171606ac6344393868a24f46c98a8322fa11fc8ad8fb11eae21da03bc0a5047a0bec06c835d050e00bc0638115028e138c03b82a9868a03fc8c1847a80ef00bc12c8107014a08f406c835d018e1e540e18345050e04540a384e7066a093c1a082f90d7a0bec13e82950d0e3ec433c86f90b1201cc04680771d8619ac81c8b490bce1c4443c8748847b0d1406c80a5050e4084083835d04b205e40cb90fd02de0bc409d8119021e049c0e3c1c70a6a14ac37c41c7838e1be429991b3201d071e2948583234a008a0e1cac115a22b5487c8acc82f3029401782872215041e1a280a505fa03641438259005e05e487e8271027e0bf41ae8287032e0bc436e86e71dd2041c15f90dd029e05c486f8537239a391c2f78c3e820f0bf41ae828705e21b743738ee9228a1abc083912b239905e606c835d05fa0a1c81081c302f2003c46780872431070e0068e571196021c03d8b9a835b094c681825082f3036414382fd20420d740178ee90d3e47440bc82c101ea04cc8b241278e7e3d9c765410786ba26844ce912e814b096406c802f014a2b4c5a58339020e35141388b85024e070c22981ac8387029406c8259020e3514138823d1709049e0528259020e01f45b080d91a8a09c45a5802f15a60ce4598835106d21f943d28363060217140e381c30e7e1424154814702060c044d789ab0a5e3b2c7e382550c92049c7a441c7970a2b4c5b986270be237a2083cb4b005e2b4c19c8b3106a20da43f387990fc2))) (q (q (ReplayFast.packedGroup 6 0x3adc6ba80a59fb205f43158f091faa02920aec02f15fa000c0178a8304fa2d1c56081592076179c2f7902d1695000e00181f081af08fc6cd400383620a1406b8002821b0c146db40d7a15e05e202cc3370541000e221800302ba0dc43f187cf0fc221bc14290690d0e0d3439e8355005e2c2c5c183371ffa2de40d6860f047636dc18282c9032e04646cd8d530ae6063c02c87b90f46043414180d7054106b613c83710fc221bc63a836306aa0dc43f0886f17063ff45bc802f16160cdc4ce87e30f9e1a1c3ca824d066a140c21b827f051a1d3c5b782a1035a07640e880ed016a4092142c00302ba0a142d7854706e219f63f0886f0479183e3298d451ba5151e1a48355005e2c2c5c28b83066e33b434687e10fc621bc71087ed0e92134c27a85e70ec6151c72a8d448b5f0d541b887e110de3ffc1b887e110de09b42d74285800605741b887e110de183c11e8c0106e21f8c71087cf0fc221bc0178ab706aa1ce4585899f170a2e0c56787ed1c6e134c2f585f5050a3f7c80d8763165a1b146a2863d032e19f46cd460f800605741b887e110de0d547ff827904760dc43f18e210f9e1f84437802f156e0d5439c8b0b1336267c5c28b83159e38dc3f685f50bd6134c26d8fdf20360a1459686c50e66065c377867d03b2076c41b8da518f601f42d1415d82ba07c62218b8682bb41bc00187a70c1e0d540ae81f106e240ac3f041f1805e2c2c5968337239e0a043f087e310de1f3c7108d03005e2c2c5c284cb066e07c41a481f70eba2dbc27a874d0e96179c3438e55026631da3aec349016e44e411780ed02ae0a720f8cb851d6e36dc601886682bb000c30787a702ba00bc3ae415d86e21f84437802f04da2adc3828b85165a3adc68184cb005e2c2c14083710fc2141c3ef828104da2b3c4cf899b0fa621bc1aa873910c207640e881db10ce2e3c6168bb117c630e43ec807d024205740f8921705a9219e283836308ba26844ce835509de10142818763203618b435e84a90276420c82880b501fa0c9409c48618a0e0d8c22e886f06aa1ce460787d903da140c3b1901b0c5a1af4135813b09511f7e1b1818504a6486c84547cd866e0ce455a47c9851a43923d3d06f0c1e0bfc0018733805e1ccc6db875d84da2adc70d474f86ba065c1aa901b0ec61af4316905f049604ec1354733832e367c16483550e7200bc5858b85066e0db43f087e310de15cc11d818f0f6e38843e7899f029a303c6db826d159e1bbc769868f0d1643740f8867c8ddf17d42f58285105915ce2b985770ebd19f60a68f73031d0a16142868b189a1f62307c00306aa0dc43f0886f1ffe21bc2d7c3551fe22bb2153c33b0e99050e2078b50800700bc8a78003028616bc15345d7808a1c02153cb15169a2d243648afd16961a341828df11bde328433c85f0828741bc8a780030b8200bc57e8b1505022d340a1860f0c5a191473f8b430996175c722893d12820a9c84b869d0e51175e138912a89bf1af439442a78db60a9a0a1c02f229e2bf45a5800302862c541408b4d0bae18b473f8b430996137c33e86ef0c2e3912377c5d90c5a2b940178afd16960cfc58a8281169a0d6439c8ac103de195c05f86e50b0a0c7c5e5813b095519f6895914e89bf00bc57e8b1505022d2c5a6862d1cfe2d0c2658ae5067e17041ac873904e6076456081ef017e140c3d3831f0f9a137c3ef842f087a0e841ff8b368baf17042eb86728cf71b6c372901c8baf2b940178afd067e1704382893f1276196413981d903a22b0433585e703de0a041ac8739017e18f428187a7063e2e9c5f08c311c4e1f2426f807d02ba175c90b4143805e2bf40a185c1162a0a045a6893d128219ec3168e7f1686132c78887330d5a43b233dc1430c1f170437742a78dca425a0a1c5af169a36dc2e0827315ca2b040f7802f15fa2d2c19f8705162a0a041ac8739127e24ec32c81430c5a199405f8503063e389c6048c070bea17ac878414395fa2d2c19f828106b23032061c5891dc9000e8a782a70186000c816834d23de1804834893d1282183c83686ef018a16ac203907b028619ea307d02d0c0241a449e89410c8a3afa001d14f054e000c0618b4d005e2bf45a48b4b0d1a0d740cb860f0b6e170c0ef8b371ac632dc26286bb0cfa32b433c90b502320be2307c1970a0600bc57e8b490d1a0d7449e89410c1e179c769886110ce21bc3c08e2502321bbc31686450eba10dc35e8b3905f20a3c84b46ef84e219ca307c2710ce9180e7d282628007030c1ae819704e224f44a0802f0c060d34834902d23de18543008a750b563d84001905c8c07030c5a4802f15fa2d2c346819704e237bc55d89228187030c2d7c34d23de3912061c0c31b622b946288b4d169616bc2e181df1f1d16be0178afd16921a3419f85af15c9030e6d88ae518a22d3439c802f15fa180c39e834d205a47bc2f3861516722b04053833d03de0d7c5f780c319a1180e6d88ae518a22d340178ae506be180c2db85c3166e2bf45a48b4b0d1a358c2628def192e378c35d867d039e134437782f08c072bf45a48b4b0d1a0cfc2d7cff110e638847178748854f41bc17f914f0b8224f44a0802f054e09c40cb835d03d2078c01e85af03ee3e240b682610c8203147a545af8b820bfc138819703d2078c01e81830ab619d2153d14f224e2d2c17f85c10b5e) (ReplayFast.packedGroup 6 0x183e1a5860e993700cc7fd47b580ba1ed2644c06719c9321619e902698f70cf481a4c79868a467c8ce82c4980f13f4603850a877312641dc4ae186aa0d4c1a88ae098eb326c1e98ca898df0d043a54c5786420bca1dcc06f077131462c68536989b29b452d86c714e1312623c84770d7201141cf4c3199120f0c6454c0d9b760f146e04c0989d211e2603d0051039300627e901a97c302a41b84bcb8032002c05c4b79829e2de25d3c4cf07fd2e1e005828901f243ba521c4c114852e0e2308ace9487130c5214a5980fa04aa145c28b14b112fe55784bf15212de60a9823096df0cec6764b5d9e46387486245ab8b563a125a3c3550eb92d16737874a96170d1c351875695db13f475a4871829e21c256fc39f001a14da567c2891f812aee29185310c512a9628d909e94eb349423d42bf8d720afa52cc6a50d09268627984f114a1267626184b709822d624cdd0930c5124ee2618a5892470d0c8c6487182a20782433c0651b090abe1578c8490c31cfc1438d8690af04ec075481b9036215c0da81b918f1215e63781b71ad1206e6c78ca90366368a3efc5670b451f56197832505891ee66cc8c7d036e36b23d3c3390676238a3d1c4f309e22cfa3cac3451cae206c19a475d867640423acce2110111d3e669820d1add1b161a88ade8b5f0d5c7fb45479a9a320408e8d2c8a1b130c38943f186720cec4f9439789f2122a18fc4b709862d1216ec01122f50b4e34e850c85530d54124ce191ff905860b087ec81c303840a341bd8faa0b4a0bcc68721bd058e2af86ba821b0bfc0cb8f851fa50386175833480ef0c04870402d800601dc017802d04124524124402d805e01dc070810d02c600b20b6c16b10ad058e1a4800300ee3b2c1b38fc70a8e36da070c0e100060d9c134914900ee354c221879481c3000c1b38269229200b41a4802f02ee01dc7e38ecb0b061af4284873f0eb2040c17590e9066a07dc0d78e470b5e1e8c0b685bb03c6079438c8d811d3a350c89c800b011235d46ea8d310eba0a6c3a7839715f900b6017800300ee3b2c1b38fc701c236dc18282a905ce0b2476282e9026e04d46cd8cd71a6200b40b18dcd03be33a20b1cd531a6206c478a87b71ce221c408f8c871b96075c2688d75077a0fc42a08f831b79038603b80031f8e058c07081351aa634c408f8db70e3e372a074c1ef063d038600191491d96058c7d48b5d1f8e1b641b382690e7e142403b8e47005e395c19a857301c2006400980e91aa61e5406481c702f216ec6e6813909de10643308dd082ef0d9c39f834d1891058e09d807702c604dc68580cd19ad058e001816306ce09a48a48705005e3f1c175810300ee06c476585830d7a142439f8e5702ee0cd472385af0bc21e8c29c85bb040208ec12d83bb1b9a366c6e2856d1f96195441a81bc82c7004400c80d880ef000c1b385091d963f1c39f807704f609f40fb825706920cd40a3802f05d503661b3914904d2046a03bc00306ce01dc1a4826d1d963f1c01782dd01b23ea485e816321d10b76001836700ee0d241368ecb1f8e1e9c16e86c48f4f000c7e38ecb06ce01dc136802f069203647d485830f4e33743dc81d301a2325a3dcc26d0f720bbc1978ea88f7309b40ce8e308f4f02dc0bc40d9869203623cad15716591e162b690c70b491d762268b1e8b5f16bc596474f961e2bc45a58353066e1e122d7cb47170a0cec3a74163a06e15ca06cc2eb0d8901de00183670a123b2c7e38279005e095c0a3807701b2049e174830481b3000c1b382790a123b2c12b81471f8e00bc175812702c60362175c2eb0b5d036609b80d882c7000c13c8fc706ce14247658257028e0eec12a823b005e06c40e9875d0f2a16bc093834d026e39946bd8d9f19ba37846f481631f951e5600183670a123b2c13c8257028e19247e385830dda0bac8e68127069a04dc7328d7b19ba08346f4475d83ba000c7e383670a123b2c12b81470776095411d81b10b06147c3ae86ff08fe126c6f18d111b3e379c6f083cb00aa15b46be475d80060d9c2848ecb04ae051c7e382eb0eb901de00182791f8e0d9c2848ecb04ae051c1dd86490b061cfc8a482691c8e1e8c2dd879503b21c7c1ff80768f471b647a48eef003e046a3cac0031f8e00bc1b385091d9609e412b8147229216bc3aec127026e063e0c78d108e9f2d1c585873386a21e12377c00918ad151e16e85470d8b43a485e462b9c8e45e4277460f8c361a9c3ab45fb8f2e42f22d7c0e50ae50aa62a382a88ae71a0414945478e7e0b74174833504ba3ea2154c73f05ba0ba419a8f3f1f510a660ac8a8283e30d2489c4003800607c2142c1b71b3509261818db684130c246db40038886000a102c3371c3505760a3839109ca107a001c00302ba2d1c2fd820506e206b43f287a50fc221bc1a48209227205e2104c3631342267407680f7024a04b43cb8103028e13dc283901b090a2de2102c27b0c1d06b61a480b321fd063e0668cdc82fb141c792415d805e05740be8ab5067232920bec00302ba09f4017833702fa386c0c78d751fb241a20bec33706aa0dbc3f187e110de09f439c802f02f9063e5528159159d05f60be82a91802063c55481591aea40ec1248fd91faa08246ea8d3105321dd20c7ce21180217bc81d87490536437469882050266335a0bec27d005e2a945678b8502b2)) (q (ReplayFast.packedGroup 6 0x1e443a187410e7e053c2078a85118e2a7426784c90a6e2a64549857d0ea916ee1118f128b2f08b45e345958f222f1485d8bb88b271e44207841117ae08b45da458b8b7e46022b0c03d0f22021a28bc7410e7e162c17386fa8263145c2d1412f825e04c40024517976206dc5f64515808e3cf21f2cc390e0e3112160c4eb08ea1e447c3874681870ef41f280c31d2a145a155c79109da107c116841c81870f9406185ff05560f94061846f0ac22e7c1ef8c2485570aac2aa83bd0f220b042e785cd0af614541168d83044619c22b0c3c9078e2e8228bc0c30bfd14563c884ed0a2a349420f42c185560f94061879109d60b040248fa30b750b06193833109d61ac423c872705811456276861708410aae28a83e501860ef43c882ab1a4a01248a08e948a2b030c1f28517077a145474a45178d222e7c1e18b9c8a2b030c1f287910a2e2e7c1e185151739145e061879107b60f3c60a85159a4a450402443e5877a1e4404640c3877a0f94061879110cd0f961f08afe87a71c143a0873f182e0f4c3fc8c2087a71c143838c050efa307a061c3d30e2e0ef43c88ba3173a34940248e950186165c29d853d0b2616545d28bab0c2e1ac455640c387a62e741f285851752139c1bf814f0e8613b42b080c3175a0ef474a84090f22012414a8d2504061c5c5d188450a2a145c1ee865f174211b45d587070d2e212441f85fd160521160a783d3173a158455e8b9707ca16145d484e706fe1d0c27680c3175a1c5c5d1814d07ca15943c88049052a0f745d0846d17561c1c33b8697108a1ddc2ea8b03974a430c5cc43d387a62bfa0cac7bd03292bfe61c8717829e155438b46e98e821cfc2c486e8958b00ac13b4abd8e861d041bf8c5092bb1d0439f858b0df1256e3a0873f0e3e1fe23bec7410e7a1df23fcc589092e1be23ddc7410e7a0adc39281628f23304c0e88c028efb0adc0b1477b8e821cfc37c86fb08fe0b2438d47558d8e311a38dc7bb02b51c5e3a1874106fe3192380c04304461c02374c4970e051a461e783db182918be29d865b0b4117fe61485cb98460f145d845bb8b762e8461283c5182d16ee2dd8b9d079a30522ddc3c107b22e7a2dcc7430e7e161432b45138b0a2fea1f2c7430e82053c1be85610a6d0aae6138c19078a2e8a128c2ab1f91089e2b685a4843715b477341d586aa062627987548287050c0c48ca683930b2479c41899bea0f647014143828632b41e28df882870f041e68c9e81571c740558143192e0fcc86d808c82871c6c38e8de3028602ac38e81891bc20f9425141898e3a0622074c1d501d1038e1118d2481571c746db871d0e36378c0558c9701c6050e0908d5881d3088c6c140e38e3a376c38d8de30e2e37bc0558c971e761fe43be87910fde19540a180e301d20eec1fc40e98afa128c6f080e90b96199c2138dec81d3014401585491822303c0d881d5039202046bd8d9f019e1cec0b28f391f960cf414b842706ae03a2055c1430e2e1c7438d8de31bb637bc6db80ab08fe38fc6f084831ab238fc6f08189885204ec68840ab83ba15240c48de101560e1c3f78edb02b6367c74380631ab23d7408f8d348157102420784111bd202ac66e418987da3ee20adc5791dd9050e38e8ddb0e36378c2be83bd1b1d010638d871d1bc601042a9871d1ad1038e6d18041808216ec2a785b901c6316454740e38e3a15546bd87170e3a15542a9804101c6056c0ac80410aa6153c29c871d0e2e1c146f78ddb1bd23e0c3f987f5107e212c3488513081e17fa071c5390e0a37bc6ed8d7b006e09443bd8f828083050c2a9854f0aaa14e438e8e190e361c5c38e85b90aaa153c2a98143157a0cec29c86bd01c601046ed8def1bd235ec1aa83750d1617b42f4814b06d63b343f087ef10de1ddc317875e81c7376c6f48d7b0bda17bc73440418082050c2be87170e3a16e42aa854f0aa616ec29c8db71bb637bc6f48d7b06ea1a2c2f685e902963b343f787770436367c0c480e308fe370210dd193101641346888de104aa10b46f640e3836615e464b8e3f1bc101060a1871b0e2e1c742dc85550b66153c2a985bb1c3a2af429185210d7a1ba4371835f15fe256c6db8def1bd2304c6bd85ed0bde0a6c5aa8ac51a6a361421184750082086c113827b09c6038c3cb80e092b71af438b871d0a7216e42aa854f0aa6050c38d8e1d157a1ba43718aff06760d54581895b12ba0dac6ed8def1bd235ec3f0868b0bda17a44378ecd0ebe1fbc317877696071c6c38b871d0b72153c2a98143157a1af46dd4aff960636ec57f4abd9bd217b42f78b35157a3614712c0b70845387614a85391c33376c6f48d7b0bda17bc01b8ee09b83370437486e316b5370658b86e1163936ee1aa850120a62dba6dcc0631ed9050e38d87170e3a16e42d9854f0aa636146f18ddb028637a26d8c3550a0241526d1c71b0e3a154c2dc8ddb0afa378c6c7c3c107b2325c7ce8de09b0f05646b64143883a0f440a14d8589d211d26becd7d148211145264d7d88a2112c5a8444f889e115451d4d69992e0f646ed4d63866e17bc86b4d45a12618843a18f769a5b0a0443c475586761d5487a4d0390aa481a672c33b0bde402c87b46b38c26316230cc6190d661d5a66bc33706d9303627c84b50a1506a660683db079e36e20d3c1a9034e146c7d64ca986c6394a652c6b1227d) (q (ReplayFast.packedGroup 6 0x9566e484891a9900ae1f0853f00560e2c3f8825484ef146c292862484ab013406783e1010108b62a085a2844b0d042f784f30e99072601789d881c7120c5ed40c389d611e2038c05d0cee15d44238696804b300c012879101c645740244031884e30a2012c277006201c42c68717004a01d47448e7d09921002060c4c303a900c60608bf50062030c01282770e2e03045fb8661158a39c441b90b717c9030613b8717018230e2098c2570b71030601880250556030c3c887430e7e198429d80c117ce15b40db804f216e144441a823b0caa3e040988413178233f4380851b179e35dc32b8c1c82630b2413b8717004a01d415580c30f221cfc5428a9d080212c437483d318422a6436b84cd152503060618025006219845628e71106e42dc5f6403184ee1c5c1bf80250556030c3c887430e82053c0e48225183630bc0158411178a010c0188c3b0b0a14dc2af8c3d01822fac0db804f17f21c041118bd302f6033c040878d1ce20952060c22504ee00c461d879100e23abc5fc4031844a306c13b8717185e00940618791029e18b432f8567045a2fac55e855f187a03046158131006219bc54584c91ee904c61128c1b04ee1c5c617865f0ace00940a7822d17d62af42af8c3d018230ac0388791101616346cb81c908222f1402180c3044605ec73e82950932125c7088d890e0e0ad4098422d844a072460d8411178a09dc38b8c2f004a00ac15580c3036e1e2c5e9870117f108960e482ab0f2208b4112838705560b020e4c2ab0392306c160c22517e9072613b871705560e14012802b00ea09dc38b82c108020aac06187910e7e14fc76887ef1ce2195441b81c9153a151428a85130cb21f7a2a2c53f039209dc01280c30a8a2fac2b6804f044e3e0416486c90dd238422a2c53f039209dc061814f157a157c61e90cf1c22256c60541c984ee009415580c30f2200c40db822518162fac0e4895b00e23abc61e8e11187615a4383865f0b3d0b0613b8717004a0aac0618791150a00c41128c2f036e3a245f5403184ee1c5c012814f17ee2fe40db855b157a2f92012c031004a1c5c614402584ee0aac01282c1174a08945cc41318262164a160c5450581144e1bf82ab0e861d040a7855b044a144c29b454580ca00f43c88544870b30bc1128bf6804b1e44012803d070915161f5808a804b15141bf80c30f221d0c3a0814f17462ea45ce853b0b0a103c29b855f175615242b0882f004a20da2b0cba30ada15a45cb8bad00e23abc7a18bf28a931c1c3868bad1742256c5cd454581861e442ea865d0a8a2e8c5ce853b0ace103c5cc854917223c7c3f787f31ce220fc41b85f9105e10ac5c98561172e094c6cb4561973a0dd40a6877717361a240e48baa8a930aac380842b1725151603285608a2306dc027821a83931e447c381c884ef00c461442559f662f5c15a8c0a83931eec3a341318a7e3ecc7b88e710a22331a031c063010d00c63a1873f0a8a00c42bd864d0cce300a018cc23006210443c885970262308c018840f17f104c66118031081e10441558225178a1c042148bd2806315140e4803117ee1cfc09882570ca504c62148bd08063072415583a101861e4412a8b5107f600f462a81c904aa151401887910e7e397c67e842902622eca12ac1c9055614543308c3e806307242a280310e860ccc196873f0c9a194c2c382608393151415587910a9207241168225178610a45d980318f2233245f280310f2206dc13b8b98839315242a2803105561d0c39f867504aa30e421485950e022edc0db8b9103922efa2cac79117922ecc0db85bb1725152632c85490cea30e4098c73f0e86151412a8c2308523c7c73888370261095612a85870cad04c66098c230a7e15ac0618bd5039204c22a4c2ab044a300a2a2c427188514563a1873d20c90e1e2088bb8844b1d0c39e855b044a18a213bc05f19f1072601e88268063308c155837701861e443a187410e7a1cfc0a78031006a07242a282770aaa103c5428a9b118e231454e838b0a6e1fbc2b285ad0af615f42d48a99152e19742f48c410d7e1dda13bc03101da13ac13b855f08f509de0e48545006200d4155837701861e443a187410e7a1cfc0a78277070e103c54d88c7118a2a741c58a970bd214dc3f7865d0aca195461987771dd6160c5f48c370da23ce21c3c27703920aac3c8840f0cc22a5a13bc1c9006200d40618659187215142b585a3106e39c413b41c9806203b43a3803101da0aac061879109d611ec2af81c90a2a0e1c2a48a85099e2a622a4c791018614541c384331512133c553451589922a142198a88870f1e4439f83870a2a15242198a9e8a931cfc36384331555145654e86c715250e1e2af87430e7a0e1c314822517fe1cfc7d88bf6870f1cfc6178fb11c2107263a1873d0ad63cdc32c8621187d00c615580c30f221cfc2758bd91f0e11d41c3803108222a144638a9d0712133c26487ef1ce22a645498a950caa20dc36385150a9207242b5843f197515263a187410e7a053c2aa85370afa16a43108e108a2b030c2fe85cf03931cfc61b895d0dfa07245f443878f222f647c384eb08ea0aac06185950a92145420783871ce220dc61c85fd8ad6198479145158f22304c28a82b50ab63f545e2822317f1152629f85491869165602385cf0aaa1e442ca822d19fa2fe22e7c5550186) (ReplayFast.packedGroup 6 0xe0c609437f9846304c1bf8c3907b60e1e5d883839e6a300a1bfcc2306fe0f545d8437f8afe0b6c6168c1309d601940ef8f6d1e3a11ea16dc37d188e139c196833109d612c416d8c2306fe2f6c25484851cce2fb417c82cf162e0f5c1ec8c391c7e2ec21bfc2db06fa311c1bf8f0318710dfe0128be3184615a438583d71d9e435441b42db86fa0dfc2c6857f18720b6c1c183e3176200fc76b438386fa0dfc2c6857f05b62fb41c5838717610b6e6238c390e162fb425884e7065a0cc42758bdb09520be424282cf1656047c16d872886ff12c41be8c47004a2f8c27384eb06fe30e42a08383214a20d432a83d317b612a47908e6717d90f4e1be837f0706304c1c38bb107162fb47568c02871700945f18c471872150485288370f5600a40b28295106a19542b484b11826013c0918f8117b20b24239872906090e1e0378f6887070dfc1ee8c3886ff1d0c3a085531dde3a3a1bec58906fa3e745d8437d89462f6c609895b024230b216dc47317b10b063a0873f1ec90ad600781510e861d041e583c11872308c2c085530a6d084e2c187410e7e3974381847f07520f2c0558c388353003c0d8802517c61d0c3a08c03011a2ec40dc81b318722fb475381510b0242c45ea85370aa6308c61f84ed083a033c1ea840f1475011609c847708f201142ae8417073d062619783250579050e0ac8212803b2ce45ba8b0516ce09245b840178d8e406a007c01d031212c422981890962003c07f8594801f005c0c484b10a22005c343800e802f0624290853305821aec2838548801f06a416d818909620dfc1c184b7001e24544e98997066e13f41aa836d0fc221bc80d86bd1df1003e16d84f30676481c436878705b60624258814306fe005c007837d070e0ad41c583f6870f06a40a18ced12d6162c22741898abe06241bf83830352255c24c895109e60f4c83c882112361e041c386870e221af436385e912710e1e2af81890932254427983d3103e38843f6890106fa0e0c1c344998abe17e40d4895709fa193428584f1093224ca326c55f0a920d342fc81a912ae224c0c488210f02141c49c86c70e221a1c67b8437126517e62af889308aa251a2afc441031206a446081d51176152434481d5117609242af888883130b6c0c485f920de19322fcc1890bf119360d489cc8bf306a44e984f317c20f4a0c4c3550c9a17e4837818911751a2628388a08bf319340ea845508a241bc4e085f912d119360ea864d1395194e27985ba8c9b22d41aa855f121e0cdc1b687e90ffe43d4278845512fa12644de455f81fe157a319c4fd2029035e68580d71ba518962798c6e8bff21dc0d981b91b4917f63bf874c87f30ccc1fc458b899a162a2fcc4cf0b1517a62838119095d0f0e64f83c3194d173e6f78de70e0e37c21e1c3c3195d0fe6012823087170e2c1fc45c9867640f22ddc33b1d9116e619b91ce8b5b0bfc82f459789f2145625b8ec8889f10fc28a44139afa1124227438781fe11ea134c36704d10e162e1808885b7110444941a98e7e18ca010c613205900764a0838703520d340078021070a47bc00e902d0c2a22a400b8ff511be029c83486870bce0b6c20990f7190a1f8a2b0c34b0c2a1d5a209c561070906a60d488cf070e0a5445489af0a42005c0078533010e01ec20989a70d760c243468c92882722a40d488cf00f6005c0078087128226bc19d838505b615841b487e50f4a04b4258814312ca16fc85341a983520e1a1c0c12d0f4a1f941b641a9935e250419d838505b60df41c1841304e60e0429489a70b8215841b487e30fca38843d281a9230e11d20d4c2db06fe0df425884cf025a06a44b2456186a60d5447990eb136d0e061c0837d09ea25dc30b8e248a531a3419d87ed062b398c43683150fd5104e46f8413128226bc1c28271115223cc76081ef135e250419d838106fa1f8c3e1911112ee445c0f7838106fa070c2f3841c8827104c6018e46882725044d7837f0a1204fc28389b71316354c6e284891b750e1601688a885b703b4290853306fa0e0c454802f0b2a11ec4a08385134e1aec2a4841305b50e161c2837f002e003c1be84cf0e4a25940448560870b03b400b800f070a02242ca8597099e13242a489a70a52262a2cbc00f002e0e1404488a901da1484299837d07061654267847b005e1aea1c2c8a901da16541c280ed06fe0df41c184cf099611ec4b2898b0e4201f41d18ca2870b03b4290853306fa0e0c4d3838500fa00bc4b284c908f6262c35d85490a532504209c3870492104a1c2c9a707020e0c1c28529174613bc4a085070a12262c4db824986aa0922294c529119e03b4290853306fa0e0c14a847b0d76152428384d10b8600b2294c0ed0a521484007853306fa0e0c00e81b1115201ec1c382950b2a11ec2cb86bb069a04e42d685c909320b7c05c45ad8a42003c0d88295030201ec638815911be167e16f802c8b2f1c843928c8e8b2b0df41c184768b270d3409c456198620f3c1ed8dd88abf0df41c186b708f5092619b82488a931cf472345458676473a29fc35515d9145622088ae89330e041be906084ab09546df41438932050a289c50509dd1446354845282870df41bf814289330ef400b800f0111104e28489b687a713ec285438b8b8a021a1c3c8a9070b00bc48642c1898612dc4c842b5896e257a155c0392341)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14da011c00f004507167478525080d06e628286e10ed506a61a987cb237d05960b28d17085238020b2c427085634520adc8f711d223b487c88fa826313cc27e8aed0a160c2c5a240e389e613f42fe40df8b02073c41540db847e015410d4081a2421f8a033c0291db1016e3ac87e280833a240f240318352019c61c80db1852304c27384eb0062010438e872701be1294616815b079a0f045d88c2303be00fc17b40418062019c61c80db1852304c273873f09d60104040805b185a0f345d881df21822abc25f84a509722dfa02dc05b00ce30e460980db185200c4040855309ce1cfc2758fbb188e038c5ed84af09122a8a040c3bf1845010601880671872036c6148c1309ce13ac020857d0582020417484a700b60592020c03100ce30e406d8c291826139c2758041094a12bc02d813101c73e341e48bb08083311c020803100ce30e406d8c291826038c5ed815b185a06e40ef8bb10b9604741bf41b99826036c6148067187200c40208c4701c6056c616832d06622a843648a7d05f216040b2c3ef0261056e5ed8c47065a0cc41e682b517622fb417c81df059e29f2071c0410062019c61c80db1852304c7588bed00b62a843648f390f6e1eac07183c71859038e01880671872036c6148c1301c604c61db85ca81c700945f1846d08de311464d8bd881031d0439f857d0df1010606d8c29074600c60338c3901b630a4609873f008211fc06f803117da07344ae8a910eaa2a32018cc1300ce30e4040803081bf1c743938c47090230b2018c00f00ce30e40188c430af6010423f80db185200945f187430e821cfc4618a910a6e14e42a98c2302621edc79c82c90dae1c0c623403181b600c202dc06718720204609404180ce30e406d8c291826037c0208c430ae2016c40087bd01c62fb402e81911806076c39f863d1521038e27384eb1d6212bc253871f0a2d016e0ad83a917da016c7588bda8083003c06f80671872036c6148c13004a2f8c3a1874109ce13ac2bd808111863c6c29b8c450a72154c61190c917b204c43fe815b17da3ac46dc84af0082145a06fc0671872304c543808183b6300a033c0db18520ddc609802517c6052c273873f09d615040408c2d079607146218067188e1294240870b16b62d6416d8a8705fe18c431a9217162d019e609802517c6019c0da81b917da1fec5d84067838a310c06d8c29010230b41e58c130e7e019c28b8bed0ef6146c06f86fd05920ba4071871a81bf036c61481c51886020461683cb004a2f8c601856b1826139c275847f094e056c11c816500522ec2033c3cb0ad600945f185410e0a1c642d28c45106e20d43d58edb193617742168bd917b62f5406f82e900ce1ed408d8bed08fe1fec8558bb0838b036c6148081185a0f2c2b58c13004a2f8c3a084e70e7e13ac0e28bed0b0e084c42e82e70ff61c643818bb1188a11fc0dc90ab1e4e2092109c00f0e86036c6148081185a07145f6858702a20f2c2c884e709d6311c25284810e162d641698728838b0f2c0128be30a8206d402e81c5188e42947938574838b01740128be3036a0f2c2b585410b061dec3828227032620d41648edb0425020604083831761020660980810e3e145c5f682db01b630a42b5802517c600a41e7877b0a36160c62181651b1a42aa0b2c02517c61d0c39e87fd0fba1eac41c8817045a080c32c865b0c4630fa040c2db01b630a460984e709d6311c1c18bb1079e02045ed84af0912206454381c517d9020606d8c2907062ec41e7802517c600a462382db0ad615042c8837702961cf439f837d17da0204786822d07ca059432c82c9070e3ce438d8c3f0f6e1ef436386c10f5614645b285eb102d02061e78051004a2f8c014856b106a20e432a8edb0f1e33cc855808108fe02fc6448bd482cb036c61483cf004a2f8c014856b0a821cfc1c583b90d9a05948558edd1db10ee638d86c716390596101859107ca1c141e7802517c600a42b5854106ee052c39e86cd0d8642ac3fe87dd0f5620b441c81650bd608b414a8c3f0cb2210a1c5c73d0e7e2d943648b1a870f00945f187430e7a4514101846d0e76308a1bec02517c6150406d8c2918261cfc172837d038b0714601437d879e15ac5488a7b0dae1b2479490aa85b7304c0128be303720e1a06dc1a918260b6c61680db06fa30e42bf83e908de0fbc5ed8bd903be04745d8437d81b6304c1be83e11762019401f808b03b2300a1bfc46f17b10df616d8c2d01b60df4623802517c611b42378c4517b2433c74b8c9a826339c467a40db98060e0c5d8837f18460b6c616837d188e2e3c3a187350e7a1cfc1c58bc702622a3c54883d3150a1034207840b187e08a455286290c4e3a2c53983b90aae199461c880917b63114621886b0cee433c3ad84e1106a036c243845a87a70dfc1c18bb107162f1c098802517c6308c2a6803706fa311c3a184ed0e7a102420e8ecd04523a2c7388c39106e15a46c590cf0cb24514622413187062ec41bf802517c6308c2a6803706fa311c60981c503b62fb461c857707a610240158d8b17aa197c0988c4287a70df46238c13038a2fb42bb81db18720dfc61182db185a1d0c39e83d3081e30fc1148aa50c520ee42ab8bdb07ca3e521e9c02517c6153401b873d1cd22d4c6c582030cb217bc3138c3e8717308c27680a301a2104420f8a3a8707) (ReplayFast.packedGroup 6 0xa6c69f400f860223fc17f8919050205440068015029e1a1c38c87230e4a3f1c0f28953011213f41ac86a9129a13cc7318d2d01da24d4283907d08ba0f9c2b840038b2a030438281b102a2003400a814f001e083438c87230e4a079404486a90d0e3f1c00185811a62372c6e68dd71b7a15a475d458187222aec33a40038a6214ac29186231ece000c6e683711ba2193c3f18dd31c42196c4df862511c10836007859501820c0417f8015003e41a455b85e50c4e0d9c28481370c4231dc08d81470b2e160410684551249083629885230c46053c1a8828106d21f84106845511c1165e55b88fd122224141a884f30b2d17f627d8ec8841b17f4106829b17be2f746628cb91ae118864848c77123e005400f814f0236261c0858d1d1a760a6c6a745e5801e1654060830105fe1934834869f0b2a03041808ab7001e0bfc34483550d220db463b87e10fc621bc7108c010bca1b5c310469f8b2a030418082ff001e41a4326800d003602e4348892911ca273c1a884f3212233942f3838313851a462ca80c1060241a455b82ff06aa0db43f0886f0d223f8c49384b703a91a462ca80c1060241a455b836d0fc638840078c771326235c84882250bce0e0c4c6464d9212247c4d9828110f231dc4c3400f8b2a030418082ff026604d4313800f11a6247c1b887e31c42193483485e591a6249c40485e51239193634386a90c4a249a007c59501820c0409a862701da05440a7800f0d0e1aa423887190e462adc34481e500ea473c3f087e30fca21bc71087a51fc60494081817d1326235c3128986801f16540608301026a189c8348ab70d12473c3f087e30fca21bc71087a51fc6003c2ca80c1060204d431381330bc9003e06080ed0a6214ac29181510a6a053c310845d0a0e1934265847503ca1714007464d88ba05440068015029e01d40448125099e040c7fc909908e918864c9896d1012235a2f2c5310a4605440068015029e179431185c103ca022426783911b0a3b1a2f2c3831ece000c298852b0c9e054400a801b0bca188406480d7044a23421c1c151001a00540a785c103ca440404440c1870603fc1c18155029e03041a386b70589154e388900106e103062a980c10d22249c4718b950fca1e041c189c70c9a05540a78345058a1a1c38886c90c4e273a348c553070605540a783710fc638841a282c50d0e481c279802e8c9b12c42a98383001a05540a7801b005e0d148ae82c501721a1c35b864d133a00c4283845d1e9a11da326c4b107221d1c83e8e570c9a0d3c33dc4f30eb919364e384bd1325189e39f83671cad154e1c180c1123224f44a4800d02a600540aa814f0036130c1a280ff058a1adc4a684f320f2254c39f836707a50e0e06083050b2903062ca82fb01820d7c47f89490a4614d42ae894d0d761a346ea40c18b2a0e0c2a980c08bfb17f46e740c18b2a0bec0608626841b348c65f820d1a5d03061af852302a614d40aa814f180635d419a855d026a1aec6988dd5053617e448880c1122d154e00a801b1f8e0ba48f043838b2a0bec31381b106be14ac291815102a600540aa823b1fa6098c09d862d05f21af4326873f0dea0e0c73e81511b8a366c7e587b70f56053c6ba8553026a375464d8d308c9b19ec1b887e110de19341aa8689888226ca326c75f0aba245c29181530a6a05540a786bb139e1a343268bfd026e0cd233dc8e506aa0dc41b9875e8cbf140c77b464d8d1a17f471b46278882268a2cac5950c4e21c46ae800d002a022432685c31162110c4dc464d90e235740a8800d002a053c04483f507e60fb46d38da91ada36646d5854d0af2017425e8f3119e9189e438800d002a3dba24dc49b09a118862d288aa8bfb33541068d728bf7053c6ba45f99346242434689aa8bd321a443687c50f0e070c18b836a8bcb24444e78205137d172e3108b788b4b23844e18e2911e916560a8800d002a053c7518d5c8b1b459c0998ec68b171b5c7164587811207922c0c015003643ac064457d85fe171439745778d5231da2b8c4a5094e1af40818ef48ad721b43c38cd68abf141468d455d8e7a0d3472b45538a4600340a9801502aa006c1e98335069a3c1a243c48706e1152630085490ee2139473983250bc915261908e728a731bc42294537887210fc520453394c229943648a208a4300bc51f45178866297a288c267222a0ee2273c61f229513865118441165912fe25b850a8947119408884a889331bc437581cc890f02a428544738676403222dc34d01fa41c2229c5050ed5113e3468d02845700a40d9804f21723e0210fc21f04560cd2216c02d114910ae46488d702b2241220bc34b215a183c739860903990ed603583b4881b0e5405a841e88171bfc43086f887df176c04c8406801f003c56f43e9801e31e21f2c00f12450f8e0078b0a87b3003c8ce43d7801e17ea1e9c00f0f290f36007919e85a7003c16943cb801e41621e3c00f0cf502460078090838f003c0e343c1801e1a7a1dfc00f1c990ee6007879683ff003c0ff43b7801e47121c5c00f20cd0e1e0078ddc8707003c8d1437f801e3d221bec00f21f50b6600782d88663003c80e432d801e43b217bc00f22310b9e007908285b7003c84642c1801e41ea15ac00f210108e60079096844f003c351421b801e3a02109c00f1de1077e0078eea839f003c75f41cd801e)) (q (ReplayFast.packedGroup 6 0x220440488990fc221bc80d86bd001a005445281d50b0e12c47d586870e12225445885bf0e5e3e4c865415b8102049c344800d002a006c0618271010e0d8c06c815102a605545b783550a061f84437901b0ec6110435e862d119600bc135807b0276325c17c83028103020449e4127803643ac06140d9870626ac1c186ba818710b4220843f1155006e09380d901860e0c00d89191252249c47389251d821f8448f886f0c65006e1c180c3024e14c4295864f085a08ac00d815b11f2273c2ac89be82b71a44279833b21221d741b786870fc221bc0ad84fd03aa30047ee876309621af432e872d1371056e22088bc8037049c0618383085a08ac348827b0036076c1b887e10fc621bc7108193067642442c385e70d0e08fc4e1903d02b6260a11fc4fd03aa30047ee876309621af432e8729137108ae061894308aa223a0c9c8f9139e18cc4df415b816e157206cc01b06be0524298852b01860d241e9864f0592080c1c1852302a2003400a815504f62fb4621819301b204ec17c82ef1eb63e4c159822a81b3314c06c823f02b5064e01883bd0da205445f681b10592055438282ff0b8a0bbc09d8c3901b2150402a819284572ec45f686d11872311429e856d04550f4e39f83611cad05261a48e568187030c093c01b0692189a061c01b018622f40a48983089626ca061c01b0186223c0a4892f089624f2061c3830036049c06189ab0292112c4bf40c380361a440618149816e185c2ae40c396de1f8c71087e110de0cec093801b0cb2080c0a480c311d625cc43e84f31802161c38084730ade19dc2a18637107a3c5a061c00d002a09cc0438349070605540a784f5168e11cc34385e70aba04cc162844b119617e403d8c970186111c2678960818709cc0aa830306be030c7994127870622dc917888281b32f5472b401b803624f400d80818882223a00dc08100361104441408180360204220888081030e0c3d3835306de1f843e3801b03de48b404084f308e6179c00d83830ece11043ac4081916e44244e7401b870626ac4778ec10fc21f1c46d81ef06a622940178015003603240408e2913660d9c7d482470c5a0f4c8b080d9024d1d66279888111060d4c23985f71f561d6444c47678f4e04dc313869106de1f844378441110632d445e46bb888222da1e9c3830a4600340a980150a6a006c344873f0a120f4c064814701b21aec22080810bf2343a3afc3530eb71a343ae40d9802a007c06c455d82a6053c1a482368707000c2ae888f20de22c41b887e110de22941af83670706222a3acd13111291d56692804708f91d1e10d8c768bb319cc2ec86748e77031c062802307961f2239ac5c104e207a401e81e28e670a3482347218962130c25b8a35145e1174847471b84de395238bc4f30d1a21543f6470f8016001c08d4703868244b2380c4fd1ded18be1ab8766843f009410f401789fa005a2b3c5670c5d128e0128d3c87f3141c25143b786560eda1f7c41907dd0c9e19383f88dd3182c75e46d1804a2f8a361c33d21b91afe1a2910282cf0b740b346a386a63df232bc3370e6519461a091108c3f0d6c71142af804a0aba1dbc333076d17ee28284990edd16961a68e510c3e02dc0f88f87223d0d3e279844113bd0d2e0fb910c81af0d2c06b42cb86ca0cd20a0c1510bf6366c0da8dcc80b30a0402c40d78c2a2de2040c0bf11dd000e39e80030696395c1a783630882035c4d9802f121224f419b83690fc221bc04040d780060d2c3134003800604dc31382cb0882236c4778e291365020665a88ee8007020400185310a5605442ae834d02ee0d8c0a091ef0cae234413c80d681030b2c04080030042005400d80c9067214c4295815104f2194476580d70b4a386c47d4081888224f2001c6a30102000c2988151029e15742c9835f0d7e079c83482b90d520c1235fd0bf20591a8e001827505970d8c2ae40818006054400680151f261a8c225802f11b62424053855d069e24f41af813d06c6330c6678bbd177643dc48f88ef05960202351c8d50aba0d8c1b388eb1c52260a34fccd9084e336a001c00d002a000c043855d02821e6a348c35506a623ea32dc35d05f11936347868b0a3118961a885fd898617f2311d1250b0d1886281901a8bcb458412b8fa88b2f401c2a941c1867607043a545959cde30322c3c4f3240d0ace291853505f60bfc35d420d897a1b34388400f8006223c2ca820d05f6222c1a883011162003c159888106720da43f0886f114a189c1c1cfdd117908360018881001e16542918535041a2214447868705fe222c452835119ae1f8c71086250d5222da106c6bb0b0e0c12007c003114a0e0c00783470419003e0078595060a0e0c2c3c35f0ab90e0e2c38383001e000c2ca815102aa22dc26184f303aa22f43138367068a0c1444287ed089e21ac35e87ff05f2303408c889c8b0f003c00188b08b0313cc28543838006223a106c155029e1c3a060c4fd0ec5003e2ca82ff0006223c440888b114a0d4483488b709e6424467285e70bee22ac1c18898800716540608003127a003c10645718e3e3f1a106c30111fe0bfc48c8281127a14ac0a88015029e160410681350c4e254c27e83591a5a24d4283845d0ae2426c23a420d9232005400f814f18ee24d408d810b096e08322c0c151001a00540a78727099e161a106cd211abe) (ReplayFast.packedGroup 6 0x207c410886f0f8638843c081c90666093451782e51472083c16286870d721a9463787110e2a279c35e859b07ca45843218a32841f07b40518157043a279c1a0820e85cb07b47fe8f2b0d8e0c2c4fd813103ee1a1c4f3904f0589072651a828710c2217c51c8025006230b416284c90d0e387c517411fa26a025c51a8165146213cc1a2872106fe30342858a2f09fa09344308a38812f05941a2828701fe45741bf82b7226a025c0e4834f023e27741b884c30fd207543ff89e1181a218412689d6823f0dfc04b84410391025e0b2915d01460d7c17283710fce1f943f487990f4a1ffc04b802f00f613cc26180d30256142c05d810309ee051a04bc34501fe0b941b887e110de0c3c04b886110be29940188bd906aa3ff452a811909922f6c08f8c2c812f0c3c1a280ff22ba059417283710fc61f0c710833b050e0dfc04b824d14aa43e425e8a65063e0b1434386b90d4a154c3a586bd09ea458452585e1038e02dc100431f83da028c0ab821d041e27b2187c34501fe45740b282e506e21f8c3e18e210fd21ffc19d828706fe028c1af84f30b0e30343439013058a055c15781ed043a093410789ea85cb05941a2915d01fe44d419d80a306be0a1c1108a6106e21f8c3e18e210b0e1a1c80982c502ae0abc0f6821d041e27c2110c441005d05960b28345050e03fc8ae837f056e11041054165868a0a1c07f915d06fe0adc105816506fa028c89a8a6d13be130c1108a0906e21f843f187e510de1f1c3e1878105ca0c3c05d8fa918a629c47958a5a85cb082c07f81f105c90c3e1a989f307e207bc107824102ae06d416286870e2908861a2828701fe45741bf82b706fa44d4536820b02ca2e0c11081b3016a0b962198a5084433ea46298a7121f2296a105c02f14c505961af837f02760c3c172915d070e089c059828701fe0d1402182c50d721a94105838306663ba401182b7063e18a408c813f226a08847cc824f0cd615fc2d484d1133a0592110c02304ca101c0a8857b1fce0aac209420b850e03fc1a2915d070e089c02182c50d4a02cc1bf813f04ea0e2c0f6822104020e3429285e3041620ca1c5cc0310bd0e1e18782e502760dfc8ae8345050e03fc1af80af012e217c80782af058a1ae41c1827518050e0e130826b02a209f2187c37f22ba0a1c1a2910b061e02bc113431f979a0c7a1bec37d06ff457407f8287068a0bec0b782bd004a217c04b837f044e2e0a1bed15d068a03fc14382b7065b28dc2208b4a863f02c411342b79cea1adc8dc420b8d0e39d48ae80a3068a03fc89a828708ba1184233837f1e1e09d415b820b005e0c7c311802f06fa2e0425b832c86fb00bc261832c863f00bc18f832d84ea372a105c32d1276371c1be8d6f13ce28bc51b820b09f213cc5a2850a86ff0a1c17d816f054a006a1bec93b06fe1be41be8c4d1c150dfe49d91610d7a0df42a98a6c86fb13cc2c3875d10d60d4c3ff8a01181a281a198c28720260b1417d8fc2865b280c5188a6113da29541a983f1055212f41b68a650fc645843e186bd041e154c0ab91b6849b457404b80ff0666141c08c8c5308ba13bc2f182f722c6031c1268f5719d10bde0f8840685df07dc191828d04621c6c021801a85cf0b9c6fd83c51c090b9e1ed83cf1be90b8602e847a85b716fc20042d389e63fbc7ee400d806e0032167c52116010b062ab85db0045000e00187468573000c39d42b5800617ea159c00309310ac600184168537000c1f4427b80060f8a11fc00307ad08e6001862a845f000c1e6422b80060b4a113c0030795086e00183c68123000c04841c78006071a0e7c0030781073600183be8367000c1dc419380060e2a0bfc003070d05d6001837e82ab000c1be415380060cc20a8c0030659053e00182f68293000c173414180060b6a06bc003058102ae00182b48117000c11c40718006089a02ec003043500ce00181ce8047000c0e6401b8006008a00ac21f02fd00367de854d1afd000e00d8db7001a000c0d8801b02a6005460182b0802b003401980150006006c0a8815506be0be438e81408067000c0d8801b02a2053c01982fd05c20ba408c8c031aea05040ba8dd702921c9c71f842b1b9612046e24033801a005600181b106060ae414a8705000606c400d8151002a053c6ba8d9b028205d40558dd50a961c9c7b683ed1bae372c1de80711b89007e08f8d48801f047c0918c60801b000c0d8801b02a2003400a814f1a6235d40a08db702ea00cc00787050e461c746ea8dd70536152c33b8697109a3a4c04583bd07e6299c6de400f8006054400d814f02ea36dc0a08d9b1aea06c42958523002a007c2e68f47077a0fd41f68dbd1b9637147de805d0af21fbc76d85dd075215d46a9847f1ea6375a001c01b0326003c0a9814f069208bc05b80030036064c007834902a6053c06b8705045e04cc1018151001a00540d985c103ca02241de8d311aea366c6e680330a821e1206bc01b0326003c0a78153069208bc05b852b02a214d43138c031b3605241af813d0df6354c6eb82cf123e222c225891c8007000c06b88a51132112445541b3803614c42918349016e172a0c9c87f0882232a0adc4c31d91049e334902c81b3367c6bd81b3192d030e6f38d9f036a35ea040c5ff10ee35ac0db8d948037006c06180d90102056c09388bd0a062dbc3f18e2104de))) (q (q (ReplayFast.packedGroup 6 0x3f407b821706ea0ddc0d983630daa01741bd89890976258c1c8815d136a3ea46c088a700de326468980cb19bd057610e821701fa03dc0d983630daa0dec4c484bb12c603fc485824d1242089c0ae437b8a0e05240a3424b843a41bc4d684f501fe242c1f485f711ba335c3f18e21240e1a1c3e783490bce102419f80ed042e12c4453824b13121174283908f12420a0414e8157046e0cce19981fb03f23f5a125ccd70fca1e9410e8217096212ec4b1837b136a09346dd824b12421af4092857d00f623321bdc4ff06f50fa610e906f135a13d407f83e312150dee1bd83771f8e452435e8921021639b471643e38ad60a9a1e9ce4900b10f3e05880b500350e0e2a8854f0ea10d3e08b814900ba0d3a1c0cfa9041e01ac04e81b301910de62f78702862b0cec27983150b0d0c4634681c0843b087410b84b70882227a10ec21709621304261821c861f0eb4107421d887e117422084331166225c456889b213a0e442c6869d0d5a41cc1c64217843a0c3c10b831107010c4e22e83e886231ce4279831309fa0dec1bc87930a160c4440f8e210e961a1c0ea83d312624274495845111210c4e27e84f3062624da1c0c21d0702265410b838312de0f3c010898e879f115444f43838896227a1c0c30f042e13f41c0894f07062604278831287070d541c180ed01fe244c66b87e10fca21bc3d28c0102521af408188b902fa114426489668707127c21c896687030c3c10b83cf07c60e0414f83830fc221bc11e8439088222b40558896870711041aa838287030d540768381053e240c66b87e10fca21bc3d28c0102521af4081843912b213240be438189e20e021f1c21707c60f4c49843e3842e008421f8944879f164c39e850708ba13bc1e6c3ef20590e0627e8312842f0c3c10e821713110a7e22e83ed0d6e39d407f915d1e9e11ea10bc93f053e03b41e683b91216229c19b873d06aa141c22e84ef07020f3c1aa8cd70fc21f9443787a50252040c28185c7042d0f361aa829f01da141c4d6833b06da1f843f2886f0f4a03fc485812902060f349148f24879b26b41ba8471099611bc4d2868d1bf90a7e49f845d0e720d541e6857718ee132c71e89ad0d0e423c485833b12420db40e08281040f1f8c26d838b0eea1f3c71081f1053e1d2410388dc879b0d544d283cd135a0cec1b687e31c422694453802f12161fb41c5849f07310f361aa850707ca0ee4343890b114e335c3f287810e221af4364892102323c942648399887a258a187c30f079a0f8c1cc89ac87cb164c819875087c70f8c1f284f1061e0f341fa8413130a122c4bc84551135122e81690690c0200cc233c6430a71104e1f1845d061e0f341fa834d0e7a116c30c84130a0a13bc2028447880610b6159842b8a0a11741b3814922c2051c20bc17d095e13247e24413888222fa1fac44111710f9618783cd07ea0f944a743f587ca05dc4aa43ed88ba1adc07f83e9899211e21f2c4fb06250f8e10e830f079a26640bb899487b70d4476443cd87b613cc1f18891067613ec1e643e388820f6e4da89a5127e229c017890b0d1a0dc44d287e50f020f5e8038710879f13244b1430f843a0c3c1e78269113d0f3e1e7844112ea262437085050e7e458422e855f0996129484284ef022e1614115840500050f3e134844b13110c3e83789d1136a255427d830e878f11940888ace877f1cf422e86a9011e132c65943978c8606e21c5c4f309ea25d218dc78721ed0c3e279833b0799087610e83bf061e1104448431989e616543f6430f82160f3c18c84f302060c6c1a690a107160c3c459897b004211544dd438b82ee0f1c4c2802108aa271218dc4f906f60ddc1bc88b913020c6c4e4830f13a23f1c7658fa90d7a18b405d838b072d0c6e1ba845112ce0e442678df8863313e4189c50b10521e1c1bd837906261e4c18c831106d90c4e18d831306d90f3e27c83ce87a7112c44843cf89e2112c448888d012e221c19b83cd86f60de4764831906361e4a1e3c177117d0efe10e837706f613e4246880d1042142c27983bf129e0ddc1bd84f9091a2034410850b09e60f1c1a684f906ee0dec246880d1042142c278880510a224c44aa843f128a41bc67b894b07971a1c70f43c782ee253a1dfc21d06ee0dec27c848d2246204a10ec21d136a229c1df802c843b0f2c4d683c7134a14041bd8377077224fc453890b06aa0cec1268cd71dee24843f0835f10de201480d848d0d7a040c1aa8cd70fca1e943f387bf0f321f844378cb511e216b4466807b199603b416680a302720c8c1a482f911ba061410e43cb878e41bc4d243c7861e24fa126c50106b21b5c085824d050239aa1e2c68720d10f063928752877f3b2c3168fc70d7a0dec1bb837921d623c427f848b101e1e0c21780bf114d0ee601788a68753061c16b439982ee26d21c6c40300450e2e83a842e870f00c4277438399ae221a1c0c07d07010dfe35e837d8216195a1a7c39920f90c7e08c86f502f90c3e1aa837b06ee140436388111ff90c2e143900885cb1f841b642bd8d0e1d342f39022849b0dec1bb86d70925092e2428dba843b05640dd420f8a0e3fe2086c19705fe0d74086824b04d5072610e82ae82cb06cc0a3411fa2ba03fc1a2910b043a0af204bc221012e05941a2828701fe45741bf80a3226a0d7c5188a3513aa1c84279811f103a) (ReplayFast.packedGroup 6 0x132c2cd41a7860a0b4c5218de31486125c23886850b6a008c2aa85cf14da0754537401383e202dc2d284cb02c6314c2209141060a16bc5218de30062314c28381f1016e0d2423480110026001c08b837b02ca0cac2da853721ce069c04680728b6b08dc30b85368b5f07c405b84c90b4b06b407b8579041d058e857914102c6132c283813b0b361b94792459b8a0e1174050857b0499058e2cd914100d607c409d850702c600c42348e8f0b1205f20b1c50700d607c41a484c9035a03dc84e817d02ca3c1c33c861d02c63bea2cdc0b703e204ec2bf8441041e11bc29b861708490b4e51c8a37146a28741698a0e8b2b132c107446988d21636202805c8aff04ec264820e8847100c2114575815e15d2187c45d061e31222bec3051bc505961b1816487870d240888117027a04ec0a482eb042602bc7d740a188ba423c0d6850706923c941fc84a5022e04f409d8149042615f405780a11f424102173c2e7078515f639687291b260c0a098c68d026115ee84286e8849b1174115824d073611d22bcc117027605241098fa68aef0cd47d09068875711741a4806b019202742778741004a00c477d84c90756054c6a24575816605220b6c1f704da05b2232c507018a11940d9456f8076164a2a5c54b0ea115ae00c846588ca3f5a0b6c34902d90e661a5839884ef02bc13b455d8a5a149437d4187830e0b422accfdd0d923faa2abc06b003506f643a81850379153608e8d348a93054433844f78346196a228c1a11cb10d96072826085631534017802108a213dc1f441758c8e152487186df0db205d406b8c6882eb05d488742778166006a048c2b106ca0d3439e86ab012241a4816869b0d4e09dc0e381ff1d560ab41498bcb0b2502461a6906918fe024434d85568563183c15890ad0aaf071c36f910e8a9b11442a6438b88c20e2a2a8cfa90a9f1b54113454d805a0fa22a5c61b0c12008a07ac2fb02d20a1c4308189054a35940fc80f50035150e882864706ca170483b876d0db2054a29ec5210a6114e613990888a471a5c42585228a6b1d04752418186ca1cfc0fb914b04da07c405b834904a208dc28f900f008e0602128c349016e07c419a8251046d032e065864c825f032c097400581960012298c0cb0fb514ae065882c8a33032c28c452381961e72290c0cb0ef1143e0fc822689cf07bc328402f87d211442738b4316fa00b40178b090676143c5668e1706e22d9c3f087e30fce21bc3cc90eb16fe140c1aa8ef70ec218b435e843d16ae14842f3913101460b3403d9151153d14867108edf1c6e1a1c5bd85bf099e1ca216dc391099e0b6a287c34b09ef10dc5b344e788a22df45a183e9005a2bac1f480bf06760d4c1b487e110de32d45bf84e7159a13c688d844c89cf10dc21e8b6705c62d5a24cce210e6e0a9c24c8ede898b0cec1a983690fc61cdc67285ef03de358c24cc4db0d850d2e137834a85c7185c1714493851a06ca245c3571c5902b613781f706920d8c287900f015a0544133851101ea210414484eb10ad114622083e8889b0d4c0f791d488970a042d7441d87221344604441389861c5a205d00f08150af615e874a87df130c27983f487db054c17743e987d213ec52a43e994aa0fa41f640e581ca0fba1f4c41300420fa220bc3550672477a1f4c3e907db10fc52b43e987d20fb450043e987d243ac52e43ed94b610cc5248a2f067613cc1f643e987d2296a209c43314910fa62798a2f06aa10cc5248b4721220fa40ea43f58efe1fb21f7c06d023502a60548b6e87db0d4c33d90911d920fa634385e7087212c48118a3c82f705ec7ec875487770cec1dccfdf06e6473a1ccc1f70b4a09b4273438b81ee459a160c58905810dde358909c863f16d433a403380661d42160ce7d077601ac7d4424d8dca1b6c011424b83fa089a10ec63f0a91085e8b0845d0a12105c7d442078e121d2a065c21d0196269410b824d043a032c4d28217098a258c10389b50a0a1cfc22e84ef09620d9c49f831f1242092c1a784050132027404f915d058204d41bac0e11f8d0b0610e83130b261a1c4d6838b0381092e10b84b1043a081c4da85050196269426289630e7e1174277820f1f52229c1d6809d00ba127c1254207843a032c4d2821709620ddc103873d20d240b440386a1097a13144c4896308ba141c27782c10756083c6f081190609081e10e80cb134a085c103824d897a2622103c21d019626944d68207127e0d5419d83b906da242c3f087e30d1a21bc71091dd240d081e10e80cb134a085c25886bd0d9205f408c892081970874453821d005e242c49f824d043a032c49f906f135a0cfc39b8217096231dc22e908f0d0e248414081c10a8a0d44103424d843a00bc4858217131212ec4b1906f135a0cfc12680cb043a41bc4d68217096207c48b383911c561ebc46e84e9083a1a1c05185e70bd23b7a126c21d049710dc4ba415d8a023bda065c133043a24fc10e815d06aa0d4c4da88f121d6032c4cf8975089a229a0aec21d01fe242c076906f135a085c258824b12ea032c478815d1312117484788a712423b043f187cf00b21a1c84e839882bb08741258975042e12c41ba83770976258c1c88ec71b0a100c202822b00ba05741d78dd91ab61c642428df282bb03fc07e821709620dd41bb805d044e01bc03083fd1bb2171418140cb843a)) (q (ReplayFast.packedGroup 6 0x84610885350c22054c0a889a8842309bc0fb835f06921c6c19380af051e0cd413080c705dd081e085911c83f31b5c80c416b846a08cc19781f902d6089c1794143867a05640a1821101460c7413d41d58d8e1c5a0d3c665205901c619d835503aa2dbc17287e310de38841038c00808715340219063008641bc219832900e2069c1aa8351164d069e2198071034e110452941a7865210cc021801306860db43f18e210fc221bc2a684fd18021d8c35e862d034e1a1c2c381a188822942038c24d008706840bb8071034210cc194804300260eb412f829f038d097e67687e110de3f742208a1e834310cc00983290686010c22089a1034101c6219822a8087141c009832908661534629811904be01c41d683ed0672071c2aa804308aa2b221f6cced0fc221bc60086bd088210e42538a3a84bf004c19484331d8a0d0c11583ad0af6097622089a08457110452741c786720cdc55941a78a0e0d8c22e8e3d099631dc252847507f20a4c07e8e7b000606cc39781fd20a20c0a0d0ca1f0c4a293a0b9c6730c5a19043b2822b09bd01c609d834d0e7e0d8c37a844f07da1794324825d04be1194430853509560c240e3838302e60792021c34d18a6031c06281190a0e0d8c1e38287034213ac11781a702ca3ba402186f700e20b122bdc4fd06aa056a2adc2710c8a42a2198c6450ab506960d2826484f73fb42c941a18e7a0d341ae8287066a07f477481a3034209ec03884eb045e1834198457986b618f46034497892e325a0d7c1af0949156e2d486728a6f32f440e434386720cec56540f5868603d215bc347056d00562ad8014808b13a40224175888214da098c441026102460ba8090823f0cbc08f456f86b215ba2b9c01305610f9e1f38fb680bf017c7ab456f8216162a288c3630a2115ae1a9835115b5157e1a983551415155600989e8872f08741cb454d8866157c2a6856b0651153600983290a9a0ca4009844109f626841f88a4f02b60d4c1a88554875b11041d6456b84d2004c2a6c44113fe15341d6455f8866004c194844113fe15340bb83ac847f08fc0dc432988820ca21cbc34700e21d4a11fc3970c7e08fa2aece39027115567628ada8a9b105c22089e88a730d1c35a87568a2f0ce4431451389563ed2275c22f0b25011e0c180470086164a255c0390add0a3e0fb828e87db141463386f507d9129e2648f2489472e0c0d944a19a12033c64044978a9a3562234c86f1cb50a3e0d0828f066911160d1844487db097c17a428f851e068c1f644538e7e144a227c50518cd111637b82f48763117422283b1011111262c48ca0888b00fc01d8476876301840328ff8835f06bc253411382261cca00cc3b103c9002e00c800b206e0dea17bc33505ee15cc25443c39bce325c0db8d9e83d301a402f81e8876339e477e84aa87573a24252430f80be364217bc4eb0d060cd2169c5b70a7108fe115823e8597141482d42b586a20d4c4fc429388ba12940378f24847f132c37087290b7e08fa128c43f1429093622e84cb211d08fe265845d0a0a1b842af84531c821292109c4cb02fa132c372824c82c7185462c40a18e7e07dc165401380260bdc00982d301423f1c37a850506ce084c16f873f08ba13bc0d68251052608fc05b816303e108fe0d68349047e0ad40fb826f018e098c33784a30461028600980a105ef45048ae82f7061d028622e81ad01410cae2e182730ce90bde282873f1f8e3b2c24a8eb885a7157c26586e10a0a1174252806f0e7e13bc71e81ad05a6017404e825085a70d242ba8138856b177c81c42938a0a1cfc22e84ef035a094404e813b0856083c1c086f100d63a3c1c582d284a33ea41e18fc6847f0d2422e83ab206e027409d84af0ae643a4203416388de1092050c5050e7e02847658fc7210a0f0c2b5823f1f5102867e386f10dd63b141b3873f014207dc0b1825084270d9c3028611056902861b3873f1d963f1c76286eb0de242f40b181fb04a1004e220801301420b7c098c1310892145a098c43f14990286009844101420cac1d880a1006204c400984410692141c22e81ad0996423c27782f7008a1af407b817d094a045c09e82131d1e0cd42938292876338f409840a9815243d2185c2fd06150286220801301420eb62198a52814304c471e845d099a1104009908f05ee1af405042f786520d54600887b0f0e0bdc2a28cd714190ca62198a2c85ef335c50c4131865204c4220801318a6290c4d082f70657294c2228a46865304c422080131342314c19484c30866293a187c3c701fe45742ba830f04ed0ca626482f7147229c4514857d01fe390c0e042f789fa142c414878705ee28d4536854514490bde83c8a1d16de289a098c13100d6004c22e850705a600c4277809d03890b4e283806b027606b426483ab1e4a03140b2805d078e08de83e8f05062504c616984b10afe00c422080131342117417b8237026215d435e84a082630ca429f8a37146a04c45074329947229c4537844f143508de0d6845d0062004c22083490a0e13bc04e840703f6176c2ef8537046a08dc335827310610bde22e80ff22ba02bc2ba8507012e12bc277855d05ed0b4e09d820e834f0a1c17c4013a15e004a0b1c61d0c16008a009c16303e202dc22083490a0e314c009914108ba06b407b857b0af2051c194832b1f4e01741d883ad034e) (ReplayFast.packedGroup 6 0x146c1da4487a292483424391770915121e0c98f51090e09d2245c44113a9121e28d851f000a02dc1b0446580a21192233c13b17051196403842d08ca38f40178441146e13cc25b857888cb110451b8a35098613cc2bc442d888228e21f8c4ed19fd0f7e1ce839b08590efe1d08fc686172e0c07c80e708f101de355807682130ce4648405180a20efc403844100a20c2c5038109141101461f880510616119422083df000a105c4f285731ca21a1c11244658882285a1f8c0510882286419d84f30616285c1a985fc80a3201c185844108420fc4028810989e60422028c0050872291407f8097093e289c028802e87e30fc41a98a6d09e613ec002867b1d921a1c521909d1275042627d81088867117407f915d093e00c48104421a2820012208c6dd0f810f7e0bb8a1a87bb03b40f8430b887e0c2a1e8c6171e890c2e185844107a229a43558a1487a30e9450c80050872329452243ad882e27ca1d2c02100090c2e1d6874522920f442208a0b0abe27dc27e830b074a00ba1e8c3ad229213cc3a28ec10fc21fa443787ff07da32d4017830b07650eb61d682690e8a00bc13dc4f304f50ed618081cc875b001457083b5075a0cec279874506da1f843f4886f0ffe0fb401783d1196a43d4260837715b10f462208a28876b0eb43a284f30a8a1fa43ff83ed1c7a00ba1d6c3ad088228321d6c3ad0676473c3f087e910de1ffc27983ed0ae60ed41dfc44113ed0ed61da8cb515710ed620b83b38882286a1d6c74504d200bc27c8351074b0cec279851482c31a34388885110a62014710816087431bcc376808b06c10e5e140833d0fc60e5c3e78f9e872f1cdc3f087e30fb23884866438d8c6a18e4295425f84be35b42c88cfb1f9e1ee2142cdcd050a321a1b0c42508420e6c1c6434789321f8a194c24b18e90c661918fbe84970f441ee83df193908760ed830881af092c8698b7a801f151c0078d1d0242316a03bc0d7068e3b2c10e864300ed0aee15d847685af29e41408a7e856f198c3b0429189723f92112c4bd0449097e6d68fd11ad9097628383be849712ec25e8b5e8457392c66b4047869a40c402342258d8e3fac795421d88ce0e5a108c7710ede3d7c2c190bd0dfe125484242078c5e1f8443141f98b66184433a41c781da02f2065c0cb07650686148851081970ed42c28e8904c9024e6ed841119b901e6801801a80ef3f1c10886fe80a31b3408584b709f2385408487e109aa38ca002c1f9100e10cc0d0843300e208740fc8043005e12dc065810b09e60fb440f8e2110421e9441487870a8a28b41038a81000a2cf4180812b0252296403a80ed166a01dc2e28193038e05a488981e704da4832002c4b709e60fb441087a5040e20a43c38545125a1e0440e88050fa6042c27c82950d9a3fcc24784910a1a0b5c09584dd08b201442b6807922ba03cc051879f0caa00140498190819712dc27c8b251626160419d88290f0e218c56d90eb019507e60fc817700e107e602182b1096e13e410e8071086607e41128af7160e2bec279833b07b5089615884b709f20894085822b066e0d442dc8ec90fc213544029007091d08ae15884b709f22cfc3d18a2d067e0fb440e881f1042201471087a50e9644740958a5902521a1c5408075166a03b42e284cf08f2115c24683a1174d08965928b13143e13cc19f84551d922c84875856a843b025c038817700e245240fc40af851a02ba0fcc43300860ac40fc84b709f208740d084f909e6042210ecb7717c216020fcc31915f505fe1b08773203e0be206bc21d1d963f1c32186ed02fe035c29c4033843a3b2c7e3817f0c86183401941c79676089455f4195874a0e9c29e41098986121a065cb2108aa287a054c4b709fa0d6436b80a909aa2bb2038c131075a01c483780710866010c15884b7065208ac3638017049621d2038c25d00e102a67f1810b03f101c6021843300e22db41f688290f0e0dc45a0407180e210cc05480cb0d56042425b853f0d8e1b5c15b8b22819702a41aa84fd08660b7c0e38515021102a602182b107da20843c0906f0866010c15884b704be2cf2038c4330086032c038827b16d901c60658433008601c40ca82b1096e14fc36b80a9226a2c920cac355086604241f688290f0e3b0c7508b068213010c158407186aa13f403884b70a7e1b1c2dd8b7680e32dac0388b68819710cc5a080cb0866010c15883ed103a21bc7f180971625032e21980430562119457d83ed103a21bc7f18b1307da207443784bf157e2cfc25b833f01c617ac1f6881f1c421d2c516892d103a21bc7f188210f4a208c3df848b047608cc540815900f644740dd81bf021215b40ca80ca89170fb440e886f091512fe059848b996a2b8a232c43315f610cc02182b106332cf418c8b3e87eb130c1fa42fb83fa006a108cecb0c7e43ac7e383670e7e19e43408561066a08048b182fa816709bc1af834903ee0842057c0b3015e089c0b243ed89f212fa1e5c36706ca3ea21a1c35319ad0c9e32385431d56466a17dc2dd1f510bbe085848a85cb042c366848a856f0a1c07f915d0f620bec15b428f81da03f407b8129020605920c3c357030d09ee27c84b7090d02f619b8159042a0c7414e409383e602f4049425f879641a2125d0690f0245aa0b7c28705f605bc11390fc84670bfc13881970e6a0ae47e9824b1895)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac400a802705fa2f3413880e705ba1c7c145802b1a4a0e6c23787d502a209ac036829a80570a54028800d01e6005401387270d620bf45e680e704e23e5c16d8fcd21d60b9c07f804d08f6118408d806d009e0202013c0970d6209c40158bcd01ce06cc013402b88c203e4185813f08f5009e13886b106c6009c0a380ff09c61192013c3630d622f3413882dd004e349409f91c30616006c03687ad04d5009e1b18271068a457407f811f201e11ec0159142802b003401a8301052a014407986b1002a2f340d98c551706118407c830b05b6051423d87270062436433a4015801a00d418082fd052a014407986b106c6039400a8b83028e035407f84e300e643cc23d871f0e4e0e6c2ec8026802b003414a80510d6200d417e830106c6410c00a80ff1dfe1f5200ac29500a2003435880f3006a0bf418080e501ce3e5c16d80cb06c6410c19790eb0e4e03fc3ea80151a4a19b4173825b050a013201ac29500a200343588043020203a4021800d052a01440798363068a3e2c01a832f201d010e14a8051001a025c358836301fe2f3408f80430586410c69280fa827f349423782c281f706ac23d404d809a2a1a079c005001a32940ba40e988ce06ca073c6b106c6141c2658377061600c40d984951d3103961b180070fee0cbc19280fb220e0b12054c441144d013e1b182af207e3cb2026ca7b01522a42021c345018a031c11783d0801b0a54028800d00860134002827104de0d1404b8307170e11fc87586fd051645741b18bcd036600ac02784d101cd013e138826f068a2e1c5e681b306c60e440278f2f028d00ae0588bcd04e209bc85d808b0cca00aa027c39104e209bc1a28b87012e04fc6708ed5009e199c1fd404d809a001201ac55b068a00d413082670c82077c35c81cc809b025c021847f052a014400690eb0dfa0d141b184b705160394268803101960f2c09d836508a6156c0ff808b0d7216dc02640e7896e378a072c33101160c7c2a440d585f61fda039c6450349013e1b18345179a442c08f8b8703660594072826a809b05c42b14035865e09e41db402b82661afc0c4821907b10036002829500a20034063915d08ce0f3a006c00d0009009e1458022801b00d4021847f052a01441b1800d1d963f1c127864b068a102a006c035008611fc14a805106c61b540b3826d02de1bf4403915d01fe0a2c00681471706138c1e7802722ce05d2013c363028e138c268807307220ebc23d8f2f0d7239941db8ca8801b010c25b804308fe00d414a805102ce1b540b7800d02ea0e2c76a8428801b010c23f8035068a0a5402881670daa05bc013813f0dfa0a2c07f915d0362102426883bd0722066c01583fb1eea0032015c1db01d2121c16184031fcd00361a2816f004e03fc403826d06c608ec14a83fb1daa01bc14480e71cfa0b847748565228a0032013c1d303b2351a006c3bd03620fec76a80d502d200ac0e8800d004e01340278d04801b34dc0068d28804f009c079879f0f4219543fa8191071236820b4ccaf18ba32c464f8661086500ae6888de70056376a0b3d14104f900d6002829500a200d40b38bcd0945059e09d8035852a01440c6804308fe0d14248915d01fe00d439f85091d963f1c7d4828701421924325918f02ce1bfc11c86a5042100d68ae829500a20634248804308fe0d8c37e8035170609941e58073079e04c2039c199010601ca01ac04308fe0a54028818d09221bf414580ff22ba0d141b18365006a059c0fb8e8302d2098411882d9058900d614a805106c60d14021847f031a12441b28ee90dfa0a2c01a847f04ca05d41c58391090e350c1fe4035852a0634021847f09a20ef41c8840900a20d8c1a2849106ca3ba437e828b01fe099401a419b8da200346114035836208ec14a8dc51b7a34c400680351aea0e240b887ef004619540cd8fcb1b35124689e816e879711fc1e544878b6216f4011418d831a04ec14a8051018e45745c183cf0009063614a805106c6124407f8097052a0144183811f0fee063424b42659eea121c1324491808611fc14a8051068a0d8c07f8097060e0d9408f8f911dd20984248826688a72f3436a8227060e378a1e5c99d09a2358470184891c150a1e197828707950d96197836487bf1174229840307bd1256202837a8923403c0ef448784c2398472f8585076d10a668c84291c05010e14a80510562010c1e3c363078e2f340d986d506f5088e11182c288cb29d4161444788722912219c03516b906be73c81ae80ef282c22a8af480a301dc0288421888227ea20ec5270be10f0e3de851880ef01dc028841c81b303647e883c2883b110450743d187b243ba108c4e904210d860518360857f042c366848e84f305c415f4211883a11ea03bc46500a2121c1a280770422004c1b38ecb1f8e42f42c181fb0815084603b8279068a14241b3873f1d963f1c85e85830bc2102c43084910422372a03bc433084201dc1e8800480ef12dc27c80770a121cfc2208a3713ce28d400284f3181a207440f88051c42025c8ae80ff18de287434390210d9a042c8d7443380ee00bc0218bcd0a121cfc8ae84331d3202c435c84468843108404b8275241a0c1c2208a1d23922752248c043068a12c407f849f008a3a62243c46500a2121c246c441091710fc5194487a292122c24384411439122e0c986af0a3a) (ReplayFast.packedGroup 6 0x13f41aa8ec30fc21f8c3f4886f1c421ffc80d86bd002e13cc329920707da12c434382b102fa117408b805d08f1005e220804f01aa3b0c3f0886f006a00140388073004e01dc00b8a6d00ca111a00bc4fd20361af400b82b10152111a06ac441004e0014038804f01aa09ec158845d09e60cdc27d83ef14de01942658a47211e13041ed8a2881ab001403b844114e103061b182270346396424982f880ef00140388021004f013c0028071006a009c03b84fd1d861f84437901b0d7a01cc0ba80a98a0e0d3c2534073818a1b52013c04f056213e425b807706aa194c039804f056201dc27c8ec30fc221bc80d86bd0fc61f3c3e182491a5a0cdc77b800500e200d410284e1088242bc1a68005095a27bc354808f009a009c2f381c713b501de002844101c9014624f81792139013e220848d00a2013c054800500e201dc2608a3500ca28aa03bc051067e13cc02784fd0a16207c710874b0d0e038c2f38035000a01c4246834b01521d140068a3513ce019403b8271018200bc2658c7708ba11d47848133020103066968233143901de51589e713aa0294046807f02b231ca028c1b7000a01c4010844100a101361ae8197009a428c05a80fd01a90146027805100ee00140388a37143a0fa41a6825d146a41a426186870ab101de028800500e200d451b83e918a6031c062845b00ba044c0d94051809e34b450e84b7000a01c40068035146e0e644f3834d008e116c30c8051011e181c0a7804d13aa09f408483c11b0d01465198a37096e013c51a90690d8e1a1c388846910a1013e002842c809b0bfc15c854f20bd00d6026804f018201dc220835500a213f40028071006a28240548653140e130403289fc81830e940264077806a1082027c005006a1104505404d809a013c01a857300ed013e027804d006a01de22089fb140a3a6c4f1404f800a01c48578441006a27ec13d8a08809b001403b8035888203040028071009a13f40288537009e15cc07380e90a1612c42608cb510e621ec71087871d8628dc01a8a2a81d313cc1d68a3681cf0e94060404f8a6e001403884b707da13cc1d28a37088e01941718417009d0306026835b00a218f4060887b0f0e3b0c245404d8882013402880e7000a01c451c84fb06a6059c0b48a6f0982019452340e7800a0392026c441000a01c45388a39009a0fa407380ab01c9013602883430fd21ffc3f087d30fc60d4c1a6800500e20fb426c84db01ca10e430986b3148e29bc171917305ca27d4514912106be0132054c4f309fa0fd201ac33f05790016002803521d6014201ac00d000a00d42208a14806b1154002825080270d9c284873f0dc206e474c84cb08063d642c28f18800b004c0bb80a9000a43ac13491491f8e03a41584005806a004c28480a90e7e001407982b108ba3a642658405034903ce054827b006b11040bb803481d31af413d8441056a28245138cd7210e0bba054c0a904d2004a054c509015203a482d80f281d3004c0bb82b1000a14242468f4100ca3f1c35e844113f628740cd80e881e7110451940a98cb21232009c1770025013613f83f080571af40bf4013802600ac0798fc71d8a00140ad80a90a1213cc39f845d1d3210140d284c909363ea4063804d0d0e07042208a2482b702a4284833f09e6001439f8ec51d3206ac202836d07c60f7c3f185e71c421d2c34384250266213a079c02b002613cc15883ed10521e1c1b880a9888228d2015c013200e104a009c013088229b2009c005098600ac0db80131f8e3b1435e80a905020d442dc87e10fca1f4c3c082d50e22040c3438fa9018e0314026c45d07be0b82009c0131d8a02a414083510b721f8c19b84fb0882056c4f9804d141100ae0158073888200d2015c02b036e110422383710986001415884f90e7e14247e386bd00e6142c26a87e10fca20143d28781028a0a3c38880a90d0e1bb43798211011645ca039c4f90986001440e8821100a1e943c0828f0e221a1c10884ef08ae1184247810300e6059420684d0805706dc158802b08822822015c337098600141a980f319ae136426d87e10fc611043e98447006a0b9417180a913e644847e386bd0742154c0518297005506de2208a36834b141439f8e9907be36140d2847683570d4c36241a581da1a1c18a419b903a0a041ab810b0f11066635e82ee8323206c2428c5f1a8206dc69c40658b7e0b6c1c884cf07160fdc03283cf1d8e16343d7418d84de17420c4c32318ad05c61608fc682df1b7c3b4416986a6194a079c35301e5059e66b8e352095051625e82be827f13fc1484131866e3e7a08fc05115ad046e2d581ea821305646b741018e9e371a07dc33d02b23e7a07cc3d3239d03ce27c84b51d9103a627c8a37145613cc259850a81cf10e452340e5887e29aa06ac3230271032e0e78eca80e711e423e8461073a0592036c74308061272027c9f103aa27ca026c4d909b64482021cfe306e616e201ac43f14d100ae28b90b30211009e0988e2b02e9005620c866a801b00148a08005052a01445e680e9052a014400680f3002a009c35883630056051c07f84e322ba43cc23d841b0e3e1c9c1cd866b05160542015c0f3052a014400683630d62005401382fd179a039c138802b0616046c03680351a4a0e6c07f90f30faa117c0a8826a806b03fc23e402b801a03cc14a805106c6)) (q (ReplayFast.packedGroup 6 0x5dc0ea8d2d0a060ac40b680c700320a640a085c10c8a19ca00cc3590e0a1b241828761037a0392003c035010a0b7c003401184420a2417082870b4e09ea004c2b1004e0df2003c035000e41bc04281a70442011c0bb8127060a002401386fd1af237942a080cf192a12ac74f8d9d036a37ac06d8427077a144c6ef4009a0d21cf4283800900223f9c1e685928023164c283808520d2049c00882ab1b661cf4055809880230d3439e8db3008a11aa004c221060a05dc834834d0e7a04cc15686a1001239746508589019a1a7a004c50708ba11c414984ef0952017409e809f0669001e0bb800704420d3400490a1004d002683786fd060a36d2003c0bb000e0d3400483630fae045c821904503da0884023822106062fc45f78d6d18fa03a403d83a501ce0da416b8ee2801308840238303017e096a003c34d010a02ec0b685070442011c0048011000e12ac08d83050782170400c40118442011c042805300221cf481680210c02101c74c4053869a11fc85081b1010a0c140728d6d0236352473c8e850112037c0298da90aca0ef406b8dac8013011c0d8847f010a04f408b8111001241bc18280e51ada046c73c8e850112037c6d48565077a36b402b80d68013011c1a6873d001212ac08d8305028241a429283f48237046c072416d8a0e1cf41b1855b0fae0444110834d0282011c182816d06f612ac0f5838302ce14b423184ef23de101a0b6c34d0e7a07f42bb40e583c2078c2558384806b021415f832d006a0a1420c82b501ca0acc196820b006a0a1419b81d10a060ee41a881a104da05b45ca82510fc209c42e0886f087a0764266858f02e506860d0820a8773074419683b9063d06860d082d3886e0c6a159c1d1065a3bcc1a540e5865a082c01a8269060a3b2c7e390eb0c5a18fc35e834b241a0acc05f80e505a6113413644199a5a0744198c37f1f8d019e14e806702490216016833080f3020c042805d044e01e220bce2903a9104e20e8f6288170a44404828e86530cfc769874d0d1a13d418841a18342110c19441a18c2e02dc21e913103b105b621b831b04420a140ac820300f606c4052816d069609d405f8c6b1a0233ba0b6c443065210f487581d102da0c7c06c85a7057d05b603281d881b30cb41108285066e00b406c827102da10f40ec85c30ce503660168221065a02cc136828504a2056403d830906e21f9c3df81bf037616440c280d882db18b4323865f03a1054e1b1834902da06840a943fd84e63c2200fcdab003e34aa1adc3fd03be0d6c0ea43fd86aa0d4c0e343f59f423dea1f8c19b034a1a340ec43878a0e0e1a1f7c1a5036e1b2416c405b8672016c1b64207853605fc16c8207045d0fb61108288868f0d4c0f783470a2d0f8e32f827a87c301fc2ce81be87bf140c1edc35520a90c361138d27003506a618e830d0352091a1c6c38d0ec9058628086c7097a05821ecc6bd0c41036606c8cfb01850f5612e8159050d0f4e6318d570246347a12dc25b06ae361c08f43d1886e074a1e5c365051634b40e643b7886e092a1d9c331041617b417e41298fc61f9471087a5025203b40f8859305fa172410543af816e185c898843d053508b6191859881af359c1164005800a035a16bc00505ad0b3e00282ce875b0014299401d800a00721d2c00519d50e6600288648713001473b4377800a2ca21b9c00511b10dae00288a286cb0014510435d800a280a1abc00515610d2e0028af0867b00144d84331800a297a194c00517090c7e0028b88863700145b94315800a28c2188c00516e10c2e002897085fb001452542fb800a131a177c00515b90b860028af885b7001458f42d9800a2c62161c00516290b060028b2e857f001459842bd800a2cca15cc00516ad0ad60028b7c855f001459c429b800a2cda14cc00516910a5e00289068523001455a428f800a2c12145c00514250a260028afc850f00145864285800a2c3a13dc005162109e600289ec84db00145694267800a2b1a132c005158109760028ad084b7001453b4259800a2a0a128c0051551093e0028aaa8497001454a4239800a2762117c005151108660028aa684230014530420b800a298a102c00515d107fe0028aea83bf001457241db800a2bba0ecc00516c107560028b4c83a700145ba41d1800a2e320e7c005171507360028a64838f001457941b9800a2b520dbc00516c506ae0028b4e834b00145af41a3800a28fa0cdc005160105fe0028ae682f30014561406180de01841fd41758c2242520b4c6f11d65059e0a883b704cd056e87586ee82273ffc18d887a817300145608b4b16724124572409988d6026405c4109800a2b0c5808b6100e22c62080c32904960f841ea8df681f331f40688cd081e7033c68340e9800a2b0414c8afc81cf00143e6404f800a013c53140e5800a2c3c5988aa9066e081a071c005023e2bbc5748add15e213d418840d5866e03e203bc0050b3d00b6002802c80e30cfc1b5875d09b60e5a027c1c1144100d6002820a804f001412c401783de187a006ce1f10a2214c43787cf20521d82002c017001a00140388035004e130c2608441142e01945084027888201dc027802706aa13f400b800d0ca6286203bc00500e2008401a404f800a005c00683b2806b110400b800d04a1009e2208017001a283a00bc00500e200d4027807301aa) (ReplayFast.packedGroup 6 0x9e41458073009a02941e7822700ba08e409c839d02b20c9409d804b04d601d40c281ba80b70c5414583370062073400a83e90a020f6c35e82a904220f2c1aa804304f216b411c811302b20214837820b00b60bf405280650006023403f8c72802b0c5401881cd06aa010c13c828b066e00543a2873d08ba140c2838ef707b613bc31686bd0226001c08c8c53095e129c06380c5058e071422d80c0802b082c18a8031039a0d54021827905160cdc22e801500b60bf408b8111023201cc00d801100ba0e742658476802b11741058315006207341aa804304f20a2c19b836d00b61f8417e886f047a140c32f8085203618b435e83630a0e1f5c039817d094e12bc063805d09960e1c3d98e89075a0c6400a8138806300c4040808500e208e4284804304f20c5414580910d0e1a34108837909ea0bf4039843b000617142678e2b071603f402e8165010601bc1ff40918bde0c548928ede810343ac0214071808643ac0d8804304f20a2c13e808100e2082a040c1b10122011c1848d8680e309e40428315086a0bf4817828b20ae08442f78159062a1f0c3e7821518f602f418b868701da43dc71587e700061efc1f0404384f20c54145835d0a2e1f844378cb5039a010c0d8815904ea097c18491490605010e18a85170fc221bc65a81cd0086021418a828b06a605dc1058081056208fc762821106ca1a34038408182ee082c1458315068e17ac2fa85090a2e1f943c087e10fa61f1c1a9836b00aa08447a08fc706fe0d9202ac1ef0d1a12f417287150e2215a435e86c10a3245843de862d04863c2c02a8f8080870c5414585170fc221bc65a81cd098a00c60bb820a802f0654290842f0c7614c2006c359056d002e25e86c70a020032001c29b001606dc1aa82cf066e335c3f0886f0006069412480d50572141c00b8cb50a060464629817f0ec2111416386bd20fd000e16781a30442002c0db835519ae1f84437833700620b6402182b90a0e386c65a85030cbe0214003817f0ec218b4265845d20de0d8c35e8293094a3a240c681790212385c34381ab00e6000a018c2cf001606dc1aa8cd70fc221bc06b800b036e0b3c0d1822106aa335c018906f03b21f9c3df8233016608bc046817900f6385c0ac81bf035606ec2c880a5030a0202018c2cf001606dc19b80da8017002c0d280dd05b20b3c1348fc706fe0ac2005c2cf01ba0b641a881a304420cdc8e787e10fca1f4c3c0800b200e0a047f082b90a0a05a43828e2d02063ea406380c5058e017410784b10e221a1c1f283f080170b3c06e82d905020d440d18221066e473c3f087d31fc20ae406a83670062141422e84ef0fca1e043d287c70e0a05fc906800b017e037c35e86eb0de238b410381031f521bbc187838109621c4c2a985910d0e0fc40f3854b008d037e22e850522c2085c3168103022e3c2c7cd8179094a0d242ba84b10ab903768a481a501aa3f1c37a84d1000a378a06dce1b0109035e65a817e81ab1c140d180d503360c24182833701ae06dc01682491d860ae43f0886f06be0464281865f196a0f6c316817f0d7a065c138860281af03540bb8705060a0fc476280050b2d035611081a2815b035470680ad1c25035606a87070e1a382a06ace0f0e12381a056c70b1c1102ae2ad81668133041414180ef08b20372044c08903be0e64177868d0e0a0cfc3a28295239e070407187e309b61f3c1cb805907ba0d5a044c0991d8a022204cc0890d1a07fc25e809910b60f5a04cd12303bd02261ae81c7067e077c76182490fc607fc71085070fda134c71d83db05de1af408c84a7087a05fa029c5070992129c84e8449041d01461a88314808b0cec1a08264806b1d14110831506ca0cec1a883690fc21f8c43787d31c4200d402281cd1fc600bc779835d015a0f1c13c880905f9011613483670a12416c0c9816f005e0d7428e86af1f8e042c35e83a9076a08e201ac221062a0cec1b2835106d21f943c087e31c421f0c3f088050fa61d14108801122ba03fc051803504f2202417e8bcd0162014422e8045005e179c7f0831d03850146284873f204213bc34386b90d4a100c1068023005e1bc4215404589d211748b9802f0346042c366813e806b088418a836506a203fc8ae833b002202dc05682fd06ba483427a875d201a1a1c2f3914704720c1c11191c880330abc19b828e802f06dc0d2829b1c760b62004c1311c9216e2003c035000e0022008c315039a0eb41ef4009862a41a4343817706ca0d44004906f075900260bb81cd0a06004480d821110f61aac3c380088023406c7f4887b097a1e1c1f4829f0013335c1454007806a021400382df010a00241f6906f052a011c161817704ca0d34182801103be005c1388018802f03a412c8cf100f6031c8228c6c80230b0c0ea82990d92005a004c0110442039c0428177074a41bc182804500a2014c0044057886e0c42029c28119ae1f9c3cc87e30f9e014c834868700b203b42c980a301a601f421b81aa80a7132402980a30b2603b402b405399ae1f9c3cc80d300a6015e1e2822a80a701d40768123023a343409d83d280a30a041d28cd70fce1e643f187cf0fc21f4c1a68cf70d0e035407685930146034c03e811d1c9e009c02883ee808b08840738085057a0b041548377087a0b6421b80ab05b500460bb906f002100661408221008e))) (q (q (ReplayFast.packedGroup 6 0x4ec19184f681b7064409d80da821b01ec166404f866e0cfc196402b805600e61db800c80570c0c006807b005600e407d804f022631f413a8203086e08140868c8302bd044e0068d011efe10dc2e9820481f7016c006404f82020abc0158039051e0dc43f187cf05020064027826702b203ec14e868701da0c4a027c10106c600ac283800d00f6023c1818203069209bc0fb810d17e631f4027852f05ed040621b800c807303cc006402b801a023c32c80070e8a0c0c158802b01ce0e6407f87e110de03cc0068fe302020cc41e8402b8cb2001c0068113007209bc0154113a1d619640038745074a03fc3f0886f01e63f8c1e8402b84ca03a401541118372093c0ac827a821b1334004410b80fa325a01bc037071d04262698ef6818332ac0608dfe820f031c03e812a820b1a341124009855e00241884101886e0a3a07fccd706d20cec142403986c60964006807b17e631f407f8349016607dc41d83350072315207fc28904b2099467d8d8681eb099c12e829104da0d5c27a875e81e710dc16d40ef86c643440fb82730692054c38d40e7886e0aba072c6990d1a0cfc8b682a2812308d40fd82ff029e0242054c6bd015102260e7827b0d1a074201ec08903b500e601c803d0459038e0908cc080671e6c006400984ce00cc07182db00220d4419d87370e0a0a3c346828106da070400487e10fc6134c26d81570fa61f647108349077607b419481d30bce0034118802d04e63f1c137824b0d7a112c10240e38066099c00682c906760c2c06f820506a6218c3f087e70fca0d2443787c710061e643d28781196a02fc07181d3049603d4762828f05621d6c71b868d097a13fc26b87110e2a1af436586c10a7645843168245048e10bc79c81f50785038e65a80bf03a63b1415884bd00f6332c67380d281bf02cc016403384ce0034016831b00220a3c32c80070066074c1aa8cd70fc221bc06eccb50166081206dc0cd01a2313a043c0871f2e315422840d785de32d415e40d5877a168a065c3bd05f5000e2188002818f12ec00140c18792000a038ce8d00e102f619c82a8815709c405540af86be0c32050c27302e902461af816a811f00b4006408584aa120c2408d508103352c12a84851b8501f603e800280ff03cc63e40738202100400140719eea3de4130406f8746000a033ccb504f5016e21e800280b3138c23091e48087010c01ad0eb001a00d401340438086000c1658073016a052402940519916355408e8d32809f0d8c09d90428087010c0088304809b0f5410c40439b6e09c418383bd011a4854006403584420c12018c4d11919009e0138106805719fc1574029851e074c25e868d0b2d0056277809d028d004e1fd82e700050046110800d801a025c009801107d1004e00a8269002500460099007001a005435880ff22ba0d940858051002600441058345062a0cec1b683670fc21f4c16a827f1f160b14180857103923bfa00ac0110416003400a80350051005618a836506a20044105833b001a0db43f18e210fc220148ae80a304220a9c26984d509ea0bf48a082790d460d740068145002900a6042820b001a17bc1d9914104f1004e0e68013010a00441058035001900561e382b080270c5433e801104160c542a283648023201c006c00d01ee00440e68503002a06b418a828b066e3bdc31686310c7a02141ae81f704de1442006c315002207341aa800d002a0a2c19b836d0fc221bc009820b02c600c2009c31505160cdc00881cd06aa00541b687e31c42140c77b81f105fa003427a8daf240e02143438c7707d20f2c059863d06b90046006801506920c5414590a10a12082c008835d06861f843f187d31c42004c0f882fd1b5e021411f8f4107d23f1c0cc836480270c54145801506920d9c284801106ba0d0c3f287a50fc638843e787e1001a4284105873f00260bf46d78085047e3d040c983e90a3e00a2009c35d06920d9c850820b00260fa47e3873f0db21b8c014c0ed0fa60c541a987370692080c145833706d60d947e4828100b2042c19a8187053a1a3c168812503da019c0c580291fb604bc3d44011802a0d24284800d0e7e06b418a828b066e028419380cb010a00ac07b81330366059408180110aa20d945d78181239e13bc20a8129096211d2008c011010900ae0f88011886a0bf2006c015035a0d24006820b008613d417e81f101ee004439f83670a1200ac1ae81f703660dd2015c0150422003410580110a120d9c39f804309ea0bf40f880ed062a0a2c34681ad06920cdc1a983430fc21f8c3e387cf00b20a841b2831d04fe3b1419a83e90a1e12f4015855280230054006820b008613d417e81f101ee0c542698211035a0a2c19b81cd00220aa477b82b10a0e046431e816506b9010e108800d04160a2c3468315240e21b43c3801506923b0c294804f06860734076835d0a1204e405780a0801b084418a828b066e010c1b28177039a41a41d685030d0e0032021c211009a021418a805b07d2010c0bb81cc80870d5483486870085016e18a828b066e3b1470d81cc809b0b7c00a40438a021b1c25e8fe8806308f40424015862a0a2c19b8031039a0d541b687e70f7e1f8c71087cf0f8600541f4850107b61af477b862d055208441e5804304f2016c02682fd1012082c1a6808f0bce04ec0a1810d04710136087811506be) (ReplayFast.packedGroup 6 0x17541209161029a0024101801f06a603fc3f287810fc638843f087d30f8e0b4c02b85f500aa102a004c0bb001600340008ec5074205c481b80a3079e034c6c0807d0b86469a001c0210016023c2848f41012e05dc00f80bb06a603fc3f287810fc638843e787e110061f1c76282b100060cdc04c800902e200441b9826d04ba1fb434684ff097a135c2a987150d7a1b0429d91610c5a091c0d4842f03ea07cc15083a701e2005a008c00b0a123d0476282b1000209cc17180b709a20e840084009801600342848f410055000e01085e70016003404785091e82025c0008291005a002419580028043002c006808f0a123d0404b8177003e02ec1a980ff0fc638840108029054e008c27a8291001200b6171805a8053002c284808f1e8200340bb8ec505620004136831f04e612f4014802b886e0022014c65907120b8c2688dc68047002c2848f411d8a0ca471b825d035a0b8c30b8171199a134400280c0804313c4005401f869600f408f4011827600a2005c00d005a0044010800d00160f42008c00b001a008c0dc81d5002209ec19b801f039e0cf4016865903a202241b887e30fca38843c080010e9206c42f385f50bd600ac62982b1097a154c38a86bd0d961b042c8852b106e035403e84d100de02b46568e03083a3e72015c1d5005a02ec015862d089a071c02d8257232d00ae338866b043a07742e1810a8047002c00681d5002209ec00f81cf005a008c1ad8cd70fc61f3c710802b03a21fb471b8001069213d42f3827301ca02dc0e9402b80ee0032011c0df0019002e00f800b001a00b401181db001a0a6491780bf0c7a10dc18f844d00420022011c01f00160a640068011050e0cdc000802d0a06065c138835f0cbe0f6c31686bd04c641b4197813b05f1002e01180fb0016025c1448001003e003401685c300620cb4346803900f232dc015841307260ac201cc00d005a000401c835f18a60ac408281df04e2065c7b54039812a027476380e680630034018802c8017025c006802d001600c601080e680170004006802d00fa170c03a8289065a013c346802b0562058408e800a8057003426480730722039a011d0f905620dc43f0886f0232141c07d83d9094d007e011835b003e00c4015808f20de093401d81d104da0d2c15a831b067214041b787e110de1d8c0068039014e1a8c2f3862d0cd500ee006801f006200ac110803b0522385c147403b8062007c011835b00020bfc0d8808f005600e412682b1008a1c1401d81b9245e0d5a01dccd70fc221bc70b820503a60c2c1a385011b621d8c2fa85eb0da61b3c29588370ace379a011c023011d007e047801f004708cc000401f811e0034032807d011e008c00f808f20de00ac018800d00222adc1ad836f0fce1e6420886e702aa02fc1b080d2803f023c015906f006200340088ab706b60dbc032800105fe1f943d2824d0562007c0e38107018e01f46dd8103025a1af424482f5031203b4744819d02723d5402840398b820002018c08f000208cc0ef800d0056105c13240238002170417f84110e561cc4356846d08e2008c191828d027202d41e780b1022a00c2011c00106be0a9417882f3033e043c011808b079e108a015c02b001900c683580ae8057023c015861700020d2405b827301420242015c02b011e41bc05983d1006210dc917831a806310dc102402b811e0ebc073401fa0de08cc1a5401d861e33343878fa8800300440008031003e09f40108275003a04cc05280fb001a0e44032907d0612010c15880d9008a00ac6bd80e9009a0aa4088402b8002010c05a86950aa205c402f91a6803f000404780fb00ca082200ec08f003e003400e800101f600ac0328308805733440668d06803f0074006801f0612063a00fc001006203ec032827c803b000407d8031007604e419180a5027600ac1ca804b1a02007413e825300ca0c24780907d0069007610480010062029407d802b081a13a41ca803b0096340409d8139064a0c8400f84cf003a0fda00fc3eb00e2007c8478302805704ec000803b02720c8c01880fb18aa00ac20f84e901d606cc13a8039007e10142ab403f803a004a01cc039001900ee00080fb07220004047841f080a1394212803101f6019407e80f700ba082413a866900c2059201cc30901f100c600080b70056109430b808e805700041c880fa805302140404001802200ac0008c530232040401481d304d2113c37a8309202d00a6006810100020064157802b06aa0da43f0886f00b600a465a82048053140c1578c53018a02a41ed401d8b7e023a000c00d056200e403d80010612007401d808d018e00c200ec0010612003401c807b056200ac14782af00120c4405e820302b2007463e8c6d04ea011c014401d80720a3c000800902b2080c18882b1001a0abc05e801d005636047898cfb1aea3d7413a8593005300a406c403b80720004184800d00f6082464b803b07e600fc0248063018500ee6ed8093081e3c4c1148de880030ac4015800105120a3c14b870520de4524142827b09ea0cec1aa8dbb0d9e1b4c0ae8b4708e617542f985228003023c0808019055e003401c807b056200ac83791490636074c2808dbb16de3bdc35e87e10fce18b443787990f7e0434051922f01ba08141338159037e06ec2c8818501f6133c0bd80db010e00ec00091ab0272)) (q (ReplayFast.packedGroup 5 0x447d48217002a083c11b806b00b9004622e850709de0d9c09d834f013e3f1c11b813501c1003e004800300b60884182850708ba304c277800f07a2039c1108009086e00640088e3b0621003e202834f00a5002e666815b011d0026000808f0cb2000c003822100120b0c144800f001500261108003002e0024007801a8013000c1cc808f0cb2001c75087e110de035c00582210011006e00482e0802f005c047806500fa1024138823b0b8206c438286591b6e373464381d7039635d46cd85410ada168441b88351ce2195401b8fcb1b7a0f9c6e24017811e09c487585c10ce619d431685e70006023c32c800706760e941e8810908e5003e04780010b82000c83790eb032609a47e3802f02e21af4007801700ca0e6c00e8012802f02e41be80f2801f003c04740098002023c144800921d63b2c0c9811f0c5a02fc2268291001f09cc0fc4009811e1964164800705120cec000906f04f6473c3f087e310de38847f1802f0a0e132c22e800900ce140c316811f07b609c435e91b107f21294007827701dd003e265808f0b82102c032800f07620102005c2c900161f8400d83a519ad002e047800b002e0f42005c7d310de15bc1ac800b0fca335c00dc0e7011e005e032805a801f11740128f091d320aec6c2400b811e41bc017845d0996141c1ac8281067e00042e082c90fa2003c076847908ee1a1c7cf8157001601941ce83b1002e09c40d781e70e320fe4149801b079e1014748401783d6079438c83aa8017023c22e84cb08f21a7435684770a0e00042e0906f002e002c1b1827102a202ac33785d71336176c748401788ba132c23c86ad08ee141c00081ad069209cc199839f027208c42ba821b094d003e3e887a5011e41bc01784cb0a0e0cfc000870505420a74347868b0296005c02d8021001e09c4139800b8172002c9178e1706ad00862818125025a040c06584a7102a1af41c640178996019403e81250206084c0be806d0b29003e00b813b001e04cc06880e319a5003e03a800e802f01d401984a10266033c0918ce28023000c16d400b83a6081491782ae80130f8c14440038016000c875808e8007002c04780031f5204540878009079e0efa004c00b00063ea408180970a12023c7a08177003e003476282b1000205c400482e905da015c25e80e706a603fc3f287a5020e04ac2e18075002601fc1fe81e680133f1c0054003801a000c073800b1f8e002c284808f1e82000c14c8177065a025c144868d1d8a0ac425e86bd0e2221643cc80088007002c284808f1e82003404b8177003e0d4c07f87e70f321f843e380bb000206c476282b10042000c22681ef0c5a) (q (ReplayFast.packedGroup 3 0x2c7d44001811e00240018221060a003c0138c13000e3f1c0019169231e004c175800106ce00442e182730656087c3494011a41a04ec38782dd0002170c1b38509030608040f3869301c2020c74e8f51026e01647489131080d001e04780090cb2000c003874504420c14007802706ce14241588c131f5202ec00880c5012a005404e809b003e2ebc763833501ce0d2407a8371089a1f8c31687c322c2139c07986bd06fa0a3a008c221011e000c004800f060a009c00080110192004e00180348023170c6c0806b00d207a40f383fd0025003e004822100060c14609808f0cb2001c3a2845d0a0e016c264800f06ce) (ReplayFast.packedGroup 0 0xd0012000c1108305001e009c000800509a201f46468ccd0e1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31558 : (runProg 6 (evenMask 217) (s31558,get4 s31558 0) p31558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [12] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h40 h64 h72 h76 h78 h79 h80 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31558 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1091,(R Z4820 u72 72),Z1091,Z1091⟩,⟨(R Z1870 u104 104),(R (R (R Z6489 u24 24) u64 64) u128 128),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2762,Z7778,Z2762,Z2762⟩⟩,⟨⟨Z164,(R Z3990 u72 72),Z164,Z164⟩,⟨(R u29 Z1255 29),(R Z5364 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R Z6822 u24 24),Z2197,Z2197⟩,(R u113 Z2934 113)⟩,⟨⟨(R u106 Z505 106),(R Z4428 u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1454,(R Z5612 u112 112),Z1454,Z1454⟩,⟨(R u45 Z2394 45),(R Z7096 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3050⟩,⟨⟨Z933,Z4615,Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5860,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z7527,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1131,(R (R Z4844 u72 72) u112 112),Z1131,Z1131⟩,⟨(R (R Z1974 u104 104) u110 110),Z6564,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z2781⟩,⟨⟨(R Z244 u77 77),(R Z4028 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1330 u28 28),Z5405,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2232,Z6849,Z2232,Z2232⟩,(R u106 Z2978 106)⟩,⟨⟨(R u12 Z574 12),(R Z4495 u112 112),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1484 93),Z5676,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),Z7181,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3092⟩,⟨⟨Z979,(R Z4696 u112 112),Z979,Z979⟩,⟨Z1765,Z6004,Z1765,Z1765⟩,⟨Z2650,(R (R Z7596 u64 64) u128 128),Z2650,Z2650⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1169 u24 24),(R Z4864 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z6696,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,Z2817⟩,⟨⟨(R u39 Z316 39),(R Z4048 u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1356,(R (R Z5459 u96 96) u112 112),Z1356,Z1356⟩,⟨(R u12 Z2260 12),(R Z6920 u24 24),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3002⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R Z4536 u96 96) u112 112),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1509 29),(R Z5724 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2526 49),Z7314,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1017,Z4716,Z1017,Z1017⟩,⟨Z1820,Z6064,Z1820,Z1820⟩,⟨Z2672,(R Z7654 u24 24),Z2672,Z2672⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1195,(R (R Z4895 u72 72) u112 112),Z1195,Z1195⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6767 u24 24),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u40 Z2852 40)⟩,⟨⟨(R u65 Z440 65),Z4354,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z5531,Z1392,Z1392⟩,⟨(R u45 Z2312 45),Z7039,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3031⟩,⟨⟨Z905,(R Z4570 u112 112),Z905,Z905⟩,⟨(R u93 Z1592 93),(R Z5781 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1036,(R Z4798 u72 72),Z1036,Z1036⟩,⟨(R u40 Z1837 40),Z6385,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2720 113),(R (R (R Z7704 u28 28) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R Z4824 u72 72),Z1105,Z1105⟩,⟨Z1924,(R Z6513 u28 28),Z1924,Z1924⟩,⟨Z2769,(R (R Z7831 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4000 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),(R Z5377 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R Z6829 u28 28),Z2209,Z2209⟩,Z2947⟩,⟨⟨(R u12 Z521 12),(R Z4450 u112 112),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z5638 u112 112),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z7111 u24 24),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3055⟩,⟨⟨Z945,(R Z4675 u112 112),Z945,Z945⟩,⟨(R Z1734 u42 42),(R Z5866 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2615 113),Z7535,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1137,(R Z4848 u72 72),Z1137,Z1137⟩,⟨(R u40 (R u39 Z1984 39) 40),(R (R Z6600 u64 64) u128 128),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,Z2785⟩,⟨⟨(R Z269 u14 14),(R (R Z4032 u72 72) u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1337,(R Z5410 u112 112),Z1337,Z1337⟩,⟨Z2238,Z6863,Z2238,Z2238⟩,(R u106 Z2984 106)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4510,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1489 93),(R Z5693 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3099 u128 128)⟩,⟨⟨Z984,(R Z4701 u112 112),Z984,Z984⟩,⟨Z1789,Z6016,Z1789,Z1789⟩,⟨Z2660,(R (R Z7634 u24 24) u28 28),Z2660,Z2660⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3845,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1173 u24 24),(R Z4870 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u40 Z2044 40),(R Z6719 u24 24),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2828⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4290,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,Z5477,Z1360,Z1360⟩,⟨(R u106 Z2270 106),Z6952,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3006⟩,⟨⟨Z830,(R Z4542 u96 96),Z830,Z830⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5744 u96 96) u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2530 49),(R (R Z7332 u24 24) u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1022,Z4723,Z1022,Z1022⟩,⟨(R u40 Z1825 40),Z6120,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2676,(R Z7671 u24 24),Z2676,Z2676⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,(R Z4899 u72 72),Z1199,Z1199⟩,⟨(R u106 Z2166 106),(R (R Z6778 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z2879⟩,⟨⟨(R u65 Z452 65),(R Z4378 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,(R Z5554 u112 112),Z1396,Z1396⟩,⟨(R u109 Z2322 109),Z7059,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3035⟩,⟨⟨Z920,Z4584,Z920,Z920⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5804,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2577 49),Z7494,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3255⟩,⟨⟨Z1040,(R Z4804 u72 72),Z1040,Z1040⟩,⟨Z1852,Z6428,Z1852,Z1852⟩,⟨Z2736,(R (R (R Z7726 u28 28) u64 64) u128 128),Z2736,Z2736⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1117 u24 24),(R Z4828 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u40 Z1937 40),(R (R (R Z6531 u28 28) u64 64) u128 128),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2773,(R (R Z7848 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4007 u72 72) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z5381,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2214,(R Z6835 u28 28),Z2214,Z2214⟩,(R Z2967 u42 42)⟩,⟨⟨(R u79 Z551 79),Z4462,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1471 29),(R Z5646 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z959,Z4684,Z959,Z959⟩,⟨(R u106 Z1749 106),Z5956,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2628,Z7548,Z2628,Z2628⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1143,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1143,Z1143⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6657,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,(R u39 Z2795 39)⟩,⟨⟨(R u78 Z282 78),(R Z4038 u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1345,(R Z5426 u112 112),Z1345,Z1345⟩,⟨Z2242,(R (R Z6877 u64 64) u128 128),Z2242,Z2242⟩,(R u106 Z2988 106)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4519 u96 96),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5700 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3103 u128 128)⟩,⟨⟨Z989,(R Z4705 u112 112),Z989,Z989⟩,⟨Z1811,(R (R Z6028 u64 64) u128 128),Z1811,Z1811⟩,⟨Z2664,(R (R Z7639 u24 24) u28 28),Z2664,Z2664⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1179,(R Z4874 u72 72),Z1179,Z1179⟩,⟨(R u40 Z2048 40),(R Z6736 u24 24),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R Z2836 u103 103)⟩,⟨⟨(R u40 Z366 40),Z4314,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1381 u28 28),(R Z5500 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z6971 u24 24) u28 28),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3012⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4548 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5757,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),(R Z7341 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z1026,Z4731,Z1026,Z1026⟩,⟨(R u40 Z1829 40),Z6148,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2680,(R (R (R Z7681 u24 24) u64 64) u128 128),Z2680,Z2680⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1234,(R Z4903 u72 72),Z1234,Z1234⟩,⟨(R u106 Z2178 106),Z6800,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R (R Z2890 u104 104) u128 128)⟩,⟨⟨(R u12 Z473 12),(R Z4403 u112 112),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1408,(R Z5579 u112 112),Z1408,Z1408⟩,⟨(R u45 Z2331 45),(R Z7084 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3042⟩,⟨⟨Z924,(R Z4601 u112 112),Z924,Z924⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5808 u112 112),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2587 49),(R Z7507 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u29 Z1051 29),(R Z4810 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1859,(R (R Z6451 u24 24) u28 28),Z1859,Z1859⟩,⟨Z2750,(R (R (R Z7732 u28 28) u64 64) u128 128),Z2750,Z2750⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1122,(R Z4836 u72 72),Z1122,Z1122⟩,⟨Z1960,Z6548,Z1960,Z1960⟩,Z2777⟩,⟨⟨(R u65 Z227 65),(R Z4014 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,Z5387,Z1317,Z1317⟩,⟨Z2224,Z6839,Z2224,Z2224⟩,(R Z2972 u42 42)⟩,⟨⟨(R u79 Z557 79),(R Z4470 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1475 29),(R Z5667 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2505 49),(R (R Z7157 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3082⟩,⟨⟨Z968,Z4691,Z968,Z968⟩,⟨(R u106 Z1753 106),(R Z5984 u24 24),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2645,(R (R Z7567 u24 24) u28 28),Z2645,Z2645⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1147,(R (R Z4858 u72 72) u96 96),Z1147,Z1147⟩,⟨(R u40 (R u39 Z2035 39) 40),(R (R Z6672 u64 64) u128 128),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,(R u39 Z2804 39)⟩,⟨⟨(R Z296 u72 72),(R Z4043 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1349,Z5442,Z1349,Z1349⟩,⟨Z2250,(R (R Z6883 u64 64) u128 128),Z2250,Z2250⟩,(R u106 Z2992 106)⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z4532 u96 96),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1502 29),(R (R Z5720 u96 96) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z7307,Z2522,Z2522⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1005,Z4710,Z1005,Z1005⟩,⟨Z1815,(R Z6056 u24 24),Z1815,Z1815⟩,⟨Z2668,(R Z7643 u24 24),Z2668,Z2668⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3862,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,(R Z4891 u72 72),Z1186,Z1186⟩,⟨(R u45 Z2096 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2840⟩,⟨⟨(R u1 Z414 1),(R Z4349 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1385 u28 28),Z5522,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2300 45),(R Z6983 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3026⟩,⟨⟨Z894,Z4555,Z894,Z894⟩,⟨(R u29 Z1566 29),Z5776,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3211⟩,⟨⟨Z1032,(R (R Z4794 u72 72) u112 112),Z1032,Z1032⟩,⟨Z1833,(R (R Z6232 u64 64) u128 128),Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R Z7688 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3885,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z5347 u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6811,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u106 Z495 106),Z4414,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1412,(R Z5593 u112 112),Z1412,Z1412⟩,⟨(R u45 Z2383 45),Z7089,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3046⟩,⟨⟨Z929,Z4607,Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5853 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7520 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3325⟩,⟨⟨(R u93 Z1076 93),(R Z4814 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u104 104),(R Z6476 u24 24),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2755,(R (R Z7753 u64 64) u128 128),Z2755,Z2755⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1095,(R (R Z4821 u72 72) u112 112),Z1095,Z1095⟩,⟨(R u109 Z1905 109),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,(R (R Z7781 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z177,(R Z3994 u72 72),Z177,Z177⟩,⟨(R u29 Z1260 29),(R (R Z5368 u96 96) u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2198,(R Z6823 u24 24),Z2198,Z2198⟩,(R u113 Z2939 113)⟩,⟨⟨Z512,Z4435,Z512,Z512⟩,⟨(R (R Z1460 u76 76) u96 96),Z5616,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7101,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3051⟩,⟨⟨Z934,Z4618,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5863 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z7532,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,(R Z4845 u72 72),Z1133,Z1133⟩,⟨(R Z1975 u110 110),(R (R Z6568 u64 64) u128 128),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2782⟩,⟨⟨Z247,(R (R Z4029 u72 72) u112 112),Z247,Z247⟩,⟨(R Z1333 u28 28),Z5407,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2235,Z6850,Z2235,Z2235⟩,Z2979⟩,⟨⟨(R u12 Z580 12),(R Z4496 u112 112),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1485 93),Z5677,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R Z7203 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3093⟩,⟨⟨Z980,(R Z4698 u112 112),Z980,Z980⟩,⟨(R u39 Z1770 39),Z6008,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2651,Z7612,Z2651,Z2651⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1170 u24 24),(R Z4865 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 (R u39 Z2040 39) 40),(R (R Z6700 u64 64) u128 128),(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,Z2818⟩,⟨⟨(R Z321 u15 15),Z4274,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1357,(R Z5468 u112 112),Z1357,Z1357⟩,⟨(R u12 Z2261 12),(R Z6921 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3003⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4538 u96 96),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5738 u96 96) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2527 49),(R (R Z7319 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1019,Z4718,Z1019,Z1019⟩,⟨Z1821,Z6080,Z1821,Z1821⟩,⟨Z2673,(R Z7658 u24 24),Z2673,Z2673⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1196,(R (R Z4896 u72 72) u112 112),Z1196,Z1196⟩,⟨(R u109 Z2121 109),(R Z6768 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2867⟩,⟨⟨(R u65 Z441 65),Z4362,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R Z5533 u96 96),Z1393,Z1393⟩,⟨(R u109 Z2318 109),(R Z7041 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3032⟩,⟨⟨Z906,(R Z4571 u112 112),Z906,Z906⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5782 u112 112),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2574,(R (R Z7387 u64 64) u128 128),Z2574,Z2574⟩,(R Z3235 u64 64)⟩,⟨⟨Z1037,(R Z4799 u72 72),Z1037,Z1037⟩,⟨Z1838,(R (R Z6400 u64 64) u128 128),Z1838,Z1838⟩,⟨(R u113 Z2726 113),(R (R (R Z7717 u28 28) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,(R Z4825 u72 72),Z1113,Z1113⟩,⟨(R u40 Z1925 40),(R Z6516 u28 28),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2770,(R (R Z7832 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R Z191 u76 76),(R Z4002 u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1287 93),Z5378,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2210,(R Z6830 u28 28),Z2210,Z2210⟩,Z2953⟩,⟨⟨(R u12 Z522 12),(R Z4451 u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),(R Z5643 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7117 u24 24) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3060⟩,⟨⟨Z953,(R Z4676 u112 112),Z953,Z953⟩,⟨Z1735,(R Z5867 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z7537,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,(R (R Z4849 u72 72) u96 96),Z1139,Z1139⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6636,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,Z2786⟩,⟨⟨Z270,(R Z4034 u72 72),Z270,Z270⟩,⟨Z1341,(R Z5411 u112 112),Z1341,Z1341⟩,⟨Z2239,Z6864,Z2239,Z2239⟩,Z2985⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4515 u96 96),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1490 93),Z5695,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),(R (R Z7227 u24 24) u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3100 u128 128)⟩,⟨⟨Z985,(R Z4702 u112 112),Z985,Z985⟩,⟨Z1799,Z6020,Z1799,Z1799⟩,⟨Z2661,(R (R Z7636 u24 24) u28 28),Z2661,Z2661⟩,Z3489⟩⟩,⟨⟨⟨Z87,Z3847,Z87,Z87⟩,⟨Z1175,(R (R Z4871 u72 72) u112 112),Z1175,Z1175⟩,⟨(R u40 Z2045 40),(R (R Z6730 u64 64) u128 128),(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2831⟩,⟨⟨Z354,(R Z4294 u112 112),Z354,Z354⟩,⟨Z1374,Z5479,Z1374,Z1374⟩,⟨(R u106 Z2271 106),Z6955,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3007⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4543 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),(R (R Z5745 u96 96) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),(R Z7334 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1023,Z4724,Z1023,Z1023⟩,⟨Z1826,(R Z6121 u24 24),Z1826,Z1826⟩,⟨Z2677,(R (R (R Z7672 u24 24) u64 64) u128 128),Z2677,Z2677⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1200,(R Z4900 u72 72),Z1200,Z1200⟩,⟨(R u106 Z2170 106),(R Z6794 u24 24),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R Z455 u77 77),Z4386,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1402,(R Z5572 u112 112),Z1402,Z1402⟩,⟨(R u109 Z2323 109),Z7062,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3037⟩,⟨⟨Z921,Z4588,Z921,Z921⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5805,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z7500 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1041,(R Z4807 u72 72),Z1041,Z1041⟩,⟨Z1853,Z6432,Z1853,Z1853⟩,⟨Z2743,(R Z7728 u28 28),Z2743,Z2743⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1118 u24 24),(R (R Z4833 u72 72) u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u40 Z1940 40),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2774,(R (R Z7852 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z218,(R (R Z4008 u72 72) u96 96),Z218,Z218⟩,⟨Z1304,Z5384,Z1304,Z1304⟩,⟨Z2215,(R Z6836 u28 28),Z2215,Z2215⟩,Z2968⟩,⟨⟨Z554,Z4463,Z554,Z554⟩,⟨(R u29 Z1472 29),(R Z5654 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2499 49),Z7128,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z960,Z4686,Z960,Z960⟩,⟨Z1750,Z5960,Z1750,Z1750⟩,⟨Z2640,Z7553,Z2640,Z2640⟩,Z3370⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1144,(R (R Z4855 u72 72) u96 96),Z1144,Z1144⟩,⟨(R u40 (R u39 Z2032 39) 40),Z6660,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,Z2796⟩,⟨⟨(R u78 Z290 78),(R Z4039 u72 72),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1346,Z5434,Z1346,Z1346⟩,⟨Z2247,Z6879,Z2247,Z2247⟩,(R u106 Z2989 106)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4520 u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1497 93),(R Z5701 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),(R Z7239 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3104 u128 128)⟩,⟨⟨Z992,(R Z4706 u112 112),Z992,Z992⟩,⟨(R Z1812 u103 103),Z6032,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2665,(R (R Z7640 u24 24) u28 28),Z2665,Z2665⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3859,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1180,(R Z4875 u72 72),Z1180,Z1180⟩,⟨(R u40 Z2049 40),(R Z6737 u28 28),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R Z2837 u103 103)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4322,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1382 u28 28),(R Z5501 u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2297 45),(R Z6975 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3016⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4550 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5759,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z1027,Z4732,Z1027,Z1027⟩,⟨(R u40 Z1830 40),Z6152,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2681,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2681,Z2681⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨Z1240,Z5317,Z1240,Z1240⟩,⟨(R u106 Z2182 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R Z2891 u104 104) u128 128)⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4404 u112 112),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1409,(R Z5580 u112 112),Z1409,Z1409⟩,⟨(R u45 Z2332 45),Z7085,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3043⟩,⟨⟨Z925,(R Z4602 u112 112),Z925,Z925⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5809 u112 112),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2588 49),(R Z7509 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3263⟩,⟨⟨(R u29 Z1056 29),(R Z4811 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1860,(R (R Z6452 u24 24) u28 28),Z1860,Z1860⟩,⟨Z2751,Z7739,Z2751,Z2751⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,(R Z4837 u72 72),Z1124,Z1124⟩,⟨Z1969,Z6552,Z1969,Z1969⟩,Z2778⟩,⟨⟨(R u65 Z232 65),(R Z4015 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z5388,Z1327,Z1327⟩,⟨Z2225,Z6841,Z2225,Z2225⟩,Z2973⟩,⟨⟨(R Z562 u76 76),(R Z4472 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1476 29),Z5670,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2506 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3086⟩,⟨⟨Z969,(R Z4693 u112 112),Z969,Z969⟩,⟨(R u106 Z1755 106),(R Z5988 u28 28),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2646,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2646,Z2646⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1148,(R Z4859 u72 72),Z1148,Z1148⟩,⟨(R u40 (R u39 Z2036 39) 40),Z6676,(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,(R u39 Z2806 39)⟩,⟨⟨Z300,(R Z4044 u72 72),Z300,Z300⟩,⟨Z1353,(R Z5449 u112 112),Z1353,Z1353⟩,⟨(R u12 Z2251 12),Z6887,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2994⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z4533 u96 96) u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1504 29),(R Z5721 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2523 49),(R Z7308 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4711,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R Z1817 u103 103),(R Z6057 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2669,(R Z7646 u24 24),Z2669,Z2669⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,(R Z4892 u72 72),Z1187,Z1187⟩,⟨(R Z2107 u42 42),(R Z6752 u24 24),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z2841⟩,⟨⟨(R u1 Z421 1),(R Z4350 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1388,Z5523,Z1388,Z1388⟩,⟨(R u45 Z2301 45),(R Z6988 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3028⟩,⟨⟨Z897,Z4565,Z897,Z897⟩,⟨(R u29 Z1568 29),Z5778,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2555 113),Z7353,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3228⟩,⟨⟨Z1033,(R Z4795 u72 72),Z1033,Z1033⟩,⟨Z1834,(R (R Z6292 u64 64) u128 128),Z1834,Z1834⟩,⟨(R u113 Z2713 113),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3886,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1252 u72 72) u96 96),Z5353,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6817 u64 64) u128 128),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u78 Z502 78),Z4418,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1441,(R Z5599 u96 96),Z1441,Z1441⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7091,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3047⟩,⟨⟨Z930,Z4611,Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5854 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3326⟩,⟨⟨(R u93 Z1077 93),(R (R Z4815 u72 72) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1867 u104 104),(R Z6480 u24 24),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2756,(R (R Z7758 u64 64) u128 128),Z2756,Z2756⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R Z4822 u72 72),Z1101,Z1101⟩,⟨(R u109 Z1906 109),(R Z6496 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,(R (R Z7786 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z183,(R Z3998 u72 72),Z183,Z183⟩,⟨(R u29 Z1261 29),Z5373,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2199,(R Z6824 u24 24),Z2199,Z2199⟩,Z2942⟩,⟨⟨(R u12 Z516 12),Z4446,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5620 u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2420 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3052⟩,⟨⟨Z936,Z4619,Z936,Z936⟩,⟨Z1712,(R Z5864 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z7533,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3337⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z1134,(R Z4846 u72 72),Z1134,Z1134⟩,⟨(R (R Z1976 u104 104) u110 110),Z6576,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z2783⟩,⟨⟨Z259,(R (R Z4030 u72 72) u112 112),Z259,Z259⟩,⟨Z1335,(R Z5408 u112 112),Z1335,Z1335⟩,⟨Z2236,Z6854,Z2236,Z2236⟩,(R u106 Z2982 106)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4498,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1486 93),Z5678,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),Z7206,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3094⟩,⟨⟨Z981,(R Z4699 u112 112),Z981,Z981⟩,⟨(R u39 Z1782 39),Z6012,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2652,(R (R Z7622 u64 64) u128 128),Z2652,Z2652⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3842,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1171 u24 24),(R Z4866 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u40 Z2041 40),(R (R Z6708 u64 64) u128 128),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2820⟩,⟨⟨(R u79 Z340 79),Z4277,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1358,Z5472,Z1358,Z1358⟩,⟨(R u12 Z2262 12),(R Z6947 u24 24),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3004⟩,⟨⟨(R u79 Z768 79),(R Z4539 u96 96),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5740 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2528 49),Z7330,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3158⟩,⟨⟨Z1020,Z4719,Z1020,Z1020⟩,⟨Z1822,Z6084,Z1822,Z1822⟩,⟨Z2674,(R (R (R Z7659 u24 24) u64 64) u128 128),Z2674,Z2674⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1197,(R (R Z4897 u72 72) u112 112),Z1197,Z1197⟩,⟨(R u109 Z2122 109),Z6775,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2870⟩,⟨⟨(R u65 Z446 65),Z4366,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R (R Z5537 u96 96) u112 112),Z1394,Z1394⟩,⟨(R u109 Z2319 109),Z7054,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3033⟩,⟨⟨Z907,(R Z4572 u112 112),Z907,Z907⟩,⟨(R u93 Z1594 93),Z5788,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2575,(R (R Z7397 u64 64) u128 128),Z2575,Z2575⟩,Z3237⟩,⟨⟨Z1038,(R Z4800 u72 72),Z1038,Z1038⟩,⟨Z1847,(R Z6404 u24 24),Z1847,Z1847⟩,⟨Z2731,(R Z7721 u28 28),Z2731,Z2731⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R Z4826 u72 72),Z1114,Z1114⟩,⟨(R u40 Z1935 40),(R Z6517 u28 28),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2771,(R (R Z7841 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4003 u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1292 93),Z5379,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2211,(R Z6832 u28 28),Z2211,Z2211⟩,Z2959⟩,⟨⟨(R Z538 u15 15),(R Z4452 u112 112),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1469 29),(R Z5644 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2492 49),(R Z7121 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3066⟩,⟨⟨Z954,Z4678,Z954,Z954⟩,⟨(R Z1736 u42 42),(R Z5868 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2617 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,(R (R Z4850 u72 72) u96 96),Z1140,Z1140⟩,⟨(R u39 Z1996 39),(R (R Z6652 u64 64) u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2787⟩,⟨⟨(R Z272 u14 14),(R Z4035 u72 72),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1343,Z5412,Z1343,Z1343⟩,⟨Z2240,(R (R Z6868 u64 64) u128 128),Z2240,Z2240⟩,(R u106 Z2986 106)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4517 u96 96),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1492 93),(R Z5698 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R Z7231 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3101 u128 128)⟩,⟨⟨Z986,(R Z4703 u112 112),Z986,Z986⟩,⟨Z1800,Z6024,Z1800,Z1800⟩,⟨Z2662,(R (R Z7637 u24 24) u28 28),Z2662,Z2662⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1177,(R Z4872 u72 72),Z1177,Z1177⟩,⟨(R u40 Z2046 40),Z6732,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R Z2834 u103 103)⟩,⟨⟨(R u40 Z357 40),(R Z4295 u112 112),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1376,(R Z5494 u112 112),Z1376,Z1376⟩,⟨Z2276,(R Z6959 u24 24),Z2276,Z2276⟩,Z3009⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4546 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5746 u96 96) u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2532 49),(R Z7336 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1024,Z4728,Z1024,Z1024⟩,⟨Z1827,(R Z6125 u28 28),Z1827,Z1827⟩,⟨Z2678,(R (R (R Z7677 u24 24) u64 64) u128 128),Z2678,Z2678⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1228,(R Z4901 u72 72),Z1228,Z1228⟩,⟨(R u106 Z2176 106),(R Z6795 u28 28),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z2888 u128 128)⟩,⟨⟨Z459,Z4398,Z459,Z459⟩,⟨Z1406,(R Z5577 u112 112),Z1406,Z1406⟩,⟨(R u109 Z2325 109),Z7082,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3038⟩,⟨⟨Z922,Z4598,Z922,Z922⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5806,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2579 49),(R (R Z7501 u24 24) u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3259 u128 128)⟩,⟨⟨Z1042,(R (R Z4808 u72 72) u112 112),Z1042,Z1042⟩,⟨Z1854,(R (R Z6448 u64 64) u128 128),Z1854,Z1854⟩,⟨Z2748,(R (R (R Z7729 u28 28) u64 64) u128 128),Z2748,Z2748⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1119 u24 24),(R Z4834 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1956,Z6536,Z1956,Z1956⟩,Z2775⟩,⟨⟨(R u65 Z221 65),(R Z4010 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R Z5385 u112 112),Z1307,Z1307⟩,⟨Z2218,(R Z6837 u28 28),Z2218,Z2218⟩,(R Z2969 u42 42)⟩,⟨⟨(R u79 Z555 79),Z4464,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1473 29),(R (R Z5658 u96 96) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2500 49),Z7138,(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z962,Z4687,Z962,Z962⟩,⟨Z1751,Z5968,Z1751,Z1751⟩,⟨Z2642,(R (R Z7556 u64 64) u128 128),Z2642,Z2642⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1145,(R (R Z4856 u72 72) u96 96),Z1145,Z1145⟩,⟨(R u40 (R u39 Z2033 39) 40),Z6664,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,(R u39 Z2801 39)⟩,⟨⟨(R u78 Z291 78),(R Z4040 u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1347,(R Z5438 u112 112),Z1347,Z1347⟩,⟨Z2248,(R (R Z6880 u64 64) u128 128),Z2248,Z2248⟩,Z2990⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4530 u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5708 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3105⟩,⟨⟨Z993,(R Z4707 u112 112),Z993,Z993⟩,⟨(R Z1813 u103 103),Z6036,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2666,(R (R Z7641 u24 24) u28 28),Z2666,Z2666⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,(R (R Z4889 u72 72) u112 112),Z1181,Z1181⟩,⟨(R u40 Z2050 40),Z6744,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z2838 u103 103)⟩,⟨⟨Z406,Z4334,Z406,Z406⟩,⟨(R Z1383 u28 28),(R Z5502 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2298 45),(R Z6979 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3017⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4551 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5760,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),(R Z7344 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z1028,(R (R Z4788 u72 72) u96 96),Z1028,Z1028⟩,⟨(R u40 Z1831 40),(R (R Z6168 u64 64) u128 128),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2682 49),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z5322 u112 112),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6806 u24 24),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨(R u78 Z491 78),Z4406,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1410,Z5583,Z1410,Z1410⟩,⟨(R u45 Z2337 45),Z7086,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3044⟩,⟨⟨Z926,(R Z4603 u112 112),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5810 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3317⟩,⟨⟨(R u29 Z1057 29),(R Z4812 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1864,(R Z6456 u24 24),Z1864,Z1864⟩,⟨Z2752,(R (R Z7740 u64 64) u128 128),Z2752,Z2752⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R (R Z4838 u72 72) u96 96),Z1127,Z1127⟩,⟨(R (R Z1971 u104 104) u110 110),Z6556,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z2779⟩,⟨⟨(R u65 Z233 65),(R Z4026 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1328 u28 28),Z5389,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2229,Z6842,Z2229,Z2229⟩,(R u106 Z2975 106)⟩,⟨⟨(R u12 Z567 12),Z4478,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),Z5671,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R Z7176 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3087⟩,⟨⟨Z970,(R Z4694 u112 112),Z970,Z970⟩,⟨(R u106 Z1756 106),Z5992,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2647,(R Z7586 u28 28),Z2647,Z2647⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,(R Z4862 u72 72),Z1160,Z1160⟩,⟨(R u40 (R u39 Z2037 39) 40),Z6680,(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,(R u39 Z2807 39)⟩,⟨⟨Z303,(R Z4046 u72 72),Z303,Z303⟩,⟨Z1354,(R Z5454 u96 96),Z1354,Z1354⟩,⟨(R u12 Z2252 12),(R Z6889 u24 24),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z2999⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4534 u96 96) u112 112),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1505 29),(R Z5722 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),Z7311,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4712,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1818,(R Z6059 u28 28),Z1818,Z1818⟩,⟨Z2670,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2670,Z2670⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,(R Z4893 u72 72),Z1190,Z1190⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6763 u64 64) u128 128),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u40 Z2843 40)⟩,⟨⟨Z429,(R Z4351 u112 112),Z429,Z429⟩,⟨Z1390,(R Z5527 u112 112),Z1390,Z1390⟩,⟨(R u45 Z2306 45),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3029⟩,⟨⟨Z901,Z4567,Z901,Z901⟩,⟨(R u93 Z1590 93),(R Z5779 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),Z7364,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1034,(R Z4796 u72 72),Z1034,Z1034⟩,⟨(R u40 Z1835 40),(R Z6353 u24 24),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2714 113),(R Z7701 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3939,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1253 u72 72) u96 96),Z5357,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6818 u24 24) u28 28),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4422,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1443,(R (R Z5603 u96 96) u112 112),Z1443,Z1443⟩,⟨(R u45 Z2385 45),(R (R Z7094 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3048⟩,⟨⟨Z931,Z4612,Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5855 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),Z7522,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3328⟩,⟨⟨(R u93 Z1082 93),(R Z4816 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1868,(R Z6484 u24 24),Z1868,Z1868⟩,⟨Z2757,(R (R Z7767 u64 64) u128 128),Z2757,Z2757⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,(R Z4823 u72 72),Z1102,Z1102⟩,⟨(R Z1920 u103 103),(R Z6509 u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,(R (R Z7822 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z3999 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),Z5376,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2205,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2205,Z2205⟩,Z2946⟩,⟨⟨(R u12 Z520 12),(R Z4449 u112 112),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R Z1464 u76 76) u96 96),Z5623,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7107 u24 24) u28 28),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3054⟩,⟨⟨Z941,(R Z4674 u112 112),Z941,Z941⟩,⟨(R Z1733 u42 42),(R Z5865 u112 112),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2614 113),Z7534,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1135,(R Z4847 u72 72),Z1135,Z1135⟩,⟨(R u40 (R u39 Z1983 39) 40),Z6580,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,Z2784⟩,⟨⟨Z263,(R (R Z4031 u72 72) u112 112),Z263,Z263⟩,⟨Z1336,(R Z5409 u112 112),Z1336,Z1336⟩,⟨Z2237,(R (R Z6855 u64 64) u128 128),Z2237,Z2237⟩,Z2983⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4506,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1488 93),Z5679,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),Z7211,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3098⟩,⟨⟨Z983,(R Z4700 u112 112),Z983,Z983⟩,⟨(R u39 Z1783 39),Z6013,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2659,(R (R Z7633 u24 24) u28 28),Z2659,Z2659⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),(R Z4867 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z2043 40),(R (R Z6712 u64 64) u128 128),(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z2822⟩,⟨⟨(R u79 Z343 79),Z4280,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1359,(R Z5476 u112 112),Z1359,Z1359⟩,⟨(R Z2263 u42 42),Z6950,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3005⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4540 u96 96),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 Z1533 93),(R (R Z5743 u96 96) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),(R (R Z7331 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1021,Z4722,Z1021,Z1021⟩,⟨(R u40 Z1823 40),(R (R Z6100 u64 64) u128 128),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2675,(R Z7668 u24 24),Z2675,Z2675⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1198,(R Z4898 u72 72),Z1198,Z1198⟩,⟨(R u106 Z2165 106),Z6777,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z2873⟩,⟨⟨(R u65 Z447 65),Z4374,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,(R Z5546 u112 112),Z1395,Z1395⟩,⟨(R u109 Z2320 109),(R Z7057 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3034⟩,⟨⟨Z908,Z4583,Z908,Z908⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5802 u112 112),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2576 49),Z7492,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3254⟩,⟨⟨Z1039,(R (R Z4802 u72 72) u96 96),Z1039,Z1039⟩,⟨Z1848,Z6412,Z1848,Z1848⟩,⟨Z2734,(R (R (R Z7722 u28 28) u64 64) u128 128),Z2734,Z2734⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1116 u24 24),(R (R Z4827 u72 72) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u40 Z1936 40),(R (R (R Z6529 u28 28) u64 64) u128 128),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2772,(R (R Z7842 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4006 u72 72) u96 96),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),Z5380,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,(R Z6833 u28 28),Z2212,Z2212⟩,Z2964⟩,⟨⟨(R u79 Z550 79),Z4460,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1470 29),(R Z5645 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2495 49),(R Z7125 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z958,Z4679,Z958,Z958⟩,⟨(R Z1737 u42 42),(R (R Z5950 u64 64) u128 128),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2626,Z7546,Z2626,Z2626⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3771,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1142,(R (R Z4853 u72 72) u96 96),Z1142,Z1142⟩,⟨(R u39 Z2003 39),Z6656,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2792⟩,⟨⟨(R u78 Z281 78),(R Z4036 u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1344,Z5416,Z1344,Z1344⟩,⟨Z2241,(R (R Z6873 u64 64) u128 128),Z2241,Z2241⟩,Z2987⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4518 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5699 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),(R Z7233 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3102⟩,⟨⟨Z988,(R Z4704 u112 112),Z988,Z988⟩,⟨Z1801,(R (R Z6025 u64 64) u128 128),Z1801,Z1801⟩,⟨Z2663,(R (R Z7638 u24 24) u28 28),Z2663,Z2663⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1178,(R Z4873 u72 72),Z1178,Z1178⟩,⟨(R u40 Z2047 40),Z6734,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2835⟩,⟨⟨(R u40 Z360 40),(R Z4296 u112 112),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1380,(R Z5499 u112 112),Z1380,Z1380⟩,⟨(R u106 Z2282 106),(R Z6960 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3011⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4547 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R Z5756 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2549 113),(R Z7340 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3183⟩,⟨⟨Z1025,Z4730,Z1025,Z1025⟩,⟨Z1828,Z6132,Z1828,Z1828⟩,⟨Z2679,(R Z7679 u24 24),Z2679,Z2679⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1231,(R Z4902 u72 72),Z1231,Z1231⟩,⟨(R u106 Z2177 106),Z6799,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z2889 u104 104)⟩,⟨⟨(R u12 Z462 12),(R Z4402 u112 112),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1407,(R Z5578 u112 112),Z1407,Z1407⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z7083 u24 24),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3041⟩,⟨⟨Z923,Z4599,Z923,Z923⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5807 u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2586 49),(R Z7505 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u29 Z1044 29),(R Z4809 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R (R Z6449 u24 24) u28 28),Z1858,Z1858⟩,⟨Z2749,(R (R (R Z7731 u28 28) u64 64) u128 128),Z2749,Z2749⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1121 u24 24),(R Z4835 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1957,Z6544,Z1957,Z1957⟩,Z2776⟩,⟨⟨(R u65 Z226 65),(R Z4011 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,Z5386,Z1316,Z1316⟩,⟨Z2223,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2223,Z2223⟩,(R Z2970 u42 42)⟩,⟨⟨(R u79 Z556 79),Z4466,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1474 29),Z5666,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2502 49),Z7154,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3080⟩,⟨⟨Z967,Z4688,Z967,Z967⟩,⟨(R u106 Z1752 106),Z5980,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2644,Z7562,Z2644,Z2644⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,(R (R Z4857 u72 72) u96 96),Z1146,Z1146⟩,⟨(R u40 (R u39 Z2034 39) 40),Z6668,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,Z2802⟩,⟨⟨(R u78 Z293 78),(R Z4042 u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1348,Z5441,Z1348,Z1348⟩,⟨(R u12 Z2249 12),(R (R Z6882 u64 64) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4531 u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5712 u96 96) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z999,(R Z4708 u112 112),Z999,Z999⟩,⟨(R Z1814 u103 103),Z6052,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2667,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),Z2667,Z2667⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1184,(R Z4890 u72 72),Z1184,Z1184⟩,⟨Z2083,Z6746,Z2083,Z2083⟩,(R Z2839 u103 103)⟩,⟨⟨(R u1 Z408 1),Z4346,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1384 u28 28),(R Z5516 u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2299 45),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3018⟩,⟨⟨Z883,(R Z4552 u96 96),Z883,Z883⟩,⟨(R u29 Z1564 29),(R Z5774 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R Z7346 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3209 u110 110)⟩,⟨⟨Z1029,(R Z4793 u72 72),Z1029,Z1029⟩,⟨Z1832,Z6216,Z1832,Z1832⟩,⟨Z2705,(R (R (R Z7687 u24 24) u64 64) u128 128),Z2705,Z2705⟩,Z3578⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3884,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1250 u72 72),(R Z5335 u112 112),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6807 u28 28),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4410,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1411,Z5589,Z1411,Z1411⟩,⟨Z2382,Z7088,Z2382,Z2382⟩,Z3045⟩,⟨⟨Z927,(R Z4604 u112 112),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5814,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7513 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3318⟩,⟨⟨(R u93 Z1070 93),(R Z4813 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u104 104),(R Z6472 u24 24),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2754,Z7748,Z2754,Z2754⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R Z4840 u72 72),Z1128,Z1128⟩,⟨(R (R Z1972 u104 104) u110 110),Z6560,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z2780⟩,⟨⟨(R u65 Z239 65),(R Z4027 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1329 u28 28),(R Z5403 u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2231,(R (R Z6847 u64 64) u128 128),Z2231,Z2231⟩,Z2976⟩,⟨⟨(R u12 Z569 12),(R Z4494 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1483 29),(R Z5675 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2508 113),(R Z7177 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3088⟩,⟨⟨Z971,(R Z4695 u112 112),Z971,Z971⟩,⟨Z1761,Z5996,Z1761,Z1761⟩,⟨Z2649,(R (R (R Z7587 u28 28) u64 64) u128 128),Z2649,Z2649⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z4863 u72 72) u112 112),Z1167,Z1167⟩,⟨(R u40 (R u39 Z2038 39) 40),(R (R Z6688 u64 64) u128 128),(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,Z2815⟩,⟨⟨(R u39 Z310 39),(R Z4047 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1355,(R Z5455 u96 96),Z1355,Z1355⟩,⟨Z2259,(R Z6905 u24 24),Z2259,Z2259⟩,Z3000⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z4535 u96 96) u112 112),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u29 Z1507 29),(R Z5723 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2525 49),Z7313,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4714,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u40 Z1819 40),(R Z6060 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2671,(R Z7653 u24 24),Z2671,Z2671⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R (R Z4894 u72 72) u112 112),Z1193,Z1193⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6765,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u40 Z2846 40)⟩,⟨⟨(R u65 Z434 65),(R Z4352 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5529,Z1391,Z1391⟩,⟨(R u45 Z2310 45),Z6992,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3030⟩,⟨⟨Z904,Z4568,Z904,Z904⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5780 u112 112),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2557 113),Z7380,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3233 u64 64)⟩,⟨⟨Z1035,(R Z4797 u72 72),Z1035,Z1035⟩,⟨(R u40 Z1836 40),(R Z6355 u24 24),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2719 113),(R Z7703 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z3986 u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1254,(R Z5358 u112 112),Z1254,Z1254⟩,⟨Z2189,(R Z6820 u24 24),Z2189,Z2189⟩,(R u113 Z2933 113)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4426 u96 96),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1448,Z5611,Z1448,Z1448⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7095 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3049⟩,⟨⟨Z932,Z4614,Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5856 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),Z7524,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3331⟩,⟨⟨(R u93 Z1083 93),(R Z4817 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1869 u104 104),(R Z6488 u24 24),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2759,Z7777,Z2759,Z2759⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31558 ok31558)
