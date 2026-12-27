import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s38904 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 972852292208951304) (lf 57349)) (node (lf 88859811120685952352403462) (lf 7527055294175667142684) (lf 972885278631592004) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 131953072914478) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788191944845590572) (lf 1130511268139532302) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13356032135) (lf 783713201077731358) (lf 7969741115451901263886) (lf 13356032135)) (node (lf 130303739076749) (lf 7379454321087469649950) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504262753983447054) (lf 1080969475899523126) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16443662517) (lf 1107970730551590934) (lf 16443662517) (lf 16443662517))) (node (node (lf 1171593) (lf 900818886352863267) (lf 82468741185558) (lf 1171593)) (node (lf 7986405415) (lf 8264916056523206393896) (lf 7986405415) (lf 7986405415)) (node (lf 5973401685) (lf 1008916274136858696) (lf 5973401685) (lf 5973401685)) (node (lf 1720444884563640382) (lf 17181925424) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1286173) (lf 1135019269370642508) (lf 8707836070477622345764) (lf 1286173)) (node (lf 9298023808193998979228) (lf 7527055302971760164908) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876131) (lf 1130494775062216712) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 17181925480) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3359103) (lf 1153002877862707212) (lf 1597575)) (node (lf 26940786663461) (lf 9371756723147742019612) (lf 8781623065464292442182) (lf 26940786663461)) (node (lf 57730333745223) (lf 7896026217641687826484) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590573) (lf 698140415546802196) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722763) (lf 783718705078321192) (lf 972855590743834638) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 8264952079822667284510) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309182611) (lf 1135007169977630774) (lf 16309182611) (lf 16309182611)) (node (lf 65428660084791) (lf 137999715991588) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 46732801187861) (lf 864791194952532022) (lf 1107967979624726550) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 7822230227550390878248) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368585) (lf 8265096220299510841420) (lf 14564368585) (lf 14564368585)) (node (lf 17249050865) (lf 1130538759554515012) (lf 17249050865) (lf 17249050865))) (node (node (lf 8191210140077751713934) (lf 1135023662652096579) (lf 882796793409601574) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 8264961094718503436332) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1130534357481406472) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 630578719991365640) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 878301993364799516) (lf 882782499758440460) (lf 4630683653)) (node (lf 3288670217) (lf 7527172387765978988572) (lf 135247849914448) (lf 3288670217)) (node (lf 119310502125705) (lf 9298059832039456702516) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203907735727) (lf 85222084116500) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13758472331) (lf 1008913530189774888) (lf 1153003977911222292) (lf 13758472331)) (node (lf 11215908654132681343016) (lf 9371810767442782191646) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134704470204565) (lf 918839882334961728) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 91269867634726) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3691241495) (lf 131954280783936) (lf 8781397866791225835556) (lf 3691241495)) (node (lf 1548443) (lf 864783492666884136) (lf 1548443) (lf 1548443)) (node (lf 794653) (lf 1135024762163740750) (lf 794653) (lf 794653)) (node (lf 3449251) (lf 140750777180230) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 1144052852273938499) (lf 972886377069330480) (lf 1368227)) (node (lf 1663171) (lf 9298113870836938735660) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1130494775330652172) (lf 7047274567) (lf 7047274567)) (node (lf 3457353) (lf 7231799291609604079624) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764803079) (lf 963856087936163868) (lf 7969669057857863204878) (lf 4764803079)) (node (lf 15772016811) (lf 1134992876326469660) (lf 15772016811) (lf 15772016811)) (node (lf 7315497029) (lf 9298113875234985246772) (lf 7315497029) (lf 7315497029)) (node (lf 7986913395) (lf 137998776008726) (lf 7986913395) (lf 7986913395))) (node (node (lf 25840603750411) (lf 1008913530458210348) (lf 140747421122580) (lf 25840603750411)) (node (lf 7852171301) (lf 8265105202209998159902) (lf 7852171301) (lf 7852171301)) (node (lf 135804250415303) (lf 8265105220901695832128) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 138001863180336) (lf 2072827) (lf 2072827))) (node (node (lf 7896026205551422750854) (lf 131954818441288) (lf 891802891542118436) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 9371864816135868874792) (lf 8389140541) (lf 8389140541)) (node (lf 15101321433) (lf 1135039061855010902) (lf 15101321433) (lf 15101321433)) (node (lf 3359007) (lf 118757658525784) (lf 3359007) (lf 3359007))) (node (node (lf 99517413499013) (lf 1080956280014962716) (lf 130849266532400) (lf 99517413499013)) (node (lf 125908377247941) (lf 1080963977804431406) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 1130534357749841932) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490145) (lf 882780298319101960) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 90119) (lf 3195253) (lf 1107960283043332104) (lf 90119)) (node (lf 100616656707719) (lf 8264925057125391384604) (lf 1071964470836527172) (lf 100616656707719)) (node (lf 963880284776317062) (lf 9298113871936450363438) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132507057873101) (lf 137998239399950) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 4899020805) (lf 864777994370547742) (lf 78072305287182) (lf 4899020805)) (node (lf 1062952877763674252) (lf 1080956280149180446) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395977) (lf 8265042165009354391606) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549845) (lf 1130494776941264932) (lf 16980549845) (lf 16980549845))) (node (node (lf 1543675923) (lf 954862087988478004) (lf 1107967979624464406) (lf 1543675923)) (node (lf 65424633159703) (lf 7379481348182792060968) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 9371900862525073948744) (lf 6510288981) (lf 6510288981)) (node (lf 9445881521099733975230) (lf 138001863278660) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10537312397) (lf 116561319460942) (lf 140748495061028) (lf 10537312397)) (node (lf 4362592287) (lf 6715425585324827770924) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 1130511267736879112) (lf 1892515) (lf 1892515)) (node (lf 3457327) (lf 1130537662727225452) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3473791) (lf 738667307924226060) (lf 1335443)) (node (lf 3288670247) (lf 8264961085922410414108) (lf 1107994367903989830) (lf 3288670247)) (node (lf 57729796874309) (lf 7379562419573154644020) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298240007368016167084) (lf 747682760227078164) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624270987) (lf 900812289282998307) (lf 8781623034677966864398) (lf 13624270987)) (node (lf 131404458746023) (lf 7379517371482252951582) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610181) (lf 1080981570527608886) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798700558169410289718) (lf 1130534359360454692) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516339626117) (lf 131954483052598) (lf 9002983967960930648086) (lf 99516339626117)) (node (lf 450613) (lf 9297969753449839362088) (lf 450613) (lf 450613)) (node (lf 1827019) (lf 1080981572004003916) (lf 1827019) (lf 1827019)) (node (lf 141304224686273) (lf 138001997496390) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1581215) (lf 131955757334595) (lf 91266445082662) (lf 1581215)) (node (lf 17114325167) (lf 1080969475228434476) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 1130538755527983112) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 6124958618387998687240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 900805692213190684) (lf 1062926485121794060) (lf 11074084997)) (node (lf 92919941079177) (lf 8265042150715703230492) (lf 1071975465952804952) (lf 92919941079177)) (node (lf 110514207752328) (lf 7896125296833490157620) (lf 110514207752328) (lf 110514207752328)) (node (lf 9372026984762366017710) (lf 1071941933398343700) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537246853) (lf 1134999476013858856) (lf 738671709728833556) (lf 10537246853)) (node (lf 1369129474381414440) (lf 9298059819944828796958) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098995421161226388) (lf 1080976073640476736) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805189939383) (lf 91269867831334) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615985488019) (lf 1135014321366990912) (lf 891802890870849572) (lf 100615985488019)) (node (lf 1564827) (lf 7527172394363048755240) (lf 1564827) (lf 1564827)) (node (lf 1024077) (lf 138554572243022) (lf 1024077) (lf 1024077)) (node (lf 3211529) (lf 10402725968) (lf 3211529) (lf 3211529))) (node (node (lf 29140078370853) (lf 7822131141761518780444) (lf 1107994367903711280) (lf 29140078370853)) (node (lf 55531042086981) (lf 9298167914032467279916) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798663) (lf 1130511268005314572) (lf 7986798663) (lf 7986798663)) (node (lf 3211601) (lf 675614717875765256) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617434119) (lf 1008913529384468508) (lf 738668407435853838) (lf 2617434119)) (node (lf 24741897609229) (lf 9298113862040845713436) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 9298122882434240004148) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 1130512368188047382) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961593105863866925062) (lf 918829992434565166) (lf 9076861015148939018260) (lf 9961593105863866925062)) (node (lf 103915996881045) (lf 9298167906335885885470) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1080987068756918336) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 16844980272) (lf 2072701) (lf 2072701))) (node (node (lf 188425) (lf 1135017070347386952) (lf 8781541981979301953572) (lf 188425)) (node (lf 8389107757) (lf 1134999473396236328) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1144046261780856928) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 1130534362850115672) (lf 3490079) (lf 3490079))) (node (node (lf 6641602578041397330052) (lf 7379472334386467536924) (lf 140753461166128) (lf 6641602578041397330052)) (node (lf 8412670172896167502018) (lf 8265006131814288850990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 140754333827084) (lf 7449976939) (lf 7449976939)) (node (lf 3195235) (lf 74773770403848) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1106053) (lf 3277175) (lf 8781623031379431981064) (lf 1106053)) (node (lf 127005875364007) (lf 7379508363183486566428) (lf 972886377069412422) (lf 127005875364007)) (node (lf 1646665) (lf 1080987067548958766) (lf 1646665) (lf 1646665)) (node (lf 130307900154029) (lf 1062934733740933134) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490004103) (lf 963857187447791646) (lf 882783597659455502) (lf 13490004103)) (node (lf 26941189316623) (lf 1080958479172468766) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791076940) (lf 7822338321638029361206) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16443416757) (lf 1130511269615927332) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013723795) (lf 1008913530995081268) (lf 882787997316579350) (lf 12013723795)) (node (lf 135801968418967) (lf 8264925063722461151272) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509781) (lf 9371954905720602493000) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304359002353) (lf 138001863475268) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1302559) (lf 16107724878) (lf 91264834207782) (lf 1302559)) (node (lf 8523341879) (lf 7822230229749414133804) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 137997836746760) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 140754334613612) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 756694358065217564) (lf 738667311682322444) (lf 872488965)) (node (lf 7046766631) (lf 7527136358968959959068) (lf 1153056757825585222) (lf 7046766631)) (node (lf 57729259970569) (lf 8265006135112823734324) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324303) (lf 882790749048438804) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42333143932933) (lf 918841537642201128) (lf 9076861011850404134926) (lf 42333143932933)) (node (lf 1071952929991475342) (lf 8264961087021922041886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308436063486509076) (lf 9371954895824997842998) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783975) (lf 140748495478820) (lf 17114783975) (lf 17114783975))) (node (node (lf 810733704834072708) (lf 918839882200670272) (lf 9076861016248450646038) (lf 810733704834072708)) (node (lf 4362510377) (lf 819747496393097256) (lf 4362510377) (lf 4362510377)) (node (lf 2056403) (lf 9371954907919625748556) (lf 2056403) (lf 2056403)) (node (lf 9482770506746634698944) (lf 138001997692998) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1843357) (lf 131956428505155) (lf 140748629278758) (lf 1843357)) (node (lf 1441187619047702576) (lf 8265042159511796252716) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 1130481581190922252) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 666607514862911496) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 918823944650850332) (lf 9076861010750892507148) (lf 13221601413)) (node (lf 92919873962120) (lf 8265060165114212745244) (lf 1108015258624950376) (lf 92919873962120)) (node (lf 15772262603) (lf 954862082686828596) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 1130538756333289492) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758603405) (lf 810742501865848876) (lf 882786896194338836) (lf 13758603405)) (node (lf 12282405043) (lf 9298077834343338311710) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 963875879145553984) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249001689) (lf 1071947981182058534) (lf 17249001689) (lf 17249001689))) (node (node (lf 118208171532423) (lf 918844288233209928) (lf 1071946878650023972) (lf 118208171532423)) (node (lf 2056371) (lf 8265042157312772997160) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1080987070099095636) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 130852286480464) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414891845003001860) (lf 6346436651858344083484) (lf 129749620490288) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 8264952088618760306734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 137998105182220) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 738665111048454152) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134560903) (lf 1134996726765027356) (lf 7969732108252646506510) (lf 10134560903)) (node (lf 33538124849165) (lf 1080987066340999196) (lf 33538124849165) (lf 33538124849165)) (node (lf 129756131049612) (lf 1135039059573309492) (lf 129756131049612) (lf 129756131049612)) (node (lf 68727329415221) (lf 1130522263792844822) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671480967) (lf 954858784151855150) (lf 7305649325995941199894) (lf 10671480967)) (node (lf 846776247694688404) (lf 6420241649148895789096) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002144061571270) (lf 1144046259633373248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606975724) (lf 16845176880) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5972860937) (lf 954875276826345539) (lf 972867685371740196) (lf 5972860937)) (node (lf 12953559197) (lf 9298122875837170237480) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 698136016694919176) (lf 843843) (lf 843843)) (node (lf 3227941) (lf 129752774836328) (lf 3227941) (lf 3227941))) (node (node (lf 8412526040113556504708) (lf 7895981168451274506268) (lf 891820485338775620) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 900815588220796974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 1130485979371716622) (lf 16040943819) (lf 16040943819)) (node (lf 3228009) (lf 7969876220142187741192) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 140746616012808) (lf 1597573)) (node (lf 8486285992611741450374) (lf 7896017197248293535772) (lf 1098987168514834502) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 7084369478396991160372) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091597) (lf 1107970730014720014) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13490266249) (lf 1134993975838007326) (lf 7969885230639977381902) (lf 13490266249)) (node (lf 25841409253391) (lf 7527082316872943042590) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309199059) (lf 9298077847537477845046) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 137999715794980) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190509587) (lf 1135006070465912884) (lf 891795196571336726) (lf 46731190509587)) (node (lf 855784546461073558) (lf 7084360464600666636328) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272279) (lf 1008918473160114252) (lf 15101272279) (lf 15101272279)) (node (lf 17249067233) (lf 1130534361507938372) (lf 17249067233) (lf 17249067233))) (node (node (lf 1288063580368977934) (lf 1008922871206674499) (lf 140748628820006) (lf 1288063580368977934)) (node (lf 12953575607) (lf 9297969755648862617644) (lf 12953575607) (lf 12953575607)) (node (lf 7315726437) (lf 137997836943368) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 1130538762775740532) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 878297595318222876) (lf 972854491231944716) (lf 1409392645)) (node (lf 57727649128485) (lf 8265006121918684200988) (lf 1108004263508508752) (lf 57727649128485)) (node (lf 57730333745161) (lf 7822320306140008218676) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203907735787) (lf 85222083919892) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887797121270128132100) (lf 954870334661230632) (lf 7305586274501646270484) (lf 9887797121270128132100)) (node (lf 26941189365801) (lf 7527136360068471586846) (lf 26941189365801) (lf 26941189365801)) (node (lf 117112149942421) (lf 8265042170506912530496) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 882796796832153638) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230220957683957892) (lf 963875879145463872) (lf 747687703466000420) (lf 7822230220957683957892)) (node (lf 1414164371881738282) (lf 1080963977401778216) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1126021966727823514) (lf 1008922871206674510) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3219847) (lf 1130534361642156102) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 1144037459110920259) (lf 107757508788272) (lf 303139)) (node (lf 565315) (lf 8265060173910305767468) (lf 565315) (lf 565315)) (node (lf 1099008066820014244) (lf 1130485979237498892) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227975) (lf 7969660047360073564168) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 107212853329948) (lf 1153002877996924942) (lf 1105927)) (node (lf 11745468587) (lf 954848888547295260) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 1135006070466002996) (lf 1679437) (lf 1679437)) (node (lf 140753663541484) (lf 1130493676490096662) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 112711552835717) (lf 918841537910636588) (lf 891794097059708948) (lf 112711552835717)) (node (lf 16308953267) (lf 131951999172638) (lf 16308953267) (lf 16308953267)) (node (lf 1540295949653041174) (lf 8265096213702441074752) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 140753999134936) (lf 1107976778201088038) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 963857191810515078) (lf 954873085252239432) (lf 7305793448880598712356) (lf 963857191810515078)) (node (lf 9224227824150015983770) (lf 7822338313941447966760) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 1144046260975550548) (lf 17114587295) (lf 17114587295)) (node (lf 3375385) (lf 135250333057104) (lf 3375385) (lf 3375385))) (node (node (lf 125905692598437) (lf 756690504540028956) (lf 1062968266563715120) (lf 125905692598437)) (node (lf 125907840344261) (lf 7379517380278345973806) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 137998105378828) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 747672308155727880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 1144000075715338268) (lf 9002749776382260445198) (lf 11208351879)) (node (lf 95119232770189) (lf 1144046257217454108) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 7527136373262611120182) (lf 44535523106831) (lf 44535523106831)) (node (lf 13724904574675183108148) (lf 1130533258909286422) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96217938911367) (lf 1135002774548742190) (lf 747680004737122326) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 7527046293573482151976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 1080976074177347656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548161054703804) (lf 134150821412912) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1286299) (lf 131955086164035) (lf 1098968476817162276) (lf 1286299)) (node (lf 16980091061) (lf 1135039058768003112) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 1130485978969063432) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 134150821412968) (lf 3211559) (lf 3211559))) (node (node (lf 88858040197222780681601030) (lf 9371720694350722990108) (lf 972885277557784644) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 8265060175009817395246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68726792478797) (lf 1130494775464869902) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195245) (lf 891787498379329544) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 74773770665992) (lf 90117)) (node (lf 100617059377319) (lf 783712102304301084) (lf 8707836088069808390212) (lf 100617059377319)) (node (lf 118210990497927) (lf 1135002771931119662) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429720636300764741676) (lf 891797947900542990) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7305658333200028598407) (lf 810737553727979550) (lf 747675610448707598) (lf 7305658333200028598407)) (node (lf 846771849111306380) (lf 7527028273677414498334) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523156041) (lf 9298023804341949300790) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664576213) (lf 1130538756467507222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1155209) (lf 900818892459933748) (lf 972859988790083606) (lf 1155209)) (node (lf 7986405399) (lf 9371720700947792756776) (lf 7986405399) (lf 7986405399)) (node (lf 53332287348809) (lf 131954817744968) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358953199) (lf 891820488761327684) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 33537050976269) (lf 1144026463994478659) (lf 1071946878650482724) (lf 33537050976269)) (node (lf 1564735) (lf 783720898397323308) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 85221278351368) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 1071986464089030764) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3383707) (lf 6051207673089068548108) (lf 1204363)) (node (lf 2751782949) (lf 7084369465202851627036) (lf 1153040265150922822) (lf 2751782949)) (node (lf 48933166964745) (lf 8264961099116549947444) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307497500845) (lf 1130485979774369812) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476770955) (lf 810740302842593320) (lf 78072305549326) (lf 11476770955)) (node (lf 96218744414351) (lf 1080962877219045406) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 1080980471015964726) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 1062939682415673380) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626131) (lf 864791188510081078) (lf 140747555340310) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 7896017203845363302440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 1080980472492359756) (lf 15101272265) (lf 15101272265)) (node (lf 17249050849) (lf 140750642962500) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302685) (lf 1135023667417153620) (lf 891803992664358950) (lf 1302685)) (node (lf 12819292319) (lf 1080963977670213676) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 1098963530357309448) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 7969624018563054534664) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 864780749122306076) (lf 8707754992490189996044) (lf 4630814725)) (node (lf 7046832169) (lf 900805692616146972) (lf 17180721232) (lf 7046832169)) (node (lf 119310502109321) (lf 9371846808334429126708) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773485231) (lf 137998642249748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049483) (lf 131952669949987) (lf 738671705970737172) (lf 95118293049483)) (node (lf 1369121227842879528) (lf 7527172388865490616350) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098997070630109380) (lf 7822338327135587500096) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204310323415) (lf 137999850012710) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5838725143) (lf 131954483134528) (lf 9002758795676143108132) (lf 5838725143)) (node (lf 2056381) (lf 7822284270745919422504) (lf 2056381) (lf 2056381)) (node (lf 696397) (lf 131956428505166) (lf 696397) (lf 696397)) (node (lf 3482023) (lf 140754334302278) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 6346391615862070296604) (lf 108858631045168) (lf 1400995)) (node (lf 1728707) (lf 1080981569856520236) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 85221546786828) (lf 7047274535) (lf 7047274535)) (node (lf 3359055) (lf 7305586267904576503816) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1543626759) (lf 963877533110681628) (lf 9076473702282449567758) (lf 1543626759)) (node (lf 15771984011) (lf 7896161312436369653788) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 9371900851529957670964) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 882790749182656534) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863667727) (lf 131952939393068) (lf 8781623037976501747732) (lf 43433863667727)) (node (lf 7852171285) (lf 1080981568916996126) (lf 7852171285) (lf 7852171285)) (node (lf 119311441649815) (lf 1080981571198697536) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 108862053597232) (lf 2089211) (lf 2089211))) (node (node (lf 1543675913) (lf 131954817695811) (lf 7969885242734605287460) (lf 1543675913)) (node (lf 4094074925) (lf 963862685006020648) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 1144046261109768278) (lf 17248821471) (lf 17248821471)) (node (lf 3408159) (lf 138003205652568) (lf 3408159) (lf 3408159))) (node (node (lf 125906229502117) (lf 9297915703657241051164) (lf 135247849914416) (lf 125906229502117)) (node (lf 117111747289221) (lf 9297978763947629002798) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282128667113555558440) (lf 1130537656284774412) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3514795) (lf 891787497708060680) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3342709) (lf 140746615816200) (lf 548871)) (node (lf 127005875314855) (lf 1080959578549895196) (lf 1107993268392362052) (lf 127005875314855)) (node (lf 1035937878814244998) (lf 8265105211006091182126) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507057873069) (lf 972862741193359374) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 4899282953) (lf 900827138461597726) (lf 1071934784022118414) (lf 4899282953)) (node (lf 1062952877763625100) (lf 6641602572536254922782) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396644407632502292552) (lf 9298059833138968330294) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980549813) (lf 90170355744804) (lf 16980549813) (lf 16980549813))) (node (node (lf 10134659219) (lf 954862082686738484) (lf 140747555078166) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 7527055300772736909352) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973385289) (lf 9298122893429356281928) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099197104318) (lf 972885282054144068) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12684861589) (lf 117653516173347) (lf 9076861023945032040484) (lf 12684861589)) (node (lf 8523358271) (lf 7379508371979579588652) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 891797947497889800) (lf 1990891) (lf 1990891)) (node (lf 3506479) (lf 1108015261108060268) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3506559) (lf 7305649320498383061004) (lf 1597587)) (node (lf 26940786663433) (lf 1080963976596471836) (lf 140750776762438) (lf 26940786663433)) (node (lf 44535120437257) (lf 7527136372163099492404) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855504637150434525356) (lf 1130494775867523092) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7453250302387237781643) (lf 900812295390167080) (lf 9076770939857856561166) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 7527091324072197799966) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 9298122883533751631926) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783987) (lf 1098968479434702884) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108525670533) (lf 1135014320695902262) (lf 1153040261929697302) (lf 117108525670533)) (node (lf 4362526761) (lf 7084369471799921393704) (lf 4362526761) (lf 4362526761)) (node (lf 2056415) (lf 9298122895628379537484) (lf 2056415) (lf 2056415)) (node (lf 141304224555201) (lf 972886381565771846) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1843359) (lf 131955758227542) (lf 972868785957175334) (lf 1843359)) (node (lf 17114325151) (lf 9298023798844391161900) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 140747891343368) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 639585920856735752) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 900809546141335580) (lf 972854492306014220) (lf 13221568645)) (node (lf 92919873962120) (lf 9371846795140289593372) (lf 1108004263508639832) (lf 92919873962120)) (node (lf 972888033719779464) (lf 8265060178308352278580) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080995317913796782) (lf 1130534358286712852) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11610988677) (lf 1144006675268616232) (lf 972858889278455828) (lf 11610988677)) (node (lf 1466419) (lf 7822338308443889827870) (lf 1466419) (lf 1466419)) (node (lf 1098997070629994644) (lf 9298077853035035983936) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 9372058511608756486326) (lf 137999850209318) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532435) (lf 1144019866924638272) (lf 90165322580004) (lf 118208171532435)) (node (lf 2056383) (lf 900812289685913640) (lf 2056383) (lf 2056383)) (node (lf 630813) (lf 139654083887182) (lf 630813) (lf 630813)) (node (lf 3227913) (lf 16845176912) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 8264852999531353325596) (lf 140750776483888) (lf 88253503491431971867082756)) (node (lf 46734412128261) (lf 9371954890327439704108) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 891797947766325260) (lf 7986798631) (lf 7986798631)) (node (lf 3244369) (lf 1153003977105915912) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764917767) (lf 131952335355932) (lf 7231862345302922264590) (lf 4764917767)) (node (lf 26941055082509) (lf 9371900838335818137628) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1080987067951611956) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 85222218137622) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961593105864873598982) (lf 918841538044854318) (lf 6125057705276382412822) (lf 9961593105864873598982)) (node (lf 134702859460773) (lf 9371954882630858309662) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068487) (lf 9298167925027583557696) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585663037500) (lf 118757658394672) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 5972877321) (lf 1144024269602144328) (lf 9002902910864219226148) (lf 5972877321)) (node (lf 8389107741) (lf 1080980470076440616) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 9372081019704308629600) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 1130537661385048152) (lf 3522847) (lf 3522847))) (node (node (lf 8412526040113757855906) (lf 7527046286976412385308) (lf 140753998102576) (lf 8412526040113757855906)) (node (lf 7822338331541218279556) (lf 1080969475362652206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040960235) (lf 698139315632504846) (lf 16040960235) (lf 16040960235)) (node (lf 3342691) (lf 140746615554056) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3342711) (lf 1153040260990173192) (lf 1138821)) (node (lf 127005338427527) (lf 7527082315773431414812) (lf 108858631127110) (lf 127005338427527)) (node (lf 44535120453701) (lf 9298167915131978907694) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091621) (lf 1130533258372415502) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11342520453) (lf 1008893184392585246) (lf 7969876223440722624526) (lf 11342520453)) (node (lf 61026184060967) (lf 7527055295275178770462) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513262256791076936) (lf 7896125297933001785398) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104664461525) (lf 891802896575283236) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 131953475477556) (lf 1153029266813255702) (lf 14161207443)) (node (lf 105015642742935) (lf 1080959579355201576) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 1135039060915486792) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304359002337) (lf 1062957274601717828) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 157232243326990) (lf 138546787237955) (lf 972868784883105830) (lf 157232243326990)) (node (lf 4228243487) (lf 7896017206044386557996) (lf 4228243487) (lf 4228243487)) (node (lf 1597603) (lf 972862740790706184) (lf 1597603) (lf 1597603)) (node (lf 3260721) (lf 1108016360619688046) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1409359877) (lf 878294296783290396) (lf 1153011673955860492) (lf 1409359877)) (node (lf 57727112241161) (lf 864776895597117468) (lf 118754235842640) (lf 57727112241161)) (node (lf 57730333810761) (lf 1080969475765305396) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438094895) (lf 1130511268542185492) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 42334217805837) (lf 92364211552291) (lf 1153052356020912142) (lf 42334217805837)) (node (lf 1071961176664260750) (lf 1080963976730689566) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530437) (lf 1135039059707527222) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783959) (lf 140754334023716) (lf 17114783959) (lf 17114783959))) (node (node (lf 954848892909928580) (lf 918841539252813888) (lf 747687701318516772) (lf 954848892909928580)) (node (lf 532533) (lf 7822239234749645635624) (lf 532533) (lf 532533)) (node (lf 1728667) (lf 1135039061183922252) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 1062958374113345606) (lf 3162371) (lf 3162371))) (node (node (lf 15101075613) (lf 131956429316192) (lf 9076861025044543668262) (lf 15101075613)) (node (lf 17248559295) (lf 1080973873275011116) (lf 17248559295) (lf 17248559295)) (node (lf 16443547845) (lf 698139315498287116) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 7231790284410349322248) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 918820090991370268) (lf 5534689832924518449166) (lf 11074183301)) (node (lf 11342758024) (lf 1080976071224557596) (lf 140753461166184) (lf 11342758024)) (node (lf 13758980235) (lf 963869282075787316) (lf 13758980235) (lf 13758980235)) (node (lf 141303419363565) (lf 140747891441684) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13758734477) (lf 864785690951942188) (lf 882786897804951572) (lf 13758734477)) (node (lf 12148170899) (lf 9371864810638310735902) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 1008911876090347584) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985305) (lf 1130534359494672422) (lf 17248985305) (lf 17248985305))) (node (node (lf 118209782210711) (lf 109962102161480) (lf 1098968476816900132) (lf 118209782210711)) (node (lf 1400987) (lf 1080973873006575656) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 9298167936022699835476) (lf 15101321375) (lf 15101321375)) (node (lf 3244301) (lf 138004682096720) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044026257412) (lf 6641584557038233780252) (lf 130849266335792) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 1080962878292787246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 972862741059141644) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 7969732104954111623176) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208302727) (lf 1134992876326379548) (lf 738668411193950222) (lf 11208302727)) (node (lf 59926403915789) (lf 9298167905236374257692) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 1144046258828066868) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727329169461) (lf 85222218334230) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 1008901980485607470) (lf 738672807629848598) (lf 11745222791)) (node (lf 1098981675319574692) (lf 6641602578033813061672) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8191327264458147414166) (lf 9372081002112122585152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131196) (lf 129752774836272) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 729109) (lf 954875284275494988) (lf 90166933454884) (lf 729109)) (node (lf 16980123837) (lf 1080987067146305576) (lf 16980123837) (lf 16980123837)) (node (lf 942187) (lf 1130481580922486792) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 138004547862632) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 8264916049926136627228) (lf 9002902928456405270596) (lf 1368103)) (node (lf 1630279) (lf 8265042160611307880494) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 738675560569667598) (lf 16040943787) (lf 16040943787)) (node (lf 3260777) (lf 882780300735184904) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 9076861008551869251592) (lf 1138823)) (node (lf 8486322021408760414342) (lf 8264952078723155656732) (lf 1107994367903793222) (lf 8486322021408760414342)) (node (lf 48933703852103) (lf 7379517383576880857140) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104396091565) (lf 1130538755930636302) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 900812293645844612) (lf 774711497837576227) (lf 891790798524825614) (lf 900812293645844612)) (node (lf 34637770711055) (lf 810734799580200990) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916691) (lf 963870381587415094) (lf 14295916691) (lf 14295916691)) (node (lf 9298262528114529304756) (lf 972867689868099620) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3557007381) (lf 1135014320561684532) (lf 1153030366324899862) (lf 3557007381)) (node (lf 1107989974220161190) (lf 7379508369780556333096) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384969) (lf 131955086180428) (lf 14564384969) (lf 14564384969)) (node (lf 17249067201) (lf 1098986071620747332) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671546511) (lf 1008922877850550356) (lf 7305793449980110340134) (lf 10671546511)) (node (lf 12953575599) (lf 7084369473998944649260) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 1062934733338279944) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 140753864188020) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 810737553593761820) (lf 76972793659404) (lf 2483134469)) (node (lf 2751766537) (lf 1080969474154692636) (lf 140751984590928) (lf 2751766537)) (node (lf 99135164195684672269221896) (lf 7896107282434980642868) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507192090799) (lf 137998642053140) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9887797121271134789642) (lf 963862690173468712) (lf 675621313334919188) (lf 9887797121271134789642)) (node (lf 35737416622125) (lf 8265006123018195828766) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771141) (lf 1080973874617188416) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577650871) (lf 1130511269750145062) (lf 16577650871) (lf 16577650871))) (node (node (lf 954862087519248516) (lf 1008911876090257472) (lf 7969741127546529169444) (lf 954862087519248516)) (node (lf 1564861) (lf 9297978760649094119464) (lf 1564861) (lf 1564861)) (node (lf 794709) (lf 131955623100494) (lf 794709) (lf 794709)) (node (lf 3293443) (lf 1130537660177088582) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 138554572243011) (lf 972885277557686320) (lf 319523)) (node (lf 581699) (lf 1080976072298299436) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 738675560435449868) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 666607518621007880) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1006706695) (lf 954848888547205148) (lf 6051207674188580175886) (lf 1006706695)) (node (lf 11611234443) (lf 963856087936253980) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 7896161325630509187124) (lf 59928820162629) (lf 59928820162629)) (node (lf 17181843694) (lf 747682760361295894) (lf 17181843694) (lf 17181843694))) (node (node (lf 112711552966797) (lf 107213927071788) (lf 1153030366190682132) (lf 112711552966797)) (node (lf 16308920467) (lf 8265096195010743402526) (lf 16308920467) (lf 16308920467)) (node (lf 1540295949585793046) (lf 1080980471687053376) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16510779608) (lf 1130538757541249062) (lf 16510779608) (lf 16510779608))) (node (node (lf 963870386419851410) (lf 963880277192015907) (lf 882795692287361060) (lf 963870386419851410)) (node (lf 1548349) (lf 8265060171711282511912) (lf 1548349) (lf 1548349)) (node (lf 1144037465621446814) (lf 9372081013107238862932) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3424537) (lf 138005219033168) (lf 3424537) (lf 3424537))) (node (node (lf 99517145063557) (lf 7822176177757792567324) (lf 1071975465952673840) (lf 99517145063557)) (node (lf 112713432342661) (lf 819750794927980590) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720617126) (lf 1062934733606715404) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375457) (lf 7969741112153366380552) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355835527) (lf 1144021518205829148) (lf 9076536752677232869390) (lf 13355835527)) (node (lf 130303739125925) (lf 9372080982320913285148) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806735) (lf 864791189248278582) (lf 61028331806735) (lf 61028331806735)) (node (lf 13724936101521842143284) (lf 1071941933532561430) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 783713206178758790) (lf 1135002771931029550) (lf 7305658333195195957270) (lf 783713206178758790)) (node (lf 1098981675319459988) (lf 774711500119310376) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798001593970114710) (lf 9298077857433082495048) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089087) (lf 138005084799024) (lf 2089087) (lf 2089087))) (node (node (lf 1302683) (lf 131955087138892) (lf 1107975676206120996) (lf 1302683)) (node (lf 12684992669) (lf 1144046258022760488) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 738675560167014408) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 138005084799080) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120685952419553314) (lf 6641611578635998052380) (lf 107759119499332) (lf 88859811120685952419553314)) (node (lf 98531217785703672605851654) (lf 1080976072432517166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792478765) (lf 85221681004558) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244397) (lf 7969885227341442498568) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 1062924286098538504) (lf 155653)) (node (lf 96218610196615) (lf 7822203199355556839452) (lf 8781623064364780814404) (lf 96218610196615)) (node (lf 127008023044231) (lf 8265096203806836424750) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788191944442740780) (lf 1130512367651176462) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1122313) (lf 810734798842003486) (lf 1153012773601722382) (lf 1122313)) (node (lf 1062952877763674276) (lf 7895963155152276619294) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412365) (lf 900819986267308086) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576181) (lf 140754333909014) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9530605704) (lf 900827139937992756) (lf 82470351798294) (lf 9530605704)) (node (lf 30239992635415) (lf 6641611585233067819048) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288983) (lf 7896161336625625464904) (lf 6510288983) (lf 6510288983)) (node (lf 9445881521099734106334) (lf 1130512371275055172) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1946329101) (lf 1144026468625399884) (lf 1098968476817358884) (lf 1946329101)) (node (lf 4362592311) (lf 8264925065921484406828) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 137997836484616) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 1130534364192292972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1153003977374351372) (lf 1335435)) (node (lf 22542605918217) (lf 7379517370382741323804) (lf 1071965570348154950) (lf 22542605918217)) (node (lf 57729259986953) (lf 1080963978207084596) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127393965) (lf 738675560972320788) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624254603) (lf 819747502097350696) (lf 140747018469390) (lf 13624254603)) (node (lf 131403384971431) (lf 9297969747952281223198) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 9298113876334496874550) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390102) (lf 1130533259848810532) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525670547) (lf 918834384642531382) (lf 972859989864153110) (lf 117108525670547)) (node (lf 4362526773) (lf 8264952085320225423400) (lf 4362526773) (lf 4362526773)) (node (lf 1008925627905638600) (lf 9298113888429124780108) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17249050817) (lf 140754334285892) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953313437) (lf 1144030862041055299) (lf 1153030367398641702) (lf 12953313437)) (node (lf 17114325175) (lf 7379562415175108132908) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 1130537656016338952) (lf 7315693605) (lf 7315693605)) (node (lf 3473729) (lf 630578721601978376) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 864776894858919964) (lf 1153030365653811212) (lf 9463472261)) (node (lf 57727649128457) (lf 7822320292945868685340) (lf 1108015258624950352) (lf 57727649128457)) (node (lf 118760746303684) (lf 918833285265195060) (lf 118760746303684) (lf 118760746303684)) (node (lf 140203773452463) (lf 1062934734143586324) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093899) (lf 131952670957608) (lf 7305649324896429572116) (lf 112710479093899)) (node (lf 1369129474381430828) (lf 7896107270340352737310) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 972894631594852500) (lf 7896125303430559924288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204310323383) (lf 972868789379727398) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5838921751) (lf 1135012670153392192) (lf 1153012775078117412) (lf 5838921751)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 1024085) (lf 1135030259721961550) (lf 1024085) (lf 1024085)) (node (lf 3547567) (lf 118757658394704) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 7084261378811794538524) (lf 1062958370958917680) (lf 1466531)) (node (lf 1613893) (lf 9298122878036193493036) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 137998104920076) (lf 7449927751) (lf 7449927751)) (node (lf 3457359) (lf 675614716265152520) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617368583) (lf 1008895937198424092) (lf 1153003977508569102) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 8265096193911231774748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 8265105214304626065460) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662547) (lf 1130511268676403222) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961448981879698046982) (lf 810743601377476654) (lf 1153040261795479572) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 9298122870339612098590) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 9298122889031309770816) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 138001997414448) (lf 2056435) (lf 2056435))) (node (node (lf 188437) (lf 131954818703432) (lf 891802893152731172) (lf 188437)) (node (lf 8389107765) (lf 1008898681950814248) (lf 8389107765) (lf 8389107765)) (node (lf 17248821465) (lf 9372081014206750490710) (lf 17248821465) (lf 17248821465)) (node (lf 3440927) (lf 1130533263338471512) (lf 3440927) (lf 3440927))) (node (node (lf 125905692565637) (lf 6641602571436743295004) (lf 17180721200) (lf 125905692565637)) (node (lf 125907840311429) (lf 9371765740242601426990) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621353597059530792) (lf 1107970729880502284) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3539297) (lf 74772159791112) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155659) (lf 3162487) (lf 972852293282758664) (lf 155659)) (node (lf 127004935774343) (lf 9297942725255005323292) (lf 140750642544708) (lf 127004935774343)) (node (lf 8486466154191170060422) (lf 1080981569990737966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639757) (lf 85221681463310) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9740205152082650513412) (lf 918821190502998046) (lf 1107963581577953294) (lf 9740205152082650513412)) (node (lf 1433647) (lf 7527046288075924013086) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292552) (lf 9371846809433940754486) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16443547861) (lf 137999715532836) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 963869282075697204) (lf 7305793441184017317910) (lf 12013707411)) (node (lf 100617327796375) (lf 783718699374067752) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 1080987069293789256) (lf 6510288969) (lf 6510288969)) (node (lf 9408965512754617893054) (lf 1130522266879852612) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684861581) (lf 123151745400899) (lf 882796790993518630) (lf 12684861581)) (node (lf 4228309039) (lf 7527082324569524437036) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1130512367248523272) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 1130538762238869612) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 734173611149213724) (lf 738667310071709708) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 9297978754052024352796) (lf 9076861042636729712710) (lf 57727649128487)) (node (lf 57730333745221) (lf 864790089736650804) (lf 57730333745221) (lf 57730333745221)) (node (lf 9298226494919463764140) (lf 85222083657748) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155085) (lf 900827139132686376) (lf 1153040261392826382) (lf 1155085)) (node (lf 855780147877691534) (lf 819741998834958366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704818709) (lf 1080987068085829686) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 1130537657895387172) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136348821) (lf 900825483422752832) (lf 1107967979624923158) (lf 117110136348821)) (node (lf 532535) (lf 7379517376979811090472) (lf 532535) (lf 532535)) (node (lf 1826971) (lf 1080987069562224716) (lf 1826971) (lf 1826971)) (node (lf 17248952545) (lf 1130522267014070342) (lf 17248952545) (lf 17248952545))) (node (node (lf 15101075615) (lf 1135024762163740739) (lf 8781623047872106397734) (lf 15101075615)) (node (lf 9371810785588483047582) (lf 7527172396562072010796) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443613413) (lf 140754333794312) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 5534689829625983565832) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 900805692213452828) (lf 8707836057283482812428) (lf 10000375941)) (node (lf 11342758052) (lf 918820091125661724) (lf 140751984722008) (lf 11342758052)) (node (lf 118760746303624) (lf 1080976072835170356) (lf 118760746303624) (lf 118760746303624)) (node (lf 1144046262788374702) (lf 1098963531162615828) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 13758472325) (lf 783720904101576748) (lf 81370840170516) (lf 13758472325)) (node (lf 3691421747) (lf 7896125284738862252062) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 9371864829330008408128) (lf 1761367) (lf 1761367)) (node (lf 17249001717) (lf 1062940781927301158) (lf 17249001717) (lf 17249001717))) (node (node (lf 118209782145171) (lf 918844280247222307) (lf 972867685371478052) (lf 118209782145171)) (node (lf 1466539) (lf 7822320299542938452008) (lf 1466539) (lf 1466539)) (node (lf 1024029) (lf 8265105231896812109908) (lf 1024029) (lf 1024029)) (node (lf 3293449) (lf 129752774836304) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044227608610) (lf 1080950782456741916) (lf 118753162035248) (lf 88255274414894044227608610)) (node (lf 97926681115943860034904130) (lf 1135039059036438572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6912794663) (lf 1130512367516958732) (lf 6912794663) (lf 6912794663)) (node (lf 3293521) (lf 6125057697579801018376) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4765048839) (lf 131951864864796) (lf 7305649321597894688782) (lf 4765048839)) (node (lf 59926672416805) (lf 1080981568782778396) (lf 59926672416805) (lf 59926672416805)) (node (lf 129756131049668) (lf 9298167918430513791028) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007157) (lf 137998776270870) (lf 2007157) (lf 2007157))) (node (node (lf 10671480971) (lf 95668451000366) (lf 738672805482364950) (lf 10671480971)) (node (lf 134702859460757) (lf 1144046257351671838) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609976533143) (lf 9371954901322555981888) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224719085) (lf 138003205521456) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 729111) (lf 112161125417036) (lf 9076689887159191650340) (lf 729111)) (node (lf 12953559221) (lf 9298113868637915480104) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 698134917183275016) (lf 942181) (lf 942181)) (node (lf 3178789) (lf 1130538760896692312) (lf 3178789) (lf 3178789))) (node (node (lf 8412490009117514285188) (lf 774704903049543708) (lf 891820483728162884) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 9298023799943902789678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 1130484879860072462) (lf 15906726091) (lf 15906726091)) (node (lf 3178857) (lf 7305793433487435923464) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1062924286098735112) (lf 1204357)) (node (lf 6715398561535624495238) (lf 810733700068573212) (lf 1062958370958999622) (lf 6715398561535624495238)) (node (lf 48933166964805) (lf 9371954891426951331886) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507057823949) (lf 1071941932995690510) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13490004101) (lf 131951999082526) (lf 882783599270068238) (lf 13490004101)) (node (lf 34637904994319) (lf 8264925058224903012382) (lf 34637904994319) (lf 34637904994319)) (node (lf 1513262256791060552) (lf 8265060179407863906358) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664461493) (lf 1130512369127571492) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 131954483036212) (lf 891795194960723990) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 9371729708147047514152) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 9372081006510169096264) (lf 14564384981) (lf 14564384981)) (node (lf 141304359002305) (lf 1130533261996294212) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 157234323775510) (lf 138551552344142) (lf 91266444820518) (lf 157234323775510)) (node (lf 8523341871) (lf 8264952087519248678956) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 1130522262853320712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309873) (lf 1130538762373087342) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 878296495806578716) (lf 891789696731316236) (lf 2483101701)) (node (lf 3288670245) (lf 7822284264148849655836) (lf 1062968266563715152) (lf 3288670245)) (node (lf 48933703852041) (lf 9298023803242437673012) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584176538450182222) (lf 891797948303196180) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9887652997285959254020) (lf 92369916117032) (lf 6124994653782087483412) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 9297978755151535980574) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 7527172407557188288576) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783927) (lf 91269867372582) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087519248530) (lf 954868685058244672) (lf 7231871364596804927524) (lf 954862087519248530)) (node (lf 434217) (lf 7896026211044618059816) (lf 434217) (lf 434217)) (node (lf 2056395) (lf 1144046260438679628) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 1130533262130511942) (lf 3187075) (lf 3187075))) (node (node (lf 1843393) (lf 1135030259721961539) (lf 1153052357631524902) (lf 1843393)) (node (lf 17248559293) (lf 918828887218683948) (lf 17248559293) (lf 17248559293)) (node (lf 16443547813) (lf 1130484879725854732) (lf 16443547813) (lf 16443547813)) (node (lf 3162439) (lf 7305577260705321746440) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 918841536836894748) (lf 6051198666989325418510) (lf 13221666949)) (node (lf 11342741640) (lf 9298077833243826683932) (lf 9076870070726705397868) (lf 11342741640)) (node (lf 15772246155) (lf 1008905279020580916) (lf 15772246155) (lf 15772246155)) (node (lf 140753663541484) (lf 140754333892628) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95118293049477) (lf 900814494413422636) (lf 1153029266679037972) (lf 95118293049477)) (node (lf 16308936883) (lf 963857187447881758) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 131954280874048) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134936) (lf 1098969578946330662) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 118209782145159) (lf 109964249645128) (lf 1107975676205858852) (lf 118209782145159)) (node (lf 2056363) (lf 9298059825442386935848) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 9371954912317672259668) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 134150821412944) (lf 3162383) (lf 3162383))) (node (node (lf 99517413531813) (lf 7379454319987958022172) (lf 17180524592) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 9297969756748374245422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1130522263121756172) (lf 16577781959) (lf 16577781959)) (node (lf 3539287) (lf 738665112659066888) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 8707601871202370748430) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 9371954881531346681884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129756131000460) (lf 9372080995515052818484) (lf 129756131000460) (lf 129756131000460)) (node (lf 13724936101522781798452) (lf 137998776467478) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745353871) (lf 1008913530592428078) (lf 7969732112650693017622) (lf 11745353871)) (node (lf 1098981675319574676) (lf 6715389554328785485864) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061571222) (lf 918844280381472840) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606975676) (lf 138004547862576) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 729097) (lf 963882476215304259) (lf 1062939679261327396) (lf 729097)) (node (lf 12685058221) (lf 9298167911833444024360) (lf 12685058221) (lf 12685058221)) (node (lf 942147) (lf 698139315229851656) (lf 942147) (lf 942147)) (node (lf 3326245) (lf 130852286480488) (lf 3326245) (lf 3326245))) (node (node (lf 30239724216359) (lf 1080958479038251036) (lf 9076689904751377694788) (lf 30239724216359)) (node (lf 47834058006599) (lf 918829986730311726) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234301610) (lf 1130493675953225742) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309929) (lf 9076680864566774104072) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 6051171644292049518604) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1080962877084827676) (lf 140750776565830) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 7527091336166825705524) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057627309) (lf 140747891392526) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1138699) (lf 774711505823563816) (lf 9076689875064563744782) (lf 1138699)) (node (lf 61026049777679) (lf 7822230222052832739358) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 1008906378532208694) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1130522264732368932) (lf 2023543) (lf 2023543))) (node (node (lf 5704491029) (lf 1144013272338382900) (lf 972859988790345750) (lf 5704491029)) (node (lf 1107989974220161174) (lf 7527082322370501181480) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622493385) (lf 1135019264605536332) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304358904033) (lf 1130537660042870852) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12819095703) (lf 131955623100483) (lf 882796791798988838) (lf 12819095703)) (node (lf 12953575583) (lf 7379517379178834346028) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 1130533257969762312) (lf 7047258181) (lf 7047258181)) (node (lf 3473723) (lf 140754334679156) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 810733699330375708) (lf 140746883989516) (lf 4630618117)) (node (lf 7046766629) (lf 9298023790048298139676) (lf 129749620686928) (lf 7046766629)) (node (lf 119310502125765) (lf 8265042163909842763828) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203907735783) (lf 972862741596012564) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537246859) (lf 963877533915988008) (lf 7969669061156398088212) (lf 10537246859)) (node (lf 35737416622121) (lf 1080969474288910366) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307415701) (lf 9298059838636526469184) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310421719) (lf 891803996086911014) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237015) (lf 1008913531800387648) (lf 747687705076613156) (lf 1237015)) (node (lf 1548467) (lf 7379562412976084877352) (lf 1548467) (lf 1548467)) (node (lf 794701) (lf 1135023662652096590) (lf 794701) (lf 794701)) (node (lf 3326211) (lf 1107994370387132486) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 138554572824700) (lf 107759119401008) (lf 417827)) (node (lf 1614019) (lf 9371864818334892130348) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1130493675819008012) (lf 7449944167) (lf 7449944167)) (node (lf 3293511) (lf 8781316786604770230280) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543577607) (lf 954870333855924252) (lf 675618012652552206) (lf 1543577607)) (node (lf 15772000427) (lf 1008892084881047580) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 8265096207105371308084) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181843692) (lf 1130494776001740822) (lf 17181843692) (lf 17181843692))) (node (node (lf 7527046286980775231620) (lf 963864884029186092) (lf 972858889278717972) (lf 7527046286980775231620)) (node (lf 1482805) (lf 1080980469405351966) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 9298113881832055013440) (lf 119311441748119) (lf 119311441748119)) (node (lf 17181884632) (lf 140754334040102) (lf 17181884632) (lf 17181884632))) (node (node (lf 963870385950048390) (lf 963880284506996808) (lf 7969876235535350530084) (lf 963870385950048390)) (node (lf 4362575917) (lf 1080976072029863976) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1080987070233313366) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 17181139024) (lf 3375389) (lf 3375389))) (node (node (lf 125906229469349) (lf 7895963154052764991516) (lf 1108004263508508720) (lf 125906229469349)) (node (lf 125908377215173) (lf 7896026214343152943150) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621353597059760200) (lf 1130533258238197772) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3440993) (lf 747672311913824264) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208417415) (lf 756694358199435294) (lf 1153011674090078222) (lf 11208417415)) (node (lf 103915460010125) (lf 6715371534432717832222) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197523471) (lf 7822284278442500816950) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980549875) (lf 1130534358420930582) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722761) (lf 819754099167117364) (lf 1153012774138593302) (lf 9597722761)) (node (lf 1499191) (lf 7822194198753371848744) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9371864833728054919240) (lf 1777753) (lf 1777753)) (node (lf 210015244697662) (lf 135250333057072) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1269907) (lf 1135019267223158860) (lf 140748494864420) (lf 1269907)) (node (lf 16980091053) (lf 9372080988917983051816) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 1130493675550572552) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 135250333057128) (lf 3260711) (lf 3260711))) (node (node (lf 88859811084653856798556166) (lf 7084333436405832597532) (lf 1107993268392165444) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 9298077843139431333934) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792233005) (lf 137998239137806) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309933) (lf 891787499989942280) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 1071931485487497224) (lf 286725)) (node (lf 127005338443943) (lf 7895990175650529263644) (lf 1153040265016705092) (lf 127005338443943)) (node (lf 1035945575462789314) (lf 1080980470479093806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104396091627) (lf 85221681266702) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 4899020807) (lf 819741998096760862) (lf 972855590743572494) (lf 4899020807)) (node (lf 1062944631225090188) (lf 8264898036627138740254) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412361) (lf 7896107283534492270646) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980549861) (lf 747687708499165220) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 918833285130903604) (lf 1098960780235505686) (lf 1204243)) (node (lf 65424633258023) (lf 6715398561528040243240) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 9298113886230101524552) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099734106302) (lf 107762542051396) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1279055281468375052) (lf 116553870327875) (lf 1107975676206317604) (lf 1279055281468375052)) (node (lf 4362592303) (lf 1080959579623637036) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 882790748243132424) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 1099008061853302892) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3441023) (lf 6125057699778824273932) (lf 1597579)) (node (lf 57727112241189) (lf 7527091322972686172188) (lf 1098987168515031110) (lf 57727112241189)) (node (lf 48933703852101) (lf 9297978767246163886132) (lf 48933703852101) (lf 48933703852101)) (node (lf 9298240007368016167116) (lf 1130493676355878932) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11476787339) (lf 864783498371137576) (lf 972855591817641998) (lf 11476787339)) (node (lf 105015105872015) (lf 7084369466302363254814) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385237) (lf 8265105215404137693238) (lf 5973385237) (lf 5973385237)) (node (lf 13798732086116386390070) (lf 1071946881670430756) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 117110136283283) (lf 1008913531129298998) (lf 8781623039076013375510) (lf 117110136283283)) (node (lf 3691421737) (lf 1080962877890134056) (lf 3691421737) (lf 3691421737)) (node (lf 1827027) (lf 9371900864724097204300) (lf 1827027) (lf 1827027)) (node (lf 141304224686305) (lf 108862053679174) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15100797085) (lf 1008923970718318659) (lf 972868784883367974) (lf 15100797085)) (node (lf 12819226783) (lf 8265006130714777223212) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 1107970729612066824) (lf 7852564549) (lf 7852564549)) (node (lf 3522881) (lf 6051171642093026263048) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 878307490923020316) (lf 972854491232206860) (lf 10000343173)) (node (lf 7046766601) (lf 7896107269240841109532) (lf 1062968266563846232) (lf 7046766601)) (node (lf 972888033719779464) (lf 7822338320538517733428) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1144046262788374758) (lf 1130533258775068692) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 112711552835723) (lf 131954482937896) (lf 738671708118220820) (lf 112711552835723)) (node (lf 1369129474381430824) (lf 8265042151815214858270) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1098997070630109332) (lf 8265060184905422045248) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140204310192311) (lf 1130522264866586662) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447049751) (lf 1135012667535679552) (lf 882795691481890852) (lf 47832447049751)) (node (lf 1564843) (lf 9298023796645367906344) (lf 1564843) (lf 1564843)) (node (lf 696349) (lf 1144037459110920270) (lf 696349) (lf 696349)) (node (lf 3178761) (lf 138003205521488) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 7379409283991684235292) (lf 1071965570347876400) (lf 1351717)) (node (lf 46734412161093) (lf 1080987067414741036) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 882790748511567884) (lf 7449927719) (lf 7449927719)) (node (lf 3178833) (lf 7969669054559328321544) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764852231) (lf 1008892084880957468) (lf 6125057700878335901710) (lf 4764852231)) (node (lf 1417261) (lf 1080980469271134236) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1080981570393391156) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 891797948437413910) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961593097067773902854) (lf 819750800632234030) (lf 140747421319188) (lf 9961593097067773902854)) (node (lf 99517816152213) (lf 1080987066475216926) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 9371909865326282195008) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 10402529328) (lf 2056427) (lf 2056427))) (node (node (lf 5972877333) (lf 1135017065582231619) (lf 8707755005684329529380) (lf 5972877333)) (node (lf 4094009373) (lf 131952670261288) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668568) (lf 1135039062526099552) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473695) (lf 1071975468972752984) (lf 3473695) (lf 3473695))) (node (node (lf 125906229436549) (lf 7084324429206577840156) (lf 1108015258624950320) (lf 125906229436549)) (node (lf 125908377182341) (lf 7527136368864564609070) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621353596925313064) (lf 1130538755796418572) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3162467) (lf 972852292208689160) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 8707836055084459556872) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 7084360458003596869660) (lf 9076861041537218084932) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 9298122879135705120814) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639725) (lf 137998239596558) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342520455) (lf 954849988058832926) (lf 140747018207246) (lf 11342520455)) (node (lf 26941189349391) (lf 8264916051025648255006) (lf 26941189349391) (lf 26941189349391)) (node (lf 1513254010252525640) (lf 918834384776822838) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16443547829) (lf 882795697320525860) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161191059) (lf 1008905279020490804) (lf 882787995705966614) (lf 14161191059)) (node (lf 135801968418983) (lf 7895990182247599030312) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691792317210438565960) (lf 9298167929425630068808) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17249067261) (lf 107762542248004) (lf 17249067261) (lf 17249067261))) (node (node (lf 846763051944411276) (lf 16106766403) (lf 891803990382477350) (lf 846763051944411276)) (node (lf 4228309023) (lf 810742496161595436) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 85221278613512) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 140753327317100) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 711654507528044572) (lf 7969732107153134878732) (lf 1089541)) (node (lf 2751782921) (lf 7379562406379015110684) (lf 1153052359779008582) (lf 2751782921)) (node (lf 48933166948361) (lf 7822284277342989189172) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 137998641790996) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888523) (lf 918826688060915747) (lf 140747018665998) (lf 24740957888523)) (node (lf 1071961176664260774) (lf 7896026205547059920926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 9298167919530025418806) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 1130538757407031332) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136283269) (lf 900827140743299136) (lf 140747555536918) (lf 117110136283269)) (node (lf 450601) (lf 7527091329569755938856) (lf 450601) (lf 450601)) (node (lf 1728715) (lf 9298167931624653324364) (lf 1728715) (lf 1728715)) (node (lf 17248952513) (lf 108862053875782) (lf 17248952513) (lf 17248952513))) (node (node (lf 1581213) (lf 1144031961552699459) (lf 1107976775717945382) (lf 1581213)) (node (lf 1581121) (lf 900814488709169196) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 698136016963354636) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 6051198663690790535176) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 900827138327379996) (lf 1153040261258608652) (lf 11074117765)) (node (lf 92919873962120) (lf 7822338307344378200092) (lf 9076861052532334362712) (lf 92919873962120)) (node (lf 118760746287240) (lf 9298077846437966217268) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144046262788341934) (lf 1130537656821645332) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 11611119757) (lf 878297596391964716) (lf 7305793440084505690132) (lf 11611119757)) (node (lf 7717969971) (lf 1080976071358775326) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254343) (lf 954868679756595264) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896665) (lf 1130533259983028262) (lf 16577896665) (lf 16577896665))) (node (node (lf 100615985488007) (lf 918844280247222339) (lf 90166933192740) (lf 100615985488007)) (node (lf 1466523) (lf 7896107275837910876200) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 1080981572540874836) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 138004547862608) (lf 3326217) (lf 3326217))) (node (node (lf 88255274378863047984037892) (lf 9297870667660967264284) (lf 6979977264) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 7527082325669036064814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 85221547048972) (lf 16577847527) (lf 16577847527)) (node (lf 3391829) (lf 738665108900970504) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9597689991) (lf 131954482839580) (lf 738668409583337486) (lf 9597689991)) (node (lf 59926672416781) (lf 9298122869240100470812) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713499443340) (lf 9371954894725486215220) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727329415253) (lf 972862741730230294) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222795) (lf 107214061289518) (lf 7231862349700968775702) (lf 11745222795)) (node (lf 134702322458773) (lf 9372080983420424912926) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1135039060378615872) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664527037) (lf 10402725936) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 172041) (lf 112163272900684) (lf 1153030367264423972) (lf 172041)) (node (lf 12953559213) (lf 1080981569588084776) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 1130480481410842632) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 140754334449752) (lf 3195173) (lf 3195173))) (node (node (lf 8412526037914533249156) (lf 7822194192156302082076) (lf 7969885260326791331908) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 7527172397661583638574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 698140415144149006) (lf 15906726059) (lf 15906726059)) (node (lf 3211625) (lf 882780299124572168) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1107960283043528712) (lf 1335429)) (node (lf 8486322024707362447522) (lf 7822230220953321111580) (lf 1071965570347958342) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 1135039059170656302) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823917) (lf 1130534357884059662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 110512261111941) (lf 131954482855966) (lf 891790796914212878) (lf 110512261111941)) (node (lf 61026184060943) (lf 1080959578684112926) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 1080976072969388086) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 90170356006948) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220629) (lf 1135006073083625524) (lf 7969885235038023893014) (lf 1220629)) (node (lf 135801968320663) (lf 6715425583125804515368) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 954875276826361932) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249067249) (lf 1071964473856475204) (lf 17249067249) (lf 17249067249))) (node (node (lf 157234323775502) (lf 963886874261880899) (lf 1107976775717486630) (lf 157234323775502)) (node (lf 8523341855) (lf 1080962878158569516) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 85221278810120) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 140754334629998) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 783715955829489692) (lf 76971183046668) (lf 4630585349)) (node (lf 26940786647049) (lf 7896071240443822080028) (lf 1071975465952673872) (lf 26940786647049)) (node (lf 57729796874249) (lf 7527172400960118521908) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503516619794991923246) (lf 1130512368053829652) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887797112474035109892) (lf 107213658636328) (lf 675621311187435540) (lf 9887797112474035109892)) (node (lf 8781505959233624260750) (lf 9371765731446508404766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 900825483825446976) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781975) (lf 137999849750566) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087049461892) (lf 954868679756505152) (lf 7305658340891777351716) (lf 954862087049461892)) (node (lf 532521) (lf 8264961092519480180776) (lf 532521) (lf 532521)) (node (lf 1663131) (lf 9372081008709192351820) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 1071965573368102982) (lf 3195139) (lf 3195139))) (node (node (lf 123158188507292) (lf 1135030264486920288) (lf 891820483057057840) (lf 123158188507292)) (node (lf 140750441922748) (lf 7822338316140471222316) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 698140415009931276) (lf 15369543845) (lf 15369543845)) (node (lf 3211591) (lf 666607517010395144) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 89620667285532) (lf 8781316789903305113614) (lf 13221798021)) (node (lf 3154485291) (lf 9371864809538799108124) (lf 9076897092324469669996) (lf 3154485291)) (node (lf 1053954476615417994) (lf 131953475567668) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175186156) (lf 738675561106538518) (lf 16175186156) (lf 16175186156))) (node (node (lf 112710479093893) (lf 918828892922937388) (lf 891794095449096212) (lf 112710479093893)) (node (lf 12282388627) (lf 1008893184392675358) (lf 12282388627) (lf 12282388627)) (node (lf 1540279456911376406) (lf 1135012667535769664) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 17181884660) (lf 1130537658029604902) (lf 17181884660) (lf 17181884660))) (node (node (lf 819742003734659206) (lf 954873077803057219) (lf 140748494602276) (lf 819742003734659206)) (node (lf 2056347) (lf 9371846801737359360040) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 1135039061720793172) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 138005084799056) (lf 3244303) (lf 3244303))) (node (node (lf 95119098552453) (lf 7527028272577902870556) (lf 118754235842608) (lf 95119098552453)) (node (lf 117111747322053) (lf 7084369475098456277038) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 85221547245580) (lf 16577781927) (lf 16577781927)) (node (lf 3277145) (lf 1153011673687425032) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10134610055) (lf 1144003926019784732) (lf 8781388847497343172622) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 1135039057962696732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028331806791) (lf 7379562420672666271798) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724936101522781667380) (lf 1062934734277804054) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 96217938911371) (lf 131953073610798) (lf 738672809240461334) (lf 96217938911371)) (node (lf 1098977826827436180) (lf 7379472340983537303592) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 7822338331533634011208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606910140) (lf 138004682096688) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1261056275651919880) (lf 1008918473160097859) (lf 1071946878650286116) (lf 1261056275651919880)) (node (lf 12685058205) (lf 9371954888128416448552) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 698140414741495816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 138004682096744) (lf 3162407) (lf 3162407))) (node (node (lf 30239724199943) (lf 9297933718055750565916) (lf 1153030369411907652) (lf 30239724199943)) (node (lf 98531217821735768226848834) (lf 7822338317239982850094) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941613) (lf 747682759824424974) (lf 1941613) (lf 1941613)) (node (lf 3342697) (lf 1153029265873731592) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1152999579327774732) (lf 1335431)) (node (lf 1384489) (lf 9297969746852769595420) (lf 972886378143219782) (lf 1384489)) (node (lf 44535120453641) (lf 819754093462863924) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590605) (lf 140754333843470) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1006739467) (lf 878296496611885096) (lf 1153030365788028942) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 7896017198347805163550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 131953609785398) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260759) (lf 90170356203556) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5704687637) (lf 1144013269854871604) (lf 82470352060438) (lf 5704687637)) (node (lf 1107986125593821334) (lf 810740297138339880) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272277) (lf 7896161338824648720460) (lf 15101272277) (lf 15101272277)) (node (lf 141304358904001) (lf 1107993270875504708) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 14966579351) (lf 131955624009812) (lf 7969876236634862157862) (lf 14966579351)) (node (lf 17114341567) (lf 7527091331768779194412) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 1071941932593037320) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 140754334695542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 819744752848519196) (lf 7969876222341210996748) (lf 2483200005)) (node (lf 57727112224777) (lf 9371810766343270563868) (lf 130849266532432) (lf 57727112224777)) (node (lf 110514274869385) (lf 1080973873811882036) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192058031) (lf 1130522263658627092) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11610988683) (lf 1008898686447255592) (lf 675621314945531924) (lf 11610988683)) (node (lf 35737416605737) (lf 9298023791147809767454) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771093) (lf 9371846814931498893376) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204310421687) (lf 1130512369261789222) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 2080563219) (lf 131954281570368) (lf 8707610890496253411364) (lf 2080563219)) (node (lf 1548459) (lf 7527136365566029725736) (lf 1548459) (lf 1548459)) (node (lf 1024097) (lf 131955757334606) (lf 1024097) (lf 1024097)) (node (lf 3350935) (lf 1130538759688732742) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 139654083887171) (lf 108857020432432) (lf 1351843)) (node (lf 1630403) (lf 1080980470344876076) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 747682759690207244) (lf 7986815079) (lf 7986815079)) (node (lf 3342663) (lf 1153002877594271752) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 963859940924637212) (lf 7305586271203111387150) (lf 2617319431)) (node (lf 11745452171) (lf 131951864954908) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 1080980470881746996) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990771) (lf 85222217875478) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 1008900880973979692) (lf 81370840432660) (lf 1171471)) (node (lf 3557072917) (lf 9298113863140357341214) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881943) (lf 9371900858127027437632) (lf 122610110881943) (lf 122610110881943)) (node (lf 17181868248) (lf 107762541953072) (lf 17181868248) (lf 17181868248))) (node (node (lf 963870386419851398) (lf 1008916280780783688) (lf 882795693897973796) (lf 963870386419851398)) (node (lf 4362575901) (lf 9298077839840896450600) (lf 4362575901) (lf 4362575901)) (node (lf 193520556769360) (lf 9298167937122211463254) (lf 193520556769360) (lf 193520556769360)) (node (lf 3391773) (lf 17181925456) (lf 3391773) (lf 3391773))) (node (node (lf 125905424130181) (lf 8264898035527627112476) (lf 140751984590896) (lf 125905424130181)) (node (lf 117111478853765) (lf 8264961095818015064110) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621353597059760168) (lf 1071941932861472780) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3473761) (lf 1153012773199069192) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355901063) (lf 878294296917508126) (lf 747675606690611214) (lf 13355901063)) (node (lf 130304812884133) (lf 7084306415907579953182) (lf 130304812884133) (lf 130304812884133)) (node (lf 1504246261309030414) (lf 8265006136212335362102) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 16443662549) (lf 1130537656955863062) (lf 16443662549) (lf 16443662549))) (node (node (lf 1171597) (lf 864790095440904244) (lf 891795194289455126) (lf 1171597)) (node (lf 3691307031) (lf 7895981175048344272936) (lf 3691307031) (lf 3691307031)) (node (lf 48934106603593) (lf 963880277192065096) (lf 48934106603593) (lf 48934106603593)) (node (lf 210015244632126) (lf 138005219033136) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1269899) (lf 1135019264605519939) (lf 972867686445547556) (lf 1269899)) (node (lf 16980091037) (lf 6641611587432091074604) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 747682759421771784) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 138005219033192) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120682653817520134) (lf 7379481341585722294300) (lf 140750642348100) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 9371864819434403758126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590604) (lf 882790748645785614) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3342701) (lf 1153030365385375752) (lf 3342701) (lf 3342701)))))))
set_option maxRecDepth 524288 in
private def p38904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d343cf87d90f7e1dfc1fe8145277950162e2847d07f5500e17f93bc82bf07040af54018d760c7a9f1c06d27c54ffe0b990c6a7fb05b48b853fb8d7613da9fcc26f22e94fde1de83eea7ab4ef49a182fd27aa45ea9fac3fb27e703a43ab87b8a7e315ec32553ef8a5e14a427853ed869a0ab29f5c10120dd4fa60fe82c726534ca43bb53e7867e0ab29f2c2ff03fd4f661de805127b14f4e25e84bf27a6456a9f1d3b327524d0e0dd934287a30f442319174a7c317a430153df89c64d629eec5870b1200b29edc3bb06124e0c9de93a9a7521ef29ecc46b07d94f5e233853889cf139c29c53d589ca05729e9c5a722f14f463558594a79f01849d9430f861e0c541ac53cd83364d623f4c8190fd215da10dc1c104354f2e40b880c900b1ef431b87d910094f260dd805f2687172c9a153c7877200dc1e953c5899a0bf40ae53c389da14e29e0c26106b14cce99987aca77f00dc9ca53bd837617340ff53bb852207f29dcc28d01f54ede3de93a903f94ed60c4804d25f94ece1dd85c9099e0ff29c3d3870f014ec600880210b6612ec1f753af897a04ca9d6d2950f6d4eae0b490f2a7531f643bf53a78a5211b29d2c5990bc54e8e2e786cb2743162c328539fa732178a9cec5e327370fec9ccd30f0fd94e5e14981fca72b0ee42d384a907a54c6e0c5936289f30efc21f931a89ef13dc29384f8a72702049575391892e13d29c7c6630b6616529c6c4ab07a54e2e2d984bb26391e9e1de87a6a7130c249b753878f3e1fdc2ef5385806a00c481653838b9213541fe5381833e4d629bfc7d90e994df6038809a8643175403a840c863f0c7c1a28320a60706e4981536f83764dba9bdc1bb060208c40ff932b0bc94de632586510e2e1c229bbc1bb052207f407293758ef61d5e4078756a6e700540088156a6e300440ac536f8b8601a40ff4407877e101a9b6c07b08150bee0ed812f05ef0bec19e82f6a6d70e5c9b4c6fd0fa749a40ca415f81021f4a0adc15f003a056a9b3c6b525b94d960df804f03d14d8e08581308f0f201c3c353618b82178a9afc5b703e14d7618b824c897312e429c421d87460e9c10e535b87420c629acc10b02b14d5e3cf87f6a51b16bc94641cf837200ec13981cea6ab042c09b5353825a0bd29a8c1c1269f175c10e482787364a823cbc827102a1e5a9a6c4990cd54d2e9a387b6a6931fbc9a3c81910114d160e1825b00594c960309324a6870c040ff5341803e165299fc5cd07f70eec1fd533d877601b41fe533b85a20d6299cc05502654cde0e085d30b294cd632787468edf02343b7933390321d22998c7f10f23203c3c8532f8bc24cb60fe932b8c9e1fb23e6c7d90f994ca640b878ca64f4c3c3e3532587760fec04687b5102e1d1a991c437083a3632990c25905594c7e16f8e4ea63b0ef4221931b80960fba98cc5950dca199c29c531786c21baa98ac3b907a14c4e1dd83f6a6231db4987c8170f694c3629b846ea6170c0459653098372073a983c3b90b3a10a41e853058ea61dc2981c2df0b3e00fc0e853018b3a10b42f152ff8d2e1bd297ec10b02654bee2ac83ab0e154be61eb846ea5ef1b8c2aa86c70e114bd61c7814103294bce1c980e3032d4b4e1c392d28d071a4c3418594a5e31b8434486f8a5df0e7c38546f789b204ee3a08764826b1b8437a86f70cc616b42ca400d826a005409d4005801a001422e80b68e7301541f54737801e1ce439b52ed8be2115a972c07f25c94bae37186ab0e12149c33552e9a4ce1f6a973c8150eb54b961df84ef0baa103a971c3a90e194b862de85e4a5bf167c0e752dd874a1c1a25bc4b70a714afe0058001257d4b6e16c8358a5b31a4436d52d785a20c6a96ac055026d4b4e1b083b0a5a3008c0ac52cf902e1fb295ec17925794b36085815c8e1b1b8c38652cb877a06fc02b802ca593125c29c4801902e200270ace171c2a14e2963d2c30fdd4b162db805707d91ec63ec87b0a58720643b752c1821a0d623bac10b00a60bbc09b473f8e7e1dd2055c17f01554afe2ce85e3251e0f4a3ebc8030fad4af629c8343031d4aee1df8408a5730efc20552af877e4aba952c02302c11d869528760a56f18bc15952b588fe4ace3a18766a56317ac32352af8bb2102a956c5d704354aae0e0821ca55304440ab52a78216055a952c8230fb54a8e095812500594a8612c82b2a53f0efc207529d877e1764207529b8382176410e52998f5e1d4e40787528f87208c3e147fb901e1fea94bc6e10ded4a5640c87ac8fa7176410d47c5801600042d1860307a21fec40787ae8e871d0c3e24785903e1e123e8c7e30fa51d063a087d0a5271ec43ec87728e0f1b8c3835291801600042ce83d10bc64a3e3d688190fdd4a362f58628a517173c323528984b20aba943c5850b16191a942c5790af6191a941c1c3038a0d62940c259051149fe2298538a4fb1b841be86250df11d7e40f875ea4f707541ba8282a4f30f041e18538a4ef0efc2e8807f081549d6168927384b20dd41ac47e7903a1e8a3d3c5b307dd193e40b87768c9b19342c1864e8e8b1d143d347358e6a1f9c2bb4789900e1e22938c10b005949be24b84c6903b207c40e526d8f4249ae4118760a4d320ac3b4c7e30ed1499e4118820a4cb0cf418d526386ee0bca930c3750509497e1d8925d9042208c3d0525b8712065292cc45108d9) (ReplayFast.packedGroup 6 0xef41f447f780fa4ab23d6c5d5284d1e361d292f68eef1b8c97d440f81024a6a204c3bd25890fde033806d20cd0a2e1a68347063502ee14591610176019c3fb43d18b820eec9cf83f6851745cc8a582431fa20a2c038840922fa45cc972917b0b7e17641df840f099a10fc8ad859d0822178c3f787ed1032205c3d6880d07a21aa417e809902bd0f4614584090bb20efc7e88071081e13b427492e522f645f4220917102e6431c08581c1008e00b48b9843f22b616741dc84111d2e3a6432f866122f214e422a80a50b2a40b42d6803d07a10bb6176931a881717643c64409881244e48b98fd1087e456c2ce84110b860a2c972917b288e01949f54409a2720efc7e8828b00e245cc204840b09c613a427685790ba245c48bb94510eee1fdea25906e8f1b01c495c478181da00b23bbcfd122e6170c0dd83bf1d2e3a64032829d03fa1e043bb879f102e1fdc3c6930122b6012c1f685392296119c23293f9058512b621684ac902b198c36541ff8b8606eca2281fe85173f44879927500e60a2c080906f00c64abc05d428ba1e605b48b88fd10822110440a806b22c10a1e143833f05154cbe35d86daa59f10fc95c5275a1e644e4034927508223f4489c8069017601d40b290c7049a503a93ac815284645c2931c04b087e026a8bec5d91fa245d603a92b8904701049c648159fa202ec8b9945d0fba45ec2df881522ee1fe489c914b104308b49974815888201d4404c5d125711fe62208075255d1f7622083bf09c20c823dad3ad07f50fbe2e093c5259e4d8205dc3ef22e24ffc7e880bb22e6452c11687b521e601c48b085c107de45c4210810b278a205c3f685e48f6b0fbc9fe47558b5e4f62353c3a124e90fbea2e80bb03e645cc8b085c1049a0fbc20b944f22b50fbe8b980bb046251748b08fd127aa4d84863816521e60f4ca24915a817745cc8b085c11fa244e403986a70822108420b917122b65174025938b013645e410f914b0176431c1718103020240b4837809f22fa1b448bd866107de2064302c7ef0bbd0fbe01c83bd0ea2202433c84a5023a505c1f540bb9fa2012c04d821f077a51748b984bd07de0fac2d7845922ea177c3f78819020604043fc8751205a41bc04f826f0176153430246a7a2721d5486386a722e205b49d290f28d4f452ca1d86a68eb7042ca2946a7a2f61a9c8be475985ba04da353d1610776431ca04917304864d843f688170f6a4e0c87985c107fa13347e880730216057418682fd101a011c36991790cc21a9c3ac940f0a424bf493181368eb345cc8b085c10776431ca04824326c21fb440b87b507fa13347e8807321e6042c0ae82030df6458427e8fd1010a04042b2817720de1d643ad9405104620548bb88210fba193437f855f0e5e0e2c1ca8be88eab44e47e8807322c245cc0b2817321e645c4a2e941f269e4ab418b84e5051a087c0ad93610322066c3f6906f102e040c3aa9419205951767e891730b3616748bc938b22b5507e8a5917b22e6090c8be817322e245cc8b085c107763f44369856522f2166c17194390cc21fbc3f68819102e20243da941f0cf20ff48ad84a5099a110c292545b8f3e1e02a2cc2430bc14f9611893e4a78b06ec1dd87770f6a07fc9e283fca8af13340ae545583464a9a9d2d17122c2042ca2a87bd0fb21fd48a5917308421704121930126c250e49d292e122b6165c8bc917522ee0ef426085eb25aa1a0499b54559fa201cc8b984210b820eec1fe93b3099a45eca29c31702b95146116914aa89f45cc89c82311fa209342ef94490fda43cc40b877727c951362298470a7ab50247e891730b8208c42f187ed102e1ddc9f290f300e2042c9ea54099fa245cc2cb859d28114cb611681bb25c20a4c996544b82023f42997c1bb05264cbaa24c04b08864df2971c55525c512b60209301251e4e321e9c04107761fbc40c87ad095a0f4aa23c2312686511699585e2a55b070418b92aca887113c95c418d831a03723e7c81f0f9d4e361dc859d27194e161dd93849fa33f448a5544187720f4a9f4c1bb03fd4f960dd85c327c94ede0dd9405053a4eda9a7c07d03820c5c9a753ab831204c29c2c4d107f93f467e8817527094e5e0dd9396a70b4e148b88fd127564e141df82551fa245cc122816902de43cc863807f02164d640ae83a3033641bc02d840f20de16ec2ea85d90ba20c6c89c82b505a20a44582833327d150fe2e193baa757138c9d5543d80f64a7aa19c59d27a716f42f053859fa205bc8b88fd122c205a4879806122e6109412290c727a64ed49c2808d0e9e1e7c3fb943922f21b4c8be53d380c245cc2128245097a4f4c8ad943326c150ee368917ca873166c9b054378bd61c0c32354358356056aa19c03722e60914a18c7f50e9b1f643a6808ca85f020494e542da51e4d82a15c6ed0c4d4d5e3a793570bc113ae9ab874e89cf13ac27354298f0215dc3cf87eaa84b0efca125427877e01fc277840ca84b1044205542382da43ca9fcd3f92059508640c87f8a83f169c2578678a83b205c3aa541b84de168c23193e0a833027c072541788b202daa0ad3290585504e07d828d0585504601180faa7d306ec9f4540f808e026a405c7810cf21e7c405540d833605629eac06d27a91e6641187990671502e208809aa8134f4c98e915aa77706ec11593baa80f02342e683bb0e9e)) (q (ReplayFast.packedGroup 6 0x4e642f3428fa1d6019487890f721da08b41475423a29a106c8a4541f895e33daa0cc56926294eb601e85c1271e4eb41fe5417898a43be297846e8f6b00f49c785c10f69408e81190f721e243bc2e0847900ce00f43da938ea8131e6c3d753b7a76e4574214917ea80b1fb42f3c5e70ad2179201cc1090072027c39b516988f611e48b4540389821e9a9ffc07525754ff69ec841b229a4fe6114913aa7d715640d050f5a1ea106c87853db88a602aa9eace931d2a14e29e2d0f7083a43c29ddc34d06451cee39d877e830b117498a4183a62a15a41fd400583060114025802f002a01c405d93d527764f140ae82fd27b600143fb818520e641b480e906b0b824e3c8b6d29520d21fbc121935c830b11e48b2902b22b245b49c785bf252a4bfc3f785e4800b011c022804b005e02ec002907320da40748359067271e1eac327914b045a41a2002c47922ca40ac8ac90c5226e027c1dc938f037601943d587af001e1d4c0c28004a7b74f540388183002a056405d804b27762d2c0d48337196d039e03391730f721d5c07380eb013e0a4481453d9a2ca44dc1169148a77701c49dd53d58126060a9e7d02708ba44d29e2c07125754ef6947935ca6574cac9ae53bba5761cf639e9165085245629dbc433084e457a74cc0a508ce3a629d2d35d0b3a01043f7929528814e7e22c848ea70317041fd537580ca0a442e181fca6bb16742f0534d8ba21032996d073083a41b2932d149083a453a5d7d073085241aa424c5c107f64c9c24944b5a0e210cc839445580ca0a440fe937501d5060e0c180ba86b740b49d4914a833b49941db418380e2026c03892bb043e0d6c4248103049a07040c1810b26b21d6c9c0815d02f606ac0ce81a903460c34101820b0a4a4d8c25f84b505ba0bcc1a183750a7249e4016845526f20a5483b8cb717e241d45d782bb229d060e038884925760d6c9a6818326ba4cb423c86d120f9060e03892bb06b621249a68103043e060c23c9073203a415483d85c1007217943f79295268e4e3c835938b20f2166c17186610cf2129429285650dad4e3e22e9306a69b040c10f90c520564ddc01c934d0da245ba9a6d16522da16fc2f287ef252a4c1c8ac938b22d60b8c14a484986b6087c03892bb049a4d3442493590eb6068c9c6d2fd25b24d8a424c84908f241c40b99054a7071b7c33186dca69b4aec67f932d062e4d349ac81ab1a0214148bf934922c54d369a68848a65b056c64281a9065a32da424d16302e643121adc21f00e24aec126884906b6121c996841d08f241ca996d17b22ca4314214915927160bdc8b582e3052a0c5c0ad81ab03524b7e618832d184521268bd821f26b21d6c0d581a30a4a4d8c25e84bf05ba0a5439ec41d0826457a1adc071257609348bd821f0e7a107420990c922be4e2c17b918505c60d6c36b856518aa315c390853f18b11cf603892bb22f64594862842922b24e2c17b916b05c60a541adc31702b6307c0d4832d18590a568b2916b0b361b5c8b685650b7e198429285df094a4cb2147c5cd052206f696f902c830741d41dd813d229e41cc8c390312192019c2e4809f00720fec3dc87bf0eae03a4073828f052a06440ac81070e7a06f40ca87630e660d6c0c1818f109141d62e085e50fda1fc4987879b07f6123c0338459203a117422f906b26da41d29bdc59b0bcd4dde22c845d08be45648b3936d8b5e0fb29afc0390e6d4d369a4917f02e643229a4c5c10bca1fb498783fb2626019c83884cf20f54cfe0b990c2a65b4d2433c531b849a4c0e8bc917aa5ff45241219164a5f7090c8a652f7817a00b2977d1730b9a0a4496f52ed85fa1b2a83bc47908ee41da972c0e926ea07f28bdd17b22c610748bf52df8f7e516c0fe52c5a55a453c114913ca55b08c41219132a537174c10c527585fa056a8bed0c9083a43128bdc433083645928bcc5d9081945de03293769047170c9bd48218b86208240fc59928b120662e1932c902f170ca2348118b8a4eda3adc07d0eb5203e02d943e900f017c9dd4803877a4e3a3f5c06d27b51f8e1dd93828fc301b4a0147d983724b7a3e5c6e125fd07360dc81cc83a706e40e941cb8372072a0e8c1b903a10f361dc83cc879f0ee41e743d587720f52100c1bb040107e60dd81f887fb0eec1fe41fd837607f20fdc1bb03f50fe61dd83f887ff0eec1ff47a9885a208a3b5c7a90ed51e7e3f187e08e7b1e7c39e474f8f3e1d3a39dc7d90e751ef63ec87bc8f83201c3e04733903e1cca3cec80310211e6e40787ca8ea320643a8400f902e003a2bbc7eb0aed0ce63ce83388e671e6c19c400f8e66003a39dc73b001d1cf639e800ea2e71734036917188f20fea8b0c5d1080d456e0339404a29701b49de4321877e0c8289cc423279d43ce1df936c843b070410e50c7837e4d7a837c6e52699073e2d281cea05b01b499f4e9987824bb274bc23d26051ce61de8738901b1b8c977411582fa0452335c6e50cd509960e182648e0b1b8c38247098dc61c22385c6e30e1508660e08218842f070410b44578782115a0c7c179031d07c60df81f083df06fc0f741eb837e07aa0f6c1bf03d908560e0821487d70ef41f543f1877a0fc22fac6e70be91bd637086f48de71b8437946f18dc21bc2206c3bf0819128e1e184a283d306fc0f441a182f6068237cc6e10df10fb61de83ec87d3) (q (ReplayFast.packedGroup 6 0x37d46f985d30432086c15482a5061a0d640b986db05da41523dac7f720f61724081901d0822110c839906b22da408a3abc0bb000a10445d7875708861ed48af806708f245040819030a3070e641db5141807a11740c1c48f0f921f1c94a930f03051ed603384790b820fec98787ed25fe1ed23abcbaf00ce02ec23c80e700e60014208914122fe453c04c81032062027c8a991830ba6086410d828d01d21d5c3dc83f9276613448c3831721ed454e033915b052e4fca8a0cbaf07e60014222915322814bfe12185e6a2a702ec23c8067000a10442e083fb0f721e6c025848f08b2019c2e083fb261e1fb42f385dd0b2e166c1f8824322a61304121933ea283019c05d8479082245028b4c2d105e1458e2eb8218a2b30cb41634baf800a458c22084fd175e456420880bb25fe179c3f792952046511a8b1c0e700e6001420880bb22c645a42e9929f22ca11148a492ff0bce1fc43c8809902060864815828d0586099c137916722de16bc2f586530c521c3c32352fb85b241ba8b1c005082202ec89a916522c64bfc2f387f10f36124c04c9302a53b09842ca52758ca616e28b4d29d22d145164ad83faa1e34c3c8784637852e18da8a1c4c107e1450697d942722fd44fe2e0859d273944de2c18626a26b039c039929ca0fb17cc813c0a304c92ebe8b2844122fd0a5694785dc851f08a43f040e781ce419c05d8005052a41b42e6906908222ebc838844320e60a3c8354baf81ce419c05d8005052a41b41fb906920e610441168baf20ee08b42e685e50fda41f42e6864f261e4fa40fe93b305fa0a3483d870327452ebe9cc902c852b41a4208843f20e641ac2e1828f845a4d743f792952046040c80e40eb8d22130a073c00508220a5405d80e72266040c813809f227a019c23c85c107f61ee498787570f361fb4074848f26ee177414b8459227e165c2cd9141228a17ac8a186532855039e0028411052a02ec8b987bf28b61ee43ab85cd00ce11e41f980e7052203ac1008baf02820a3a3dac1030f69039e0028411052a02ec8b987bf28b6453c03383f301ce4f9414740e7a2e61edc0dd806708f20eec038810301ce40a40c8809f26b20564861810726bd2ebe93a80ea852b001420880bb052a44dc03a843f175e44f40819135279e409c247944ba812408a9ecc5a3013e00f4137929981724a6498a42958176001414a93d8a88f040c81553d988224f6214ac411087e040c03a944720ea0a44032829522be40c404f845d01d250743e3848ea88f453c8a390290b86453ca1fd023252a1fbc2ce85dca8770644a11c55d036d4ff62618136a4eb064493a8200a7b34f649fe5075845a41d29fed14920ea45929e2c45b260d45669e2844122b14f168b1843f22b94ede1d28358a71f4a1c36553778b3217729b7c07126b14cae2e8929ea63701a49f253038a0a2d8a977c099000945ae03292eea2b3110c8ac50f18fda4d72862d32b26e941d69819374990f06240064baf88f64a7c2e89140915317ac401429588f64a7c2e89182821316740ff40058176001414a916b00e6042482d88a90136011c5d748a980e645e4836806b043e41cc2e085e70fde1fb43f89295261e1e6c1fe84d120e2040c80e902320d6012c0b29055097a14941f5855d08b21252084d16b00e645e414a80050176321c0319075013600bc0258045008e042423c8b4b11521ed24add327091d22a6121816521911ed68a791470f6a40a2084c06322ca456481590c50772408c22e809f02121eac3d7941d001e1d4c4ad88a90172050c07282b9229141d605d8005052a45ac643807322f2087c87884790126040c9b7816508f2018c83a903121924c6c1fc87b90f36124c247855d08ba149425e915ea637135498d536f82da41d48bf532d824e045298dd1870da2462287ac59b0bc543c610f916521ea05b40239163020640ac9bb85e70fde1fc494a879b092a157429284bd22b2408e01e938e990f01cc8bc8c870136012c0229022990f01cc8bc90f100ce11e410f943a958b169ca204aa995522b140a08c86955305140a18aa8a2d70a54002916b20b6419c83980690b8641a4116824d169e05149f493038c9e5012932d28f079946169f493a907f945f60a283fca2ef12f49fb516b852a001405d93ff049a0a3c081916b08f2459489b914920564f642e1809f169e050c8bb516ba58a2d2a83cc48f0bc21164a1f428fa1e211e41474cff99fe05146424455969e050c5404321852207f214ac0bb052a0c84833807322f24cb2190c005052a416c05d832108a92ebe0b2905486434cb48398baf00ea0c842e1804b271641ec04d90790612087c2cd938726dd43d60b290c4852b43d4039917908aa001405d873d278a012c04d821f052a10748b585250aca46228b5c73d097a4c0a14ac0bb0e7a4e2c8b7916b0e7a15943688525052a12f4171917ca1eb4ffc22a800501761cf48c2938b22d64b149e282ff2636018c9f4864f0fda040c87a9265013e12d423c91650b36177a98dc5c30b9a45928c2d137083a44f28b5d185083a45aa981c16522f943d6818841d205512d614892e488ab02ec87a8455096943d6039930288ab02ec002931b28464ff487a8063276e106c23c913b0b9a1f8422a877f0f7a050c1ff53b782da458a98dd3b7009601d498d809aa87f165c1f6543ba1ee509e2e083fb2733) (ReplayFast.packedGroup 6 0x11649228479228952460f4901b291612f492290e908f200cc992548f89da4a7aa46c59f07dd522e2db805707e152260469427a6fe509aa40c791058551fe2e08425006a51de2cf9476a8eb4bfc89852558b3e16f494c83ee8bcb00c402d808c8ad71794a3f913128ea15ac828925524a216f483581e92036520402c805f00c246cc9169245203a483ca429487a906493aa42c4e3087a45e2a41c1e902ea406aa40d47503d2406c2b59051006241ac046547fa8ea07a480d856b20a200c4835805d011a1796a3a925524a216f4835937f0fea1792a3ec05727ed51ee0189430a8f300c42de9477a6ae0232a3ad25103d251bc80d456ba4a207a480d856b28df10dc922546988b24c52998d06b03d2023480d4637809a06249da9363094a0b749cc94408ad74cc483581e9203603fc858805b011a03fc858925524a216f4835874726fe20043fa91e70bc215aca348636a6634954922933108f603fc8585331a4a200bc0f4901b006a462c01b920f006643a4a3a92570b3651bc91692550b7a41ac2f087f10f36123c22c8409087a4cc2a3ac5b728e7130417783f101a607c2a37d25524a216f483581e920360fcc030946f07f64c943dc802f006a00dc019879b2316483c87485b7248a4e74247905b0b3611642269257097e0fc29cec5bd08ee4e72a38c055280551be23b9244a8db51042a19314a72f171c9cb546b899a4a7aa32c2e128c951a623d9244a8cf16ac98a54658b5207420c2c5ab03094ef62e280312779518e22885f4a8c30b4418e545fa88251763d9874f0119514e0b790e8a85b0234a05d33503f94f3e2e293bd88ee4c92998c175249d4bfe0f48169203545b62ec8218a26b107c922506b83d2406c12091e69f1b10742f043ef807609ac98441e983d249421e9c06905fe4fa20f4d1e71f1a46cc11481e90b860f4c9168075088241ac2ef87ed0c9e0fbc034913120ef138c9ff506b83d216742cd920f2716495a1f7c5c303fa0a4c8b643d3a66207a41e9920f2716495c2cd8f8d2366170c8f38229279e178a1e9cf8d236601b48f382290b3a105c9b081ff05fe44c41e9807107de042c8744f8d83d2479c92882431f1a1104221922d241e16748354f8d9f1a09248c5907703d20b8492b938b241e479c9288243248a10a42f387ef252a408c9de5077a4a23e34124918b0b3e01cc97f4f8d9f1a01cca0790e920ee0b8c16f9257231601242da81eea0ef01cc8f392510486026c0258049241e44d48c54f8da4a207a483b938b241e0b7403991e70486167489a918b009209247c651358b3a01cc8b89135281541de16e807323ce495c83b918b046a16a4928913525ff4bfca05d2af24594bfe8c591e7046a494497f9331883a491297fc5c126c21fbc3f692c3261e0744000803b07f6414407e90b108f249128b8c043082e07449639360a26b07a42088441088648b49079361008644d43f75077a4ae01cc0f491e70092092492882430b363e367c6922d013641ae2e081e90822110c9b09245241e1fb4835930f20a203f4858806722e13e36124804900e611042ec815f26fa0864205c2d107420c720f4cf8d1f16102c8c5804925fe01d4a1690772366057c0f485d904321a9c0f685b50db507a683b91b323ce494497f940b285a01d4205918b009207a40f782670af20864146824320f70b0c99885e6a0ef4bfca29843f24a2502c83d9076a8b315e495c5453a5fe01d4a16840b23165146024809aa89f0dd4940544781a611d2a05d2ff00ea50b4205918b0092502aa16d24f24a250b42199244a85b479c205918b24a209248d9821f0bce4f3e3f6864f26ea4f3aa15d1e722d649129f2c07301354e7e348906ea5ff4bfc916840b2316493c0808103216249148288067083611e492885c107f645043dc920f0f364e7c20452ffa5fe48b29e7c10121614bfe20891e724a249142e081012162019c23c83fb0f7a1fd497f5299a5861fbc2f0440b820249148f393cf226208d48589299249e4f94205922d083611e48f382350a0a49442cf83d08817493c8f3850d081646cc83a9250881710fc20553e580e24f940328067236648b42ec92cea7cb01c49f2942b08f211ec8b6922ca8574944927843309261f34a13c7f50bcd4fce0818470a7cb104421f922d24a2212623c8848a79f05b49275299a41e010c2d5924f23ce040408190b1248a4144213826b08ba027c94c53bd820641429c2c0430b564e1416f93998f661cfc0e853858956510283dc41123ce10fc9079251248a08b483d535f89a2106c1fe5349843608640f786a703d94cfe2db81eea6070d1c14452ef8b6e07b28c3c04903d145b64049254a26b4b0c0e850c5863e0bfc59a507b8b8603f480e9050a0ef483c83b90b120f2479a3acc043288207442528758a0f3170c8625077845a479a838c5c3046607f20dec5cd00da0a4c23b81bca0db187432b506b8b3a50b4811505b8b8210741fd87b9261e1e6c3f69078a0ab0aac2e992aa8f03042c3c09358a0630aac94d501da77a408a5d7c3a3063919a6250866902291ed616e800c8eaf01ac9c240e78cfa1652002c75701ce416c002816d20e100163ab8005088641ac83980bb0822040c80e902320d24a5412182ed8fde179a073c75701ce4bbc3fb913520da02ec00287b500e610448398445009641a4176907704864d22176d0710fee)))) (q (q (ReplayFast.packedGroup 6 0x51b2a8dc5cd0fea3e347a655138a6e05f40bf81c1005a0ef41df857f08e6544c6ed8f131e6600f4a8d8ea303da087c1248d9b1ee210c4a8ec0612925546e1de8f1304d62364a8cc45d1e995456030808caa2714dc1de84732a2a544aa8bc23925321f62a8ac537077a11cc13688d92a2a371c22d8dceaa2b0ef4a8a55138afe0efc1de951304de2364a8ac46308be3c1aa89c17d02f2371c6e58dbb0b4607b410f82491ada375c01b84310b8217843f79295288212940b781331b65233e0be817f119e2334016551184da36ea3a6c1c102fa05fc3a6821f048a35b4024802d0afe07b23a6c17f02fa4b2c6e385bd0382543c01683bf0afe372c0f68417049217846b687f5006e01843a6550f8092014c6b6816f1b651f2e1bc87caaa1b17640409498aa170814103929eaa13093c0df802d03be1652a83c63f2571541630486150b29540e39094c6aa031c841bf94e1252e19f434a54ff8d6e100431f82070bb553f637385f10a7153ee0e181c1055953e60978691099553de0a581510059496630c84970a260f5ca7584c324b21a0aa7ac4970a261312a79c2ef29bd53c612f82b2a9df0ef41e0846c8d2b184c30385948d0b1a1434a85948ec31d842af54ed831e51c423a54eb8802111206bc0d7031d53a6297852909e9539e8fd90030832484aa72c7230d125382a71c203056153861bf86f4a8eb0cfc19d820528e9537e2da81f0856b1acc2aa870885630ad41a382b0a9bb186423654db84060c7aa6ac64129a953661d0820329af0a2c15754d587521c2a10bc5d7042d534e24f8114a9a30dcc94b54cf872e1bfa406c55510194ade2d881ec8f17037c95b429f8f160a7a0f5c5b103d5533635a87088f171da43c554cb84060abaa64c5b50b621be2a63c37f252d531638b864126cd530e39194c18d161bd2a5fc5f70df152f6107935aa977185c3058594a9730e2c37e54b78fa21362a06c37d281902fe06580bf005952d60ea824aa9670b4417a54b18a5211c2a57c25901f552b62d793f6a9571a74a54c13d063d529e1048318a94b14bc23854a386fa1c8c37a47978f2e1bf2a50c5b307d9525e2e98216a90f08948ca5483841e51d607982aca81b1c9ca06547381c60662a37c5b103dd514e0ea82f2a857125c279541180f200b2a06c61b252d500e30e93cd81a60a229c7c5cf271d4d5e9348196a66318cc37f530187360aca97fc6a30df949c607a82b28fa31f4441552578baa45d2928c5b503d5493e22b8538a48b130c916c05526d9483e09e869d0639479e10182aca367038c589518b80fe4aea1f7c5ab07dd43a602481eca0d708d41f75051808651949499394a03701dc93847b5821e00b22b5c5cd03f90a663b783ee83d313348c240b783d2406c05b8061053102de05b82998ad648b205bc1e9203646cc0178037006600c490790e920a20a6492885c103d2406c21291b3005e00dc907803321d200c482887b507fa1fb432780b6853307a480d9251084a170414c47b583d2406c92884250b821ef43fa82998532462c2db925120d643d43da51b383d2406c92884250b824cc43a3864f261e02dc1fe505580f241528c2c19b00ee50440b0513180ee503205bc4cd016e07a480d918525fe44c40b793cd21d1461683580b700f201dc8d99131028a452a858c0350ede523214cc1e9038e095414c456b816e01ec858856a8673170c02f907127d20b341c6829f0f120ce28a2c5c30b3e178289ac5510e1140c603d8808853315ac0f4901b053240c42088809226a48b2818c2990ad640c491690b18ba24a7ca4b9486a06307a480d903128a52b162578ac4a06315ac14c80b704ee46cca3a810b0b9a07a480d805f20d602dc0cd940d254e133417e91848f071d343bf4299816e01dca3a427780f240c205bd25704ee07a480d90b100b602dc9078037011a1d2494a94a128ea0a642b49441262a12949da905108ba491214cc27703d2406c858805b016e483c01b808d0e8e193c8a2829923650a6e2e1930085330c848f3427783d2406c05b920f0856491205bd145236607a480d90b100b602dc92b9251249e462c01a827728de023213bc59f006a170c02d87490e8e4b0c32787d903a2203c83893e9059a0d8c14c829b0f321e0c13b524fa28a46cca50805524ae520c92784bd216216dc8bb93f7245a1044a155257a28a46cc0f4822f20351ed6a399256816f528402a9145236642c40f4901b24a208cc2e194a52806495c2cd80b7249e10e49ab85e4816f4944a508055294a500c92b859b228a46cc2e181e9203608cc858809f097a4fdc1f585b708b2462c05b8779294502de0f4901b00621d4496180b703a206043da54a5882245148d981e9203642c492885c3046617943a3864f2947201c8f354a183d2514c80d549f809e07b2a3ec5b728f95276271929e8eb316ac3ac5145a28a4942a4dc04f020952662db80572691509602985b505de07ba8a2c1e9284a15ac2e99145245a020494f92b9089e525e2719474a84b451491681e9203642c48f3805b2849525602883eaa84b15ac2e98081284a07a480d8245291207a480d802f006a00cc8c590e90b6e521c8bbc43d22ed45160f4901b23ce09148589483249e52548a2920ea92b07a480d842523ce0914858805b006e524e2ce9491811a4dfc3fa9360a28b07a480d805b28fe462c2e084252922) (q (ReplayFast.packedGroup 6 0x10c498a551b9e1e3ae4122951a977309bc04285911772117ca848f4900ae091405d948d0ee21e44a93c2c3051a54540824bb9aa4e14dc238808501c21644017834106a60a240bf817b020a2ee47a48f27048a40c420880fb05563b04a8dc05f0b8650b25dcc26f02f227ac0428bbb0cba54a45d6951b089e15942a08bb8aa53104421b90311e5d546e02a805702f227ac0bf817b175a0f7c5db952901f60aaca8f951b15f154a608e8e34aa4f14dc238826f010a16441a08353051205e41f9952713d654a420f8bad08920f7c2a38bb6aa5301841f9808502fa05fc7a4824528fe109405d8bad25961122a93c06108be54247a48057048a51fc05d545da8ba4c52a40c17f02f64f6615580fa97030214082474d88c64f62070c74d048203823fec7fd0f624c52070c74d0b2203841e2823517790386a408d6d04de0d041a982890b220d2407082b3170200bc29b817908e6361c2d1941b08c61ff44f587b10a8e0f52a40c35306920384a3cc10105652e060808d9e8e9b0d4c070828d0b220d04144874d005e2e04a408d6d009601246e395111b76168ca3c548184de0b0c3c794212586506c0e78bbd977a015c0258d7a977b361c0248e8e970314dc6ef8d9f04de012c2398b811e2d1d36070828d0b2200bc3a69511177a1694a3cd3090f8b52043b8474d86a60d2407082af056616441a0828900a605fc0be92cb051a00bc3e294790e9a54a413782c30f1e5084a0d9526aa53371c20c95288e9b05fc0be92cb011a1d2c3c882c304de371c2d1874d1bad51e61468ddf1e2e09bc7ba843120f51f160bf817d259651e402e806102fe05f4965817b1c921f140ac952b2a5b05bc71a552b80ba1f14271816f2a1f05d471e47c58bd236dc731826f08c61f12a3cc061082254a4a8794791e6d54a620894791b95543e13782c30f1e5084a0d8f0328f317648794bbdaa2236ec75382c30f1e5084a0d8e8f0fff01540b78e2481c351e43ff8bbd2a1e0d041a982890b220384a88825502fe05ec578829701f637caa87cd7b048a3a7a5dec7ff177a08dc11c8d96977b2ef41a0835305121644a3c80e10bd254442d281cf0ee21fec301845f0f22543c0bf817b01f6381a5dec7ff06820d4c144859128f20384a88802f1b7635b42d2823726121db43278bbd1b7e017c9cb4bbd9b761694017823726124b0c3f78dd70b7a178421884250872371c6e58dd300aa52146d981631b6d1ffe1a0835305121644a3c80e12a221ffc6dd8bbd2a4708e46eb4bbd8b4a012c2f4802f2a464c223ffc5370b22012c239834106a60a24a3c80e10bd254443ff8bbd0b4a073ca91c7710ff65424301550f852e0b0a5dec04b1d1e2e06231809315f11ffe025821f0ffe3a3c2318b8105262ef474347ff809608e43ff84631e1d1ffe11085a5043e011c2f4802f02f227ac30187ff0e7e2ef40e9811b1c510386a8885371bbe3a9ca8780e11b3e012c2398f1708c62be411c8f7481c3377c0178237039e1dc43a98ddf0a6e0382a87c5a51bbe087c0e787730f62543c02580551b3e39260b78e4881c311c47a8845f0a6e14b4299817f02f62e0454680b901c203ec70a550f9bbe00bc29b817908e63c5c23189eb262a0f54a878d9f008e0474724550f88563d42a3cc59106820d4c144853702fa05e40bf92cb0092014c23994791e2e377c6cf8e4908c609bc4f5950f03b6546608d8b8caa1f2be41228f74a8f314dc0bf817d259611cc2c8804906820d4c14495232a1e05fc0bd826f28f2118c5c08bbd01f654625decb810a5a0d2410c85d70e1a2ef43198bb4a8f309bc6c395291d7208642ec8f031e1e01842128599048a51e2a94c29304562bc2a91c053009205fc0be92cb005e076ca8795231b0e549e0b78e30a6530a4c2e3805f05864ca40fe552589c20c72a91c26f02f2118c2d1941b13d62e343fe87b1262a0f540908d7508623902a90c08d09d64d72a88d5212a22376aa90c26b04de3a8aa8cd519052e0a4476855198a6e14b42998df705263852a8ac17f02f603ea2c8c34106a60a2429b85911de6370ca8a84711d1609cc46b845f1dcd54566e18ef306820d4c144853702fa05fc0df92cb11b200b42398edf043e0efc23185a3007a3b8ca8c8951262a02643d98d830e9e5452a8cc4171ddd4ee675c82911bfd23660be817f11b116469dc834106a60a2429b817d02fe1644136826f1b7606fc965802d08e6371c1df857f1b9607b4a848dcf08262544a89c099089150b60bf817b01f60a34a1648d983da06fc2bf802c8b230d041a982892772164429b84732a12235e0be817f11ae23640165509aa12117c22d8dc6aa13373c2318f068b230d041a982892a2605f40bf83bd259600b4a8c951f113a026444e858f0b1216440be817f2a11547ea8f8239045a3a1aa8fce9f04423b22a8cc17f02fa0ef401685810a6e54829dcc34106a60a24a89853702fa05fc6ed8ecd277200b40df85811d4609ac110889d2a323c4ca8f952188e20fb2a8fc58f0b1216440be817f01325422a8dc43f049d54661a08353051206fc7518ddb04d614dc1e284732a32235a9dcc34106a60a24a898ecd1bb605fc0bd83bd077e3c4c799803d0b9a01b4a8d8ea304d616ac110930927721db2a8dc57f03da546c7b853b98c9e0c840fe93b91c21546e10f8ecd077e3ccc1de8f13007a105c2ce951b0f62) (ReplayFast.packedGroup 6 0x38413488e307aa54c47588e63877e05f40bf81bf259600b40298f551c622ef40b18e629eb3162c3164f55877e09147aa87ef252a54dc8118163177a39aa7aad43326ba16ec2df92c71f253ac6a9983bf006209140be817f0bd6194c2e885e50e924dfc94a87f51d6206fc2d892cb2a6e1654791902326ba2b142df8f550cc63d62a9bc17d02fe06fc965802d00a638e48118e308bcb00c42f2808d00be01745de8e5b290237baa99c24504d65234858877100b601743c882c3051a2ef4a8a8deeaa630914a90cdd32a4254cc6dd80352a624dfc3fa82450bcd54c6046805d2a6154ce1229521077e05f40bf81bf005a014c6d981632a632ef46db552182fa05fc6e595110b8201849658dc7006e5482a88cdbb1b9651fe030947eaa13090c80e53dd80da20828a9c09f08fa454a471c2690486238c6c383d51b2635b46c793dd203950de32985cf286d4f762dd85bf0b82369c6c592c789c24a7a7c1c2392919238e6b6826901c20d4c0be834102fe4b2c1418d7b04d608e492a8d9f0bd6238c77ec6531b55238e2d783bd02fa05fc3158bb311c60f6c01643d584d205f40bf83d502ea35b46c392cb1af608e4a4692c30fde05fc0be92cb1af608e42f343d587aa09a2716ce2d0ba6173c76c4e2d9f26175c7684dc380c20ff25dcc17d02f2014c09943d58b3a05f40bc824307aa178c25687ef252a4b0c0ba8d6d1aea00f41f79441272a35ec2528da300a60bbc09c43d584860bb42e185c1048605f40bf929525861ea40ba8d6d1b1635fc6ba83ef038235ec02983bf00590ce62f5933684d309a41ea8eef04d2370c1a98341067238b40df81c105063a2c75a824d0076167c11e85c31dfa22ac2f1889d0fde1fb4059929517724c54771843f1dbd38b67778269067238b427e817d02fe00b41de83bf088a0ef476f8eef04d20ce46e185371dce11bc22e89509c5b012c02480471dbe3a2c716823d27093bf60bc81bf1062089c745433988663b9a138c5bf0bc509a677782690672091c6c1804904e10ce6777826906723bf46c184371dcd3bf60258edf08523b9a5dec17d02f6138c0ac43399dde09a477e802f1b8614dc0bc8339009601240238edf1d1638b4773846f204611743d9873f03a2046c4eb809714810ce67778269005e3bac6e18d8306722ef40464efd8b3a167c76f80571d153be60f08282977b1d249619295177a3b7c8118ee6977b015c02a8e8b1d2e38b219cc17d02f6018402f805d1dc63ad472f948509c6058418b8edf1dce3bf422e85bf252109c611e8e8a84d33bac7778dc301c205f40bf8ee7177a00b40df81c10b023a2c75a803b0b3e170c1138f83258e17843f787ed0fea4b0c327937f2612074413882691df252b498e843d1b063b8c9de85e506713be625e84bb1c5a0b9477c52c78b022edc208841d27ee3b8c28a840c9f073b9c6e18edf1c8b10a480e4bbd9dce3bbc6e18537077a0efc76f846f1dc610a422e89510892408c3d7879b08ba10a4080848f08f237ea5dcc1c11d6a01b42e681bf1d1605f40bd864f261e1d5c1fe8e5f099a058417e822322952ede0be817f27b916462c1862c87ab05d46c141d386022c5a070c59101c2074c76f805700963a2c6c1823b0b2203847798dc303a63b7c02b8e8b04e6012c6c1802f039e1dc43b9875326fe3bbc773845f086e02e4004808c83a703846e18ef30b22074c13983d51d15074e070859103a60f5602480531b0605bc71641d38a6e0f1423980e11b863bcc23185a30b220d041a9828903a6360c74584630476095457c41d39d1605e44f5802f008e38b408d817903a61dcc3d8953107a903860708591177a366c0248ea3176e3c4c6ed802f1c8a2ee47b884291e99391611c8f7097730fbc3b987b117712ef60708591176e3c4c0178ddb177a3a8c02982c4977b3dc411b83ef0ee64dfc21885e5011a4954708805f1f0654541558ecc977306147a64bb7809601546cd82c582de3912070c59106820d4c14480e117720b145de80950a66012c02384c50a6e11cca88826f2a12118c5db95331c7a4b1c4048e34aa6705e4a98c11d13d55426299804b008e13141378f0b2a122eb42858bb6977b0b142c880e117722ef4a88552f813e02e2963c537078a10542398bac977b364c137834106a60a2429b84711b1e117c0828bbd258e0f1422752c782f227ac6c380551aea0f7c08e8bb6977b2eb4818841b1b150b161a08353051216440708bb92a2209bc01785372a5e11c46c7845f020a0b145de8d87258e2eb48188d8b083a365a963c5a5087a365c6c582390b823e3496381ce858b09bc22f817b02f227ac0bf85a32a62104498a87af0f2203ec1468547058a2edc1d7851d036d54c65d690310826362aa97d5110a6e012c239952f0096011c718826f2a125462a97c537009611cc023804904de118ca8c8e251c722eec049809515f22eb411084131c5238d42e99507043154660bc89eb008e01241a0834f05e25462a88c02f1ada012c0248dc72a2236ec6eb82390fb21dcc3d893c51b9d2ee60708591005e2ee4a988dcb0ba2375c2cc82452a6654bc96192b90fde54d620885e6aa6709142e8802f02fa05fc96580531b66371c21885991b9e4f1494a87ef0bc205c42df929f1ba613846f255319772164401794911bad54bea8893091b7552460308599048a1094a48552b88c6))) (q (ReplayFast.packedGroup 6 0xd241a982ad05f20d049ec8283015e14dc0be817f12da11bc47684b5005a547c578826b1d1e10a474f4af181262bc24b6c17d02fe0ef4025802c91db0f3c134834906a60ab417c93d9015e14dc0be817f08de12d4016951f012a024c58448d586920d4c15682f927b20f3c05782691b9636fc6d78dbb04420a4446a48eb8e1e1bd246ac3bf02fa05fc46a8bb7005a4ae404c88a091ab14dc025846f012a024c5868b0909062c2a17cd3d9079e02bc134835302fa0d240bf88eb14820ab417c8dbf1b5e36ec110847905222c3447683f7812600b217cc34906a62904156853711d60d049ec8283079e02bc13480e105f223542378f6708ba25b41fb826b012a2eb21fbce8707ee37cc2e68479013e0a449fa496d82fa05fc01688d7290a25b246ac34906a60ab417c817d02fe012c016951f291a026446a948512a5523644e88b5290b09ac23c8df285f305f40bf84131ece012c17c802c9ecf3a3c6ff8eb904d611e41488b8291a3104c78742f986820d3c208841d083652b474f8f61097612f41358f791c820be417288d09eab0d4c1a48f5491d7290447548ef84d63a3a475c35327b214dc1de846f079e09a41a482ad1ece23aca8f88ef1d923ae4a09c5c1083a40729ecc3cf015e09a429b835302fa0d240bf81bf25960124237802d096a29041568f6711d623bc7648df71d72107423c8067228123be2e682911bfe104c706822d203923ae47588ef08ba11e46ff4f679b7e36bc74dc479052223ba520c101015d12d61df80af04d2372c781845d02020efc75e835306920ab4701829111d50f3e057817d02fe0f3c79383bf096a233e0df8049005912d67608dcf015e09a41a9834106920a0c05d826b044204041568e0705222bc404988ce879f3b040578269079e08a425a494d8202381a25acdcf015e09a425a80e0913f05f40bf889d113e00b225ac5cd00da05fc0bd80fb1c0e027c19084b50ef211f49618f510bd61d2c3258bb71e920124a4680ba8e97194c7ae43cf86a60d240ebc101055906161e78dca815f09a40eb8185015d02e6209803d091e45043e480090ea202e21e7c4771bbd0a6678b8dff04ee3ae208cc477091d02be29b817d02f205fc6eb8d971e923cbc018841f077601843a5829904d63a7c0df92cb08de11247878a41129a2544057802d00a6390408c87490482023208cd2950e6e04641e742999bae365c7a48f2f0e96107c29b817d02f205fc14c8e9f037e4b2c237844914822eb44a8802d00a60784720811b186d0a663a58061083e00c40bf817b046e4ef404682991eea1d242b487512a5e3834a1680fb05563b223a5c061083e00c40be817f02f6117478792cb1d3e08dc135808d05321d2c2b48791264a11e4a098e0c830b075c74d8d97030a05fc0be83bf038200b402a8e4102c639cca428f66830b09a40eb8d971d363c3c0bf817d077e0704016802f1bae3d240c28e9f00a625860b78e40830b10ac0c28960a66b05c476250b1811a4cd49cb4f9382de38e20c2d29303093a6e1f981d704d205f40bf8dd71b2e3d2476480310456017c7c98f751d363c3c9658e9f020a54a414c856928593a6e02f822b00621174215808d0e921d1c94a864f262a15a440381fd1d3638327c9c05f045600c40be817f05264e5c3bd877f0f224dfc161808d04d610ac74f92cb1e1d3d9e0b88f609eab0abca8a4eb1806200dc6e34e63876e06da6d5d3050171258611b83ee91c7014ca7947ff8c9e201c70645e59b16105c6c341d78bca075c20887ff1b1e1074a8d8d8a8fff075c2f28411086e1094a8d8f268bcb075c0be817f0bca4b2c302c605086210dc78346059b1e10a46c345e583ae09a40bc817b0bca35b46bd8d8f04d608e4a4684330ee2364c3c882c9075e06dc2b28daa8bcb05f40bf8439048a10c421b84251e0e3d146e78f5101763c9c1de826b291a1dc43c882c305263b040e09485005a39ac02a81631c710f56961860483af09a4471824507aa548413488e30ffe3e4c29b817f02fa1ffc965846f01c216c40df88e304d23ac412283bf005a25842f5862b04ce075c73185e50e961e44a9382689d370a34a8a4e63889e2d4a4b0c53702fe05f43ff92cb08de09a44718eb107aa25847318f0b089e117467c4e6384d2238c73187fe92c305fc0be92cb1e8a3d5478347ff84d2238c1ea90b127b21ffca998f668fff09a447190b127b20efc758824507aa05f40bf8e9b017654c475385bd203a3a3c21e89610ffe00b2a98c26901760f5474d88e321624f6412285e50e924a548118e8f087a546e8188104a16300c4122817f02f617040309325216202ec9de951a9d6309a4471824507aa05fc0bd953100623ac47c993d90b820184a3f9325017611dca8dc4791d4e37cca1680fb05563a1a9ecc2450a6e14b429993d52162495402f805b1e6e3af4701825504ed4b1e781947f1d1d3e4e01882450a6e05f40bf817b259611bc2248f931e063c1c2e09325277a11e478b8dff27b2546a7c9c0311f2654747934f93837e05f40bc817f08ba40744a88b491482170401681db00a630dc08d8e349d63238c13483d52a6214dc0be81790a6605fc1df8eb11e8a3d9c74d81bf259600b4785846f089e014c22e84c51c7a290408e8cf69ecf0914858925500be016c7b38ec52902382a758c26907aa238ca9895331d622ef40b48e569d63) (q (ReplayFast.packedGroup 6 0x38440568afa919f05f40bf88ce970702b46d78d9b170611e4799807501c12e0e6dd8ecd01be14dc056847106a60d040bc834905123bcc156829114062fd40598b829b7736bc6cd80ad00e603826d7c0df015a2e026b6c4371ee133d614e85c708f64b925dbc225086e170ca3b4bb581e6025a57dc06f01c12bc603d95149483107ca9448d980a62362477c5d5081923b62cc82330bc1236e03c80fa91af3b9c23b8ee291ab2d2c58480e315012336706841d1c0522f645c847b08f23cda3d2c08122d91e1e3c387a4917314dc29685331c0e385423b8e02913f11e45864849883a212243fc17d02f24eba3d8d5111bad1d2e20f93bc8e7f05a473b43ef852650549cb428f812e0fbc6b8807b1b1601e46bf85cd00ee35dc6b68d83003e365c116873f0526367c6c7841d0fd640746d38d870b9e1d2c2f588031b46166c7c687ed0c9e0a3a3a5c09707de35c46cb8d8f1b0601e46bf822d1ada14dc1a983410512366c238826f08be094c57c473f9ae201e46bf8d831b2e08b403d8d8b0b9a01dc02c801f03fa1de43bd864f252a1e443f683f71b3603cc39f874b1b1e08b42e68f8d037a408c2cd8d9f1b0e368c2f585cf10051d2e6c5841d1b1d1cfe6bb8d7f1b1614b41a4834f0a66369c19184fb09aa0c245ee43f784de0b0a1f7c0df02090be625e82f503e109a635984f08273010c2d5873f07dd02be27a93fe812f04e47a480af05f207044b681391e0e09a40be817f07ee025c024802d077e3c9c20b8243077e05f40bc817b106621fc45684450e9622e42898159117a050c735474b894a04745dc8e38812f04e413482f9012e0fdc05781c112da3c1c07085eb0a6e11bc1a983410a660a0c46680bb0472227c57c8047012a2bdc3a583c70c562bf42d684c887ef02bc17c81c112da04e4783859d1b9e09a40be817f043e092405d906b25861fbc049802d077e3c9c14cc417030b17049ae4139815e0be40e0896d04d205f40bf8139030a087c1248299077e0fda14cc2991e1e3a7c797845d007a09ac2d5930908261cfe9499314853314dc296853307aa0a64811901d0f66170439f8f8327a90a667818e8f0b823e0c2cf9298830b02bc17c81c112da06143d8829907ab10742148f0285331ec40c282f9012e174c10c828d027218bc05781c112da07cc1ea8f0305321704033809f08f24fd21eac17f02fa0be40e083d5005a061404b81390a6e02bc4b6846f01c20d040bc834902f61174811897b0f5e194c3cd84950aba398a1eac7b104d2061417c80af038225b404b827702720d4c1a0804905060f5422e90230f5e1ecc3cd873f091e3e0c6f984791d251ec617c80af0382025c2e9817d02fe0efc578802c87ab01243d888db012a2bda0c2c2f90a6e02bc0e0896d08de025c13b826902720d4c0be834102fe3c3c22e8185077e00b4024804705063a7c720826b2a310616706896d1e1e05f40bf8f2f082611e44b788ef19e904e66eb826905f2025c09c82771b5e02bc0e0817d02fe0614024802d077e372c23c8243116d06160e0896d1b8e10a46d7817d02fe36ec11c8185005a0efc6e58479116d06166dd8239008e36cc6dd8341069e0bc416f8095163504e605782f9038225b46e3821f0492375c6dd809300861674214817d02f205fc01683bf1b9617047c687ef252a4b0ca2081d11d2e129416e81391b65025e05782f9038225b4134817d02f2061410f824907aa025c6dd8dd71bbe371c021859f085250cc3f79295258651040e88e97094a0b746d980470271025e13480af05f207044b68185043e09241ea834106a60a0c29b846f012e235446b87b1079e10a447648d78a6e09a405782f9038225b4237818506820d4c1248283043e0f54070809311ad23567978e9f1eea3c3c23b826b08ba2ed204bc1c102fa05fc1df85d9005a025c95c43d59b9e3c1c7a88f4901760fbc2de859d07a9061605782f9038209a40be817f148206146e78f4911aa0efc8b6802d051a012405d8239129b1f147c148d5830a3d247a880af05f207044b68f071b9e09a4793841722a625320c2c0af05f20d4c1a4818500922edc46a418584d202bc17c8a410a6e07044b6846f01c20d4c1a0828311ae06142ec8af1812a4ae20c2c53708de06145da8afb11b61174a918dba91b73c3c11c8e8e830b061446d845d012a2eb420984291e5d236e78184771e2d235e0be817f005a235c2bf858d0c5a18ac46d865b090a1c9c4704a4184ce2bc452088cc95e3012446c4a41838225b43d88a410852375c1358e9e948307044b687b102fa05fc52083cf077e00b4017804715e209ac74f8ea70b7a5422578c1791b76375c6ef8db30b5608e42de93a5286612ac3f78dd3258611040e8812113a929064b687b102fa05fc1f988ed1b76375c0c28239116e2d2c477c095005923b6135845d1d3e3a9ca25811891ab51e410c48cd9b9e09ac05d47b191de371a05cc45d01710be652082f8896b10fc81843cf8a6e14b42998dcb04d64f5217cc2f906820d4c9ec8283079e02bc13480e111aa12d4a8f88cd007609ac4748f830ee21dcc3a987b111da408c9dc48ed8b5e012c44f809907da1164a978e0300962edc96748e99c1a0a4476448cd9d0e0a446f944b584d223541a48353055a0be41a093d9050602bc0bc84b50b12233441b826b01663a4c47492cf261912d61e7826911aa) (ReplayFast.packedGroup 6 0x16fc2d68ed90cc616525dace8f1d0e16743ecc5c30bc11dce5c08a41077e0b145c180e102fa05fc467877308b211ac3ec8dbf011a1d243a392950c9e377c9838e8f1d7206fc407802d00f62ed26dfc17d02fe016402f802d037e3a1a3ecc2c517021dcc52083bf119e2e0c6e580e108d611645c1874926fe4a543fa9307228a3ae23b9ca41077e233c5c082c5170605e40bf80dd04ce36fc3ec877326fe372e046805f00b603fc6fb4dbf81c205fc0bc80dd05020efc4678b831d163a1c02f85c3011a1d1c9bf864f0fea203c838935d1b952e0652083bf058a02145c180e102f205fc0178037006a2e044678dbf08d6037413382811d0e41d483d8dcb976a0a345784dbf8f623a3a520c2c5010a2e0c0708dcb000200bc01b8035006629042e08dbf1cee11ac9638e31050253cc78d80ff1bfe43d423c939a9cef05e40bf80dd05023a3c71285af0eaa0fc425e844c9b7f36fc0704e6381ba0a047e84dcb9cee398c5c180e102f205fc7938061011a1d2494a92c31cf6037413387d91b9636fa73dc4591d3636da73bce63170639dc3a4808d00c2016c07f8e029cef4a549618e7b1b9639da73dc0851706038429b81790a5a14cc0bf85af08d61d541f880dd089a12ec13382810fb24f5475580610b82166c04684eb1f1939de5c180e1258e3c0c0e385c1264a03fc23c8bb49cc7013c02680511706398c3a4808d00c254b2731cb83258e4a546e54de5823e07426efc45908d63b9c9838ede970305e40bf8b809baf1f6498883fa9b971674a364dbf9b6e05e40bf80dd050202ea6dbc46b1e0d290629b81790a5a14cc0bf93d514823c0a5dac17902fe37fc5208df2970300bc01b80351dbe3a2c520c46b0502037246bc05f002200bca16487f88d611223d8c2531ad90b165c180971bbe2e0403c82c51cc61ec46df8ebd1da24ef476047b19706025c5c08079058a377c73187b100ee3a4c2e1809700b22e0c04687470c9e41c443f82931dc6235c992487f812e01dc0b48e7a8f63025c02c8eef1bae3b247ba803121610b163d880e10bd6025c5c0807700f2377c5c18a41176a21fc7978ec91ce61fac1628f7c90ff377c5c08a41012e01dc02c8011170637943bf937f0f7a023475880310066372c6db8db310fe17043ab8dd29bcb2e0c6ef8b810f622ed407085eb012e01dc03c82c51bca3af473393891e79379604b8b8100ee01e402c8de4948329047a484251e4d1ec607085eb012e2e0403b80791bbe016473b87b101e63a8a3d8c097170201e46ef801f004202145c180e102f254142ca85af0b62185c2248e63049e1ec44ea8af701662d2273bcb830b9e37947978dcb1d7a399c7938f3d006210dc3c193889bcb2e0c6f280311d6a39dc7648e730fd63df275ac425291137966eb8db71b7e379421287ea9d47025c5c080771d463a4e0188e929d472e0c04b80591bbe2e0403c807701c2194c7a08ea31cee3b24a038e729d4f193c987917d22953a8e2c280e10ca617ac04b8059170614b41a484250b8202349bf87f50ca21784384859b0cc63e6a749c1691b6d387670c85cf1d26387274dc59d26293a4e2f587030ca61922454c8a91ef1398e73184251cef107c7a44e639e5e10dc7934ddf812e02146ef4e119d923b44a198eb89bbf01ec0824ddb9d820a447034b83970603826e3c24704823bba5c1c21f1b8e35b45c1828f1bb609040b48e5e9bb72e0c10f8dc71ada0a3c04b807d045e090475a4d6d809e35b26e3cb831b8e360c11a8d7a9b8f08ec1208e8a9b7711ec69f4daf80aa21fa6cdcdaf1b36365a6d7cdaf1d92089474f4daf846608fc7434d9b9afe089c6bd48d191a23d226b6c5b1050207b25f8c0910e7d2e0e5f88b831dde08a47644bf19706090c1188eb4970701cc39f4afb81fa025a468c8d11e5d22de0088045012d1cfe0818096858b173c32540e19e9a0b1407081031bb50b1639f8e111b36016c45b8ea3006a3bcc11b8d6d011a1d2496194651f0e0b147998479264a17247c586cd1f1d0b1645b8ea31b3600d477982370e7e384402d8d6d011a1d1c32780e11bb60b1402883bd119e3b349ba8f70919f05f40bf81c1010200b2162c8b71d463c4c29b846d0e7e38440708ddb02f205fc57d8d9b0856016c467876f04ce037402682c495f70d4c1a0817902fe011414280dc919f22dc11d8ea28edf16ac021876f261122de0708ddb02fa05fc0df804f116e3b344678afb259600b478983bf1e6601b42e68ef3170603f46cd8037045650b25c1c0e11bb605fc027817d15f63bcc0df802d077e3ccc45b8ecd06a60d2470882ad1d352bee57d8e7717e23bca57dcafb1e66233c45b8ecd027a1cfc7088b831de52fc657d8f33119e22dc766807700e238446cd822b22d52e0e1a9834901be11e41488083055a02445f84afb80fe01d457d48cf919e35b46cd48cf919e01d4799841d1ee1233e0708ddb009e06fc0be817f259636bc01648b782fa05fc45b8b831b3601cc46792cb1b5f0efc78984131e652e0e45b817d02fe107c2158f331e26020496548b7916e01cc03e8afb9cee05a46cd48b781c2376c02781bf02fa05fc965802d077e3ccc39f8e1108f2255445b8249089122de0bf817d037e03846ed804f005a0efc7998e1108f23bcc45b81030482366a39fc0e101fe376a070cafb1b362e0c70880ad01c201dc39f4afb9706))))) (q (q (q (ReplayFast.packedGroup 6 0x1d62454c055228504261188108913f01c4966480f8eae4ea41e9480780e6175ca4c47ff82fa05fc403478380da4e72302c69f0fd1179600892b888ab0f5c22742c5a88a07f2147c2ff03fd038634486f4807301dc07d402f80720b146c784551ae200bc6c9828f170603846cb84330bca362c226847900ce17043aa83fb21e2361a2f2c02f058a00e46c98d8f1b2e10cc6c184551ae20a3c5c180e102f205fc1df85e5119e35fc148907926ea361c3bd846b0f221e0c06e45e59b26363c6cb84331b060a3c00880511b0e113c83c92af1afd14de2ce842d1041115616287ff007300e40378afa80730d241a9802f0e7e01cc156808f00ea2e0c01c8f2b1dd6382c7628291113e3d1201cc0390e7e01cc047807100ea14b4299802f09e60d241a982ad1706115479388a91cd613445874455883610cc79743d587aa3cac79384271e050f561ea8f0b08363c1a1eac41508263d1201cc02f17061cfc1a9852d069214cc0bd8075012201cc038808f055a13cc58484551cbe396c1488dee805f00bc01c80750e7d0f3e0698626805f0b145c183cf082200e421e8d871b2e0efc1ea88cf051e01346ba804f1af600bc6cf8bb7286500be162828f00720efc5c183cf07aa233c066817d0102070405f80e1082210f46c38d970b3a00bc0268d75009e35ec5208da30b5a17ac77e862a87ab10f46c38d971b0610446bf85c320f24d746b887ed00f6193c1ea85d115e24a7c14684e303fa01a46bb43d580f63d521e7c2c51b2e0b1414780e10eaa18141628d97058a038414787551b0e360c01c83bf17060f3c4678d7f01fe41e46b843cf8b3a00441ea87ef286617846cf85bf269a13846d3403980720b1440788cd01c20a3c3aa85e51b0e16746c585c11706363c7c687ef0fda4c3c1e783d5a5864a542ce802f009a013ca208d751bca35ea1e7c2c5051e0f3c02c83d507f50f3e1e783d588f2235a01cc0390e7d0f3e0be817f12a6255401642f987aa3c9c20b8f06807322dc466880f170603841a9834106920d3c0bd807300de0ab447480391d7a3c9c701937505221dec46a879107aa0b0c2d7938b263a1d5413382f9079d00e65c1880f119a23a41a4807306a601bc156852d0a6e01c407085330072381c6fb8def083a06f43f58e1d1c2900e65c1880f119a23a41a4807306a601bc156807100b205ec46a83bb1706038420b841d1e0e3b0473585af263a1d540dd9375097a373c3bc80391c7123a61a4807306a601bc156817b1dc63b9c6fd841d11ab023c46a48cd9e5e0b146cb8eef17060d4c1a48f490e7e01cc0378961119a0ab44748479011e2c32407cbf1101d2586039806f1d9245ac706481180da2042407c411058a2e0c1478d831b16363c40789611afd290656282e5273125868b588d781fe35c2454cddb1dcd203e6cb8d8b0b8207042088b8301c205f40bc817f0892363c1de85af00a211ac01683f101ba016403c84bd04ce0a046b88d751af611e401f8dd68fff03fc14747b3808616ac98447b188fa3c9a3c1c26705851dce01093408edf03fc04b45a98a5a0d24389870a858b021407082c50b5210443aa86050b520b1407084110eaa3c3c2158f488b530b145c187731dde16a478780370f063b243d98f2f0ede173402f808d11ae1ffc3a3476f8ee61e0c764805f058a3bbc04280e10ede1ec474f47b38ee61e0c764805f058a3bbc2d48f0f006e2e0c070817902fe1ecc008807b0ede38340468e9f0e921d1c14092950c9e0374190845928311ece1df8773058a05f40bf87b31d3e201e0df804f00591ece16287830ee63b247778b8300be16a47878037011a1d2496192950b561dbca2081d1009a047c72047838ee60b1477787b3077e1e0c46747b38b523c3c01b8b8301c205e40bf8f2f00c21ecc74f8281009e037422c808d1e921d2494a931501fe15a4706847926491ece030876f0f0701344b0476f8b523c3c2d58037170605e40bf808d0ede1d24133929528d203722d4cb8301c205f40bc817f077a16bc028846b0eaa0fc406e826705023a7c01a87831d920704467802d1e5e016403c807d011a383473987490e8e4b0c987930922b61f8c2d48f751efa38b44544783806a021402f808d0e921d1c961864f261215a42d4880703fa3de4706828d09762bc42264773858a0214070817902fe1dcc3c1802f006e00d46db8e628f071dcc5208b830f66203c02c807b1dce1e0c760480f8f661dcc760805f1dce2e0c2e1942d0f07381c3c1880e9703017c41047b3858a29041df88cf009a3e4c3b9ca41058a2e0c5c0877300220144026804f176a1ecca408dbf177a50cc7244bbd80221fd49bf808d00ba05bc7108bbd2a1d36fe7478e310b3e3c5c2de85e1176f1fbc9618e968f670144027804d077e2e0c07087b31d1e38c46ff859f00b602343a4937f25861fd40e885e105ca16fc2de8f1b1e3e2edc78b47b3809e01345c18dbf02f61ecc94a874f0fde02349ae805b00ba16fc6f78e19062e4dca6dfcb8305da1674a208b83258636fc3fa937f011a016c6f98de51bd536fe5c185e6976f17ac33185ad266d2ed61628773009a00445c08a4117062ed4046805f00ba38a472d8bbd26692ed61628773009e01340288017170229045c1937f0fea2ed46df805f176d36fe9bf87f50e924a541df8b8301c23ae47088e290bd61744562935d1daa) (ReplayFast.packedGroup 6 0xabaaaac20f297a01dc15855538aaa1c32a4fc3771dce04b4a4f5357a99e0e5c9ab555185e254840f65353a6a64bd2aa7c5b10c51553610382b0aa971a8c380554985a21a3c3408eaaa7831b9c9e05547854a0c6aaa2c2a326b5550e24b85132a830f5c261553f829e0524016553daa7201f41564f278dca3c9aa9dc04d009e0bdaa9cc2b3055a54de2e9821aaa670de434588eaa3cf05e4a6391e70bd61ddaa98c68b0e1e538283ac37720e954b624f8538a4bb4974a94c35d0761549e34b8f9aa6230e8c98855238d223e6aa8cc6912a31527ea90949f05e145c61cb926b24ce45c2a66c3a52999548617885b505e9547e03f815ca69b0e8c9a64ec985a23b22a8dc5010ded546609694beaa2b0bcc2d88f74aa2320ac380550fa5321b5aa84c24d04aa01cc95554f58c321be2a79c38b076152fe28a926ea94f155c0d054978d6a0c723f3c7e70761054e2ab81530341523e1cf871f076d523611e91949f9b3f3411e8fdca90f18f438352af8c724abaa42c531098952062ac9278a8ff175c36b5469a8d2453ca438fe8a8d351a4119823f226551de3fd87f0a8db01bc03982aca3cf1b846ba87770ab2173c8f354699f9e089c7ec546787e2522c0288282a8a7161c2c68646a89700640158132a88b0e5c168831b28224da634e813d26d150b624e86ad28331a047bc47d3872e1f4ca674fd7a03208e47eb4d839b8e365c1218d82a82b105c7fc541185a20c62a03d26b25e94fd69f882431b314fc66c282471de14fae1a68282a7b3175c03c8218a7a3128c29c53bf8ed220ac6df53bd872e37ec0a387d2a7730b9c1ac53af833602aa9d6d12b02d2404a9d4c2d10d6a0c6a9cec07102b9085ea4b82170e0d4e6e0399162a7330acc15685d3271301cc10d53758822178a9b9c255049a01cc9a84637808618da9afc04705ed4d4e93494cea69b053ca534edf87523b7a9a0c6b51ae93a3e30b8e8ea66b0cdc46044d98a021362988c6bb02a60c72986c0db2525061e08b8186a5ff0cdc1968b36a5df1b1c38652e58d164b8e39094e0a597092415652c7a97e00ba95ac61b0e4235c20c3c0ad030d4abe3049462a55b376c17b529d8b9e1b2a94cc69d0c5e1c02949c1d5050d3b7e32286431dbd495634781dd05ed483e30e828692c31ddc31c8960a3cf49e409a517d8bee1bb413a81c705e545e630c9296a2ef080c18d51719b7e483c0ca4f2b838a3d52578c259075219045788f2b0bae4a228b6c21125111e2ea67878b032d4516373825d06b1450e1ba81e322831a3c179513f8e2e4d9a878d26d0329431e0ea824ca16305f41699272a0f31a3c36d4f7d81f23df283ac12901ad41c61eb94f4a0d70f6423a501d80fa08627e8c123025200b23b9c3a505a21c5c7b893670d6a3d343c686390c7a35d418d831d0ee64cdc01581589f370ddc9a94f9386ea0d3417382829f1f49ac9798d429f1b15e49f84f8b87b23c0a797c34d067e0d4c7974f87869a0cfc1794f7d81ee00b2653cca702862ac27bcc2d50cd53dd617982f500a607b27b8c2d50d024baa528c5490a9a29427b3c6b325c53d56169802c9e9b1a3c36b4edf86ea49cc94182d50b290a7e9798393053d1b163628ede9e7b081407c82b09e6f3c0c008804b253e1132795c2af1e560aca799c051089d3cbe941929d06b13cae03c821a9e4f0b541ac4f1f877a0efc2224f1b86b24a0c12e85949e2f078c1434f138fda4c3c8ad4f0f80a20fc2785c02302b9199e33385949e0f16bc781c44f088a01d494f4efd80e60852779c3d708d93bbe05382649dd715641d5870c9dcf04b40c74ee38c8a165276fc6bf0b293b6612e94629dab0e240cb4ed186f6036c1444ecd8c86518a32ac6410ca93b261d183589d8b051c0ca4ec186ea04b475ec0db031d3ac6290812d1d613ae60ee82549d6b376c0f68049089d3ac61eb84ca9d57165474f821106353a8e1688e0c8cdf19bc3f44e9f8d5e1ae42ca4baf85a22eba749c1d504a93a3e1ba81e31cf709641424e778c7618fc2ca4e638826450245bc417116d0a5621c8294901f173440748078492201a3c1c41d0f0533d60328cf491db170c4764e49883a4e72720c5ab22e138b62e08f8c9c3b10749d64109885a042270cc417227d372e3488dca9c2316f49bb48d18b3609c217cc2f911a10a6e118829a9c1b0dd4a294e0b84724952703c06b26bd380e11f947e864301941904dff847a4ab26fdc39125fd35c61bc8d709bef010ca33456b80da15aa6f9c42f277d2b160208ac49bdf1744a474de580aa45da6efc22d26e91f8e03587e291af16c446b48a98b6622a2467c3bf119d376e02b92ee9baf02048bc4dd380ae431a6e7c3a90c8a081c9444dcb85a24d4a6dfc3970df936de101935a9b4f1abc35c95049b4715441d287089b3f190438b87769b1737546e985388def1bdc0ca4d87828606526bfc5050abd35ee1d091e69aeb15641d587089ae31a2c3794bf1869a0cf40ea8284977b0abc15980a128212ede1a3833b0c3a0a225dac4cf20c12bee312929695e30ea4320870694831ac49e84961875615643bb87090c7a4f424a9c0cf06f6075493d8255069a023c04982f102464d12474c3ab27d5235e027828103e123562328538919b16b419c48b78b8216749b080370fde1fb494a930f288214046e14193a56a064a14ac59d052a4efa3acd2952586)) (q (ReplayFast.packedGroup 6 0xfcc20d9672acfb034423a567ba3ee488c2139672acf311442385677914a229c19288a2aceb05b4891541b80be08ac046533d8b9a4cf23fec463007a1ff4a0d5673a3fe105490e567187ea335ab37c075013559b619b8b26acd714bc26156698a9e50aab33c5270acd329e6538c6aaccb01cc10c557f803a55fab31c0d3050d59869d38566acbf1c8ca70472b8e561bd2937c51124dd597639294d0ac731a2cb1c565b8c3258eab2cc3730e5245e2aedc7252bb5590e1d48706a5d34ba42af563b8e425682adac521088956c630694628d27187c34986f883330e5c0cc51b7ac7610c421291b69d631a44758484980ce2122379c37d0de53b361308ecc94a314fc5285331872a4cc26e5c3771b95555e16d95b49bdf01fc6f7435386a600bc2fb834105112ef6aab8bbc8307104c0c150c5827a43123c0c0770f0153e60be95b08f6b138cb2144cb8d22560ca7c80eb0f6a132a682c5050a1a1424682561f877e0704b0f4ff19fe210a4806565785e6476ea3882f0a103476c84090a90526421a8edd1ad23b6464a0f3c1e70b713f561218241046a3f52b2ac33b0639594e06693f6aca3006c00880dcac9f150429e89d6ac9b12f4236564b8b660fc2b24c4bb05e9591e1c48d86ac8b01f49ac564380fe1032b20c5d90b293c3e2358f0eac7f14f429d8b58ac7b091c120963ba37a10648e1561bac36475c1238fe6ac5758a47f8962b20195866b0c900d045a3f6a7f0cfe91fc2105c7f1563986f21be2b1bc05f1045043e0878132ac5b06fcb1656358a4211329fac449077a0f642ca53f1a7ea4fc2b19c53f0a7a2d7aaa8c01505a6049caa84ee786ee3b9a996c49b265958c624d8160a73f0b549cf562f886247e2764c17b1d914fd612093f4ac171b4c17a4fd9ac163f62b14d6292402106490f562d83860a12b15c4171ff558a6212843123dd589e29e853b19852fde29e853b17ed53ce1b094f2ac4b16c43165623a8fa11d2b10c5f7005d587e2ec9504a09309b41359048ac3b10241f487390b660bdab0dc24104864032b0cc22b048a46aab0bc53f0f2f14ec66e430b8f2e0c2ab0ad26d2a51584e1cc839b081d58462a0853d0a76293ab07c53d2c1b14ec4b9468586f21a1437c560b848609041148fdc9eb315f47ac560986ee3cac17a82f3037e3f42afdc1bf2bf5581e066802ca65b0b4c99656058b6243a22c8c5790b21580e34c82f294ab14fc2a0853d14a958066ed84c505de130a78dc3751e3557fe29f85410a7629a2afec33b0e1957ee0e0824aabf348449198425200157de15e9468a76f16bc1f44f0f8b5e3c3a35fc3a50d7e56da8cac35f06ba0d844fb513d8dc60b449db4fcda27a091c1188fcca27b44f4111823b1f9944f689e822f1fa944ee8ca913b044e08fc7ed513b9fa608cc89d5195a2fe403411291aa9fb357dc8ca82471fb157de11782311fd157d603b8079282157ce29f853d15a157c629f853d19953d569418f5506b146b614b82912359476e14e91daa07340e4139914cabdf14fc29e853b1a49432e7f3816f219557b63cf855e9e17006c78555878cfe561aaf5c38b07122baa9b2cddb03d64d9423a4ca7866a2dca570cae1194d57a6101828b1af5579e2d881f0a3cf0eac0bc86e306fe4a0c8f34667a4f2199c29c55e5838a00a400f815906451bce31086870de53af61bd8ebcabc701f495455e1831e5094141554b8722552aad7c11b2b5d45c61d09170abbf1aec0ac55dd86e60e64ad555db86e60382aecc29d233136de16b8db6abaf06eca1481faabab2f441928bdeaba7235c12a55d18d3a1b52ae7c6ad0d6e5412ae6c4e50d954c662ea9318ab970d8c3b155c9871e0e5c658436384ae0d8c3994ed18c3a3b42ae3c5790b6254229d0c58527414da61d08203072e36dc9b4831a95f70df457d55c586fa19f437a55c386fa0d62ae0c1d9050d56fe2d88626ab4f1accad355bd8d6a1c32addc53908ce1322adcc54d13bd56de16c831aab6b128433555b38da256ca40ac6dd102a1b7aad9c6d30cd556c637282db06b11e2e93592670f1511562908454ab5f047c53247e98ce21fa2ad6c1bf03820932ad5c725076d56a639783b6ab4f14549c855a58c321bc2acbc24d2b2e094aad1c61f0d0e1bc2977c3a525dd039e94b86f50c1a187c07355a18d121bc2acfc70f2681054e1d18152aa8f0d34aa3559d8742080cace8769105636fca67869d0c5e535aacec3972ade065406f813d2b37566c6bd419d87321c6c35a819cab370d346db55998e2e4d02acbc04929bd5656101828b29b6066c6bd5593841e0ab2ac8c30d0559563e16c958d8cfe41ba8b8d26b24ce45c41a6878b872e1e2a762c38f1d89562e02b933eab130e6c1db55878d1a1652ac2ce9f0da2560e1e183bd098519ee027804d05e119de33d856d0ced09d61ae82749dc7190c77155818b3e0742abfc011026555f61bc95150df155ee97e9550aaf30bd402982f2aaef49a497a5575aa2a1bcaab9c397032955c61bc86970df155be1cb8196aadb0f8c09784c4aad711cc29784c8a80b193c2089404aad3012c23a5567aaa2012417852ffa5fe31fc1978b449fbf08c47ef556588021132062c25f018a4f6aab1c47923952b860a2814115c1558631780df0561557e1eb84c4aabb053ca5e555b8b5a18a2094c1292ab3079c17b55478e06551aaabc1c30382) (q (ReplayFast.packedGroup 6 0x4a5404e831903ee170c6ef8bd907a61b9429586e30a6237c4738806f191a3a0c6868e6909e601b436593970b9e39f2686c6e70a6a0d5c29581bf077e175498c95d70b6216d47328e791cfe16847364c8d9ce214ac298869d06024f8c27a81fb1cd20a4c9958e7c97b3377c2e18bd91be232347418301229607ec7348293088240c473e4c8d8dc61f74734806d0ad64cf49cb828d099a4e8c73e4bd98b860f4a0fbc24906a20d2c04e831906b64c3c37286e31cba07dcb478ebf00d61f8c1fe83fb1db6133436585cf1da611dc76141f7813a092472e835106960c6410f835b0fd64f2c1aa8d0d0baa174476d82af1da60c0c0fb844117b20a5c6464d0d9c2a01d41df86e70dca06fc2ca85b51dae343476d83030cc21aa426684d3081a11047634e158b7e3b6c686c7dd03ef05b4763409d843e09242f387ef252a02742dd85c31a1a5a3a04ec21f04920d6c3f5864f0dca1b8c0fb809d1bbe4fa417e80e51c2a175483bc4ef0d953856987821f0c9e4e5c9f482fd1bbe14d4372852b0dc614c483b86cb0b9e040470a5077899a0ff4642c1011c09039610f835b0c9e4d0c0808e1a813b07dc10f824906b61fac987834b06a2027475f83fd099a32140eb831b01c9075e373835506961b8c2e781d70ca13216b468c8c81cb092444f8e2b1d7e087c1ad85e70fde4d1c94a930f1db64ecc763815b0132039475d859d0082510425281ab0a490396a3e938b094a3b5c2cd866105c619e204ec24903ee087c1ad87eb0bce1fbc94a941d00920d2c1a881bf190a0c6c686809d1c56039475d843f2316138c0b98ec681cb12b483b8ec6813b174476983bf00e2227c95394f7032202740768df9052e0392686c35106960924642831b077e012437386e50a6206fcaeb85951d7616d40ee8ed7158a38ac44f810b09c64ff2642c3bf0dce14d41ab852b037e17543ee93192bae3b1c2d885b51d763b0c76785a11dad07de0fb8c8501321eb2642c21f04920d6c3f5864f1a1a04046424d0d84923afc0338c8d820237e20fbc21f04920d6c3f5864f03ee04046428ebf00ce37e2642cddf00da38124accd0d1a06121467c47439d8601b479441f7820207da25ac099206107de25a821f04920d6c3f585e70fe21e441aa834b055a07dc10f915883ef07dc3a144b586a20d2c124831b0002087c1ad87eb0c9e1b9c1aa86e3096a0ab44ac87431bbe0a4c4088e168e871b9c3718df9052e204476944b5877e0d441a582490636087c1ad85e70fde4a5432786e706aa1b940df874303f6256415785d1096a165475d85b11d864f14767495981322f62408c5d10ca11d0e1a8834b04920c6c3718743013240c464689591da51d0e04c821f04920d6c3f5829306a20d2c18d80df07e61b8c6468c85266220a43a184808fd7193c1a583511d6e170c98d8e610bce1fbc94a87eb06363bfc1809343229607ec0328ee51bfa204483bc44120ed20463718eed10223b8421f84b5191a3bdc4acc633190920460008049095a4afc9ca8e2f094a3bec17793548fd7193c2f387ef252a4c6c730930f0dce14d41ab852b037e1fac77688111dca0efc2ea93192bae16c42da8ee11dd23bd42d08efa90231b8c2b5914b267a0a3417e84cd27463bdc40881011bf91fae987864f0dc61f742728ee50ad6452c816828d05fa4e8c77b84771dd10d6e10f87ed06b6179c778435b8fda1eac124821f06960d442f38ecb28d63cc403689590d3a1fac1809343063639d41ad877f0f7a4cf4266815b0336561670784791e952566124821f0fda179c76587ab28d63cc42e6806d037e3dfcb4d81fd0efe1ef499e84cd2b0a173caeb8f112d3e2562ac2cecb1eee06f47a549598dce1b9437186cb0b2a5a747b18f810d9a56147bd84a901322562b4fc21f04921fb42f38f111d961eaca358f310b9a01b4b4d81fd0efe1ef499e84cd1efe0124372834b0dc60d4429885790b6a07743658f7b06322b14721810b026e130cb4ec6d11f015a6e7bf82491d961b9c371828d05263ddcb4cc5cf0ca1575e37386e5037e0ef42db85948b431684254845b079951ae12486e70a6a0d5c29581bf077e5a4c788946b1efe4c643ee85970b6216d47b18f731ef612a41e6845b1e9551ae12496931e220ee41df8ecb043e1b9c372834b0dc60d440df869d0b960c0418d96950b2a165c2d885b51ee63dec33095d71eee51acb4bc28d0ca151ae76583010b9601d410f81fb0efa1e74a3586a8abaf0a4c2f495d6ad2b3b2c1808355069617441578f7705262f64200844117ba3d8c26981731cea227c7215693877e3b2c37383550a6a1b941ab852b06960d440df85b7087e4c642ca8f7f0636174418082af1eee0a4c5ec537b877e1b9c37281bf26f616542dd85d126ba4b8478c537b8b6216d4b4885c326f63b5ab48c81f21ea3e22b47c5c10b863afab46d30f0c9e377c769915b1d7d5a2e7988f1108323662b44c59d0b363c72395c3730e555a1e1369308ad0b01941168291058940be136902ead0716cc93755898e5e5622b40c4cf0b921aa21ffc06b09aa0ffab3dc41308b6168c1fd8001262943be87784c8858b170c1625511872a4bcc31987692a2156461a695909dbf1b8c76f54c386f2530a407c223101d404e038940e9f7f59ec80981731f7d59ee0ba816f21c959ceb39967aacff05b47e55673ace6481c209923aace7) (ReplayFast.packedGroup 6 0x35bc3a386e70dc211dc724967b00023674a358e9a8e9f0a04a1841e98e8e456404e81191b32170410f86e70dca0ef42db95d7266e081c10585d71b4236a42f387ed261e456c3f18d731af2364423b81e926251d1e04e81191b320fcc9918d908e7712f4b2441199cfa046425ac41f1e9504668ac8e7d00c20fcc37386e5096a0ef42db93371eee1d1c3dc87bf0f361d3c39d80331c863a0c25e8f4b2916116408c47479cfa456425a95d70bae3dfc37386e5077a16dc99b8f770416081c2dd8dc322b61f8c2668e0f230a39d225ad1591cfa01841f98f11006e1cec3a3930f2d2a56147bb85c5096a0feaac2c0612b0a0fec2e49692ad2b0fcc0308e7d1e2200dc39d8747261e1d2494a8f631be644e47bd8f7f0d9a3e02b49d69d1efd561637386e30ba619441559584a86311643164e7d843e10942f391592862575c2eb820d0416081c37386e50b6e0ef499b821f084a17043f6930f1b8613343fa937f2d2610942e080610fda4c3c1fd8dc3099a11dc23c81691c2e461473e569380c20234019969302ba042c71d56939cda1f8c7ad5431884a087ca1880372a395a3614c95d5a51e4f1aa18d4311e3a05d40b781691e1a38cc73284bf0ee9565637286e30bae0c5c3655431884a17040309159043e50c487a87ed261e370c1fd84cd0dce1b8c0b781691c6639943ad807d02164d640ae91312b2a082c700865108fa3c62a18c21f084a018401b9431287154ae6c884331b294f1e2ce8431278d51ae22c85b127470a0431653979dd2377c9cb8f531e5240c470444eb8bc213aca0d516b9d963bc4373835506961b8c1568e0f0ca245ac2e88f30a70f1b9c1aa834b0dc6174481882ad0ca1495eaeb85d11eee099c02f83ef1de1456604e82528e773cc404e821f011a1044b45842302de51f439d8f629d0705d47b14e7182ea3daa70ac031006636d26f2d387279132ae01885992a553236231931497b305a473c481180be205a405c1691ce91fae27086ca8fc310942188f048e7712f472140e59e4a10646d640af8d463b6c17f8e82813b087c124809d082203945ec80af24ae1cea3bed1591e1a10a47a3473b9ce210443ee873b2bae51f425e877d195639a23bec7dd0e764e2c20e81f70b9e5a3c36885df0fda193c76e806d0fc239849cb8e7c8e77323420b87ea815f2f64072809d0822092410f80af0e764afc295853109f651f49c584a5097a1df474181651ca11df61a1835105ea0d2c18c968f0efa397475f8e2b1dae0c0c26a82e318411df6180877d1cfe388c734859b05c61984405914a8efb4c6c3be879d10221354655c1651c6d204618086e102ca32ac61086a90ce2393a39dc41120ee3854a3e8e6902ca38dc26086da815f2f6404e84110a5614c40578bd901ca0274124821f00ea0efc02486e706aa14d41a586e306a214c40df810302020ab4055802d020e04545f0873b1022379239dc3b9085239b47618dd11c1201a498d81bb007a027c39d4de59d7637247848e011e32027c67a4be18b6e37925ecc09d08222f645f08be389c6462a5f0cbe1013a10445ec87ad077e039412486e70dca06fc36d85b50b2a16ec2e8821f17c6456621684331e112f8e7638eed1eda3da47868301052616749c381fa97c30d441a58249013a10445ec87ad06360d541a186e10b6e575c27c85d1055e45647638eed1eda3da4180829317c22f8cad486dd25b22f5c396853f2ba945661248bd92bae174404e8411009216dc1f684f90f5a0394219835506960abc1a8831b1eb63ba47618f5306020a4c5f0906d25b207c25ecc0e5013a092410f8e7108222f6495f947d09ca12f48ac4bd986960d445ec831b113e39c48ac92bfa57e10742148f04a57f3ca420b8f08a2b35a3c208804906aa0d0c1a885b728fa0fb49c584a505ea07c4a019159083a3d6c0fb87431d8638ec7ab83010cc24fa4171880aa2b30d0c1a882f506960c6c75f8f3f1c6e3cec18082e318492f665ec8e70a0ef41dc20b84211e1941de796842d1e0939c670a8f2d08663ca270ac4211a1b10747a34bd997b232363688f4297b310742e347eb8da23c922e3c6d11ebd07de2cd8f5681cb02741248ecb01ca3cc40fb83011efe5a747b1841b1e9512d623b8f4a83ef3cc41a5835103ee0c6c35c95d706b73c442098f4a83ef3cc47788ecb06aa0d2c7a58101055a383c148847917b5039677882491d96027420880e503ee0a4c1488f772062383a0fbc1011d9639d417f835106960c641aa82ad03ee07e637386e3102103961248ecb013a1044373835506961b8c1a887ad1efe0c6c18080e502020ab440881f79e96383c7bb847b17b5039677882491d960a4c1488f77096a383a04ec249043e0d2c1a8835b0c9e02747658ef103ee39d40728f3103f21f742208f7f06365a543da40e5813a087c1ad864f04923b2c778930f0dc601b42e6856b22964cf49cb8321051a0bf407284cd27463dda0fcc09d043e0d6c32782491d963bc40fb8e750dca1b8c2e38e0f0522019419081f9268616ec17e90771efd171e124809d1de25a4c1df821f06b6193c76586e706aa14d41ab852b069606fc25a82af1eee171c14981fb0fd60c0498c8f7e8fd73c447b185310b6216d47bd84c30952195c60341f78dce1b8c03483d305fe4e5c2dd81f92d2e3dda04ec35b261e193c124821f06960d443f585e70fde)))) (q (q (ReplayFast.packedGroup 6 0x16d4a908e4f088a321a14dc4fd07e614ac298829b09e239442678e7c85370a6c2688e4b1c4617343fb8e2a853713f41f9852b0a6239f427987f71c560a6c99e4e7d888a2d3a725c4fd09a2388c3fb8e2b00da392c1fd829b8f7a1fd414d8e429c9738ec37386e508ee392c2e785951e3e22b26bcc4cf1db535cea9c8efc8cdf2dec318c631118619bc5b54caba61e193c37386e50dc622b45ab85950bae173c75d8f19205a18cc2b54c8796aa2d343398b1a97cb4fc45a94bdb9d762c3603688168aef08bc9e4446d80ba14d4176c46f1ada11b20ecc57705da076425acd99096a3cc23f0c7e11b1a105c6c4457783b20bb41add3231b22109479442ed83b20bb495f8f3103b20bb495f835a85db15dc0ec841100ba376c204826706960d540378073055a0d0c37194030c9a0bb47948e051d7e3b9479c847b16190bb61a58355055a1b8c32682ed0fd52c361488c008fd70d2c1aa82ad1de21b8c32687eb1d8637e47698479052e30023f5c6e30c9a1fac7048e17052611dc60047eb8dc619347bb829108fa08a458642ed883a3ba47048ec305da3d4a3bac35b1e6115de20885768e9f10cc20d8f3083d307a43a78f2d08263d1a3a7c427082a3ca20f4cf051e12106c78641d9882207640ef81e883ef0a4c58941df80ba077a0ecc1d903ee3c4415bc1bf0b6e1d1c765805d1bb63bc4115925683ef07642088437087207dc15b824504661d3c9c98eba8e9f06fc2db869f8e8e3ada15bc1bf1e1216dc3a38ec32bae16ec2ef805f0fda193c1f9939683ef076420881f71e1a5a243698f2483ef0174ac5947d0d2207da0f4c1d9082201746cc8d892b1651f40f4859b0d2236920f4c1bf03b236242db87471b0214ac1df86e70a6a0d5c98c8da91b323644208947d094a575c2dd805d2b160b742198d95097636943308679268e1fbc2ef822d1b0907661df86e706aa14d437283570a560d2c3718351037e0ee40ec859d086207a43a393190b2a16ec2e8874f00b201fc03d8075080a35e419182b71ae636046d48da106120a740dd8bdd17b62f9410086310d3e50a23a7c1d90862104421485771b2104666d08d8106aa0d2c1578d85045a04622bbc05d28a10bb6116806507dd07a60ec842d086210442da85b10af216741dc834b06a243cca2c805900fe020403a8d791b0236546ce8da51ae6170c9c38da10bd20a740f48da9063202720f4c1bb0cc20c242bb945b0401076602e81d91b3210440efc07528a107662158f4a82330a4c583409d8dca1b8c2ea87ea80bb456402e84112726017408c809d1b1a3cc421b8f2880bb04640ec805d1e5107660df91590e8e07740ef85b50b6202042ec82ed03d201740ec821f0e9e1dd410f915903b201740df87470b6a07a417685d90102077c0ee874f10151dd65ec877502d239fa3bac5e70fde4a549e38ac5195605a42528e23190e36e23a7cf4b1eae37cc71d85e70ad34a3c56242ed83d2017478441e980ba04648ac81bf0b6e1d1c794405d83b204648ac81bf00ba16d43a382ed03d23c12176c1bf22b201742da8747023215a479a8f3103b2087c37386e105da116422e862d05023732176c59d006e4c5494a82ec8ad3456408c81bf00ba16d43a3809d0dce14d437285f70ad211b42248f0508b6254467c93370cad15a60ec9159023206fc02e85b50e8e07a60b48e6902ea05bc7968e3709761dd202ec1d922b2027410f81bf03d215a43a785d90e8e575c2cb8e7d00ba17843f79295171a05a4732405d9e2239d401b845b00ba517273ec0810bb252742ec8081288537ce298810b293a4ff23a7c5690bee07a40ec8119043e3cc477296910fde4a540b48e6902ea05bc7968e370e9e3c145c6c03727891d3e29a84bd29164ed4238456983b204648ac83550a6a06fc2b483bd00ae16dcaeb8747041608340b48e6902ea05bc7968e37097a4bf408592a7276a4b549d796088ad315a40f481d9043e1d3c2d881df03ba3c5477a8f892d221fbc94a93c7158a05a42528e4726aa39e23a7c56903d2076408c9159043e1b9c37081bf0e8e3cec78290f5006e39143f78dcd252a4c1c22c93a31e691d1e37386e5077e59022b4c11922b21b9c37281bf1e623dcc1df85d90e8d07a60ec811922b21b9c37281bf0b76575c0f485691e623dcc1df87478b6216522b4c21f22b204640ec85bb2bae02740df81e90ad21b9c37285bf0b7a19d42d88595077e112479c89650ca63d0a33ac0b71f12179c3f792951be605a47b287b91cf107a610f81e90ad33c4478285bf1e4205a473284ef2b2907a62dd8569006e116c98a92950fde179c798808102ea05a47b1949d1ce9076608c9159013a087c37385350dca06fc6cc8d8d077e1764aeb85951b12165c2d885b503b207741dc8d9d1b4a179c3f79295268e07a46c8846d278a116c00383cd0cea17fc2df874e8ceb0d0c1a586e10ae61d1c33a8d332b520ccc66547478ce617ec5c645ffa84219bc2ff41e9843e36942f387ef252a36246ca85a11b21046604e811903d236243a38d908f731394aca474f9b521b446d64747a2b2027408c8d990b3a1d1c2e0821f1c5a39143f787ed1ade4a5498787b91b4239f4b3d874f0b62367273ec5d30dce1b8c23c8651055635ca3a7c5c10dce1b849c0967b000236743a78e9a8f73027408c8d990b3a087c71687ed261e1fbc94a85c11c8a) (q (ReplayFast.packedGroup 6 0x1b9c1aa834b0dc6191c32685d30559000e05c81d900ba18d40018d6d1bb21a844008db0800718d405c80ad0082076402e88ad1ee63bc46ec80031c1e09dc765822b01fa3662001c5a300ce11e424781830f921f1c0019421252a4c3ca0e967b01d215bc15c8602915b02e431a804103b2200435082431bf92006020805d04ee20044568eb7048a03f46c048ad808208cc11680fd1b0920066e2822d1b811a8623c895b030918d605c80ad008218d435047e38ba61942350c60500ba3bc46fe82770ce708c475b4635815a02e402081d900ba181431a8e0f04ee08a476546358b8250fa302c06708f2398a257ce0f1bfa08b46fc40b981723ddc05c804103df090c77b40b988da02b423b80b903de0a6c7b9846d05360f4602082431de90a6e37386e12b7d02e632b80ad08ee01746b6846d0dce1b842d8862d04ce02e4020829b08ba0f4214dc0ad08ee01746b6846d0dce1b842d8862d04ce02e42ce804103b212bc98a9295053502e605c8dd8895f01746b6803d0ce60f461218dc4853711dc0ec87c9091d07be22d8d1a815b3c4402082431dc101060ec805d00823c240f78e33284a3c442e09689015a37242f087ed261e061407f8e00830b019c23c9380815b010477080ad00ba01040f78e33284a014c0ec818504ce09bc95b8f14830b3c741aa83431e221704b4490f50fda4c3c792829b16a6061457b865305110a6e78883f3088a112436885210a363c845ed87e300e639949ac81a325f907be020846d07e6076402e86e70dc207bc78a8d6d0b62189c6e48ee107a2112414d8f1922a6040470043d1830a0a6e3298f24830b061478441ef822e010423681d900ba1b9c37286e10dc606fc2fb8f110b8216642f087ed03de22b45aa8b4916a617f457b8657053632ac99b8f2109563aea14dc1d900ba1b8429885b503c613246438f1c83df010478885990b8207642f087ed0c9e045c1f986e50dc611140f7857905363c841e88ebb2296146c97643d18f720594732429b808216d478e8f110b3217040ec8f090bc21fb408b846d00ba0d0c37086e306a212ac1e88ebb04ee3804a90847905c62c7a0f7c3f30892012422280411e2216642e081d90bc21fb42fb846d00ba1b9c37283430dc21b8c1a881ef05363c841e884ab1d764cdc463960b0cb912ae987864f077606ec8a5933d0d421a8c39a8b7d0bf22d821e8c5990b823c242f087ed10021fbc1dd8f1908ee17a431a83d11166181214dc0411e22166478486e70dca06fc14d85950bae173c75d87831e310a6e1f984450bee017446382998da219720c2cf1908ee2d2a020c2990536010408b846d03b2017429884ab0b6a132445885c1030a3d5c25793a4830b4f14947818491633d2c7bd845b095e2d62255c29908da017425588b1191a3d2a458c4ab053211b402e88b1191b116c5ae48b18b8212ac14d83f303b201745a993a5088a12bc64644ab8532168c2fb829b0082076445885c10bc24e943f784ab095e4a5432e93c51e8e1b4c7ab48b18532168c2fb829b008211b41f981d900ba1b9c1aa86e506863d2c22d8b4911624c5422487af00921fec0f6826727c23ddc99b828901fa45aa14cc29b03b20a647a585c1274a12ac2578f47191b3d5c1e4c6d31ebd0a6614d811707e6076402e8299290a32347b184ab0791323602e85350a5614c42e084ad282615a67b28d6d1b150f262228b4c85330a6c23683c9053215a47b9867380ba169e6b68dd88ad3045c02e8343015a11740c78b59023a275a14cc29b0b4e0764a0982990ad23bf22d3c6d31f02504c7c8805d1ada37a21e4c46d03b2017474d805d03b2169c24283c88b4f148428f8b50879314845a5429b88da076402e8531053650941e484c30ce6169c22e8e9a8b4f19cc02e829b284a14c41e484c308da076476d805d284a3bf42d384a5191a148470c4c8d991a3674b468f72991b076402e8d6d1ade32346ec4efd80ba3e246b68de28b4f16742d38f7a9db7116c74dc521169119ce02e829b284a0f24252846d03b23d5c2d38ee90ce63644030803728bd3236aea9438879307641e48c8d1b22018401b94931e9532361e4829b1dd211b4339c67300ba50940ec8c8d1e95392e0818288991b3d3c7ab85a70b825a443f792951182040c6e848c1807a3232339c05d0dce1b846b685b10c4e374477486731ea6194c7af467383b2454c0808e0887930a6c1e48672879706f47c243c988ba116c02e81d911822d341e483cb1c32392c6ec951d1add392e02e8d6d1b3a05a49da8e789c3301740ec90130206376470c8db89183116c22e805d284a014c1f981d908923a6c46092fd0206378c6ec8db90b4e3866035828f1c9238646e082771bc138666ec8db108f23862460c45d00ba50940298e4b0afe07b40d880cf118204046ec8db1090a019c70c4e9b80a601740f785b11cfb040c6ee467388da01743398b589c970d5429a80912c1202f408080aa8ce7017423686e10a8a2d7a14dc29b1c7612943398e42903f391c6b68db48ce717043398e451b6919ce2ce81d900ba35b47238e2f08b6499440f429b88da38ec339829b1c7e392c3698e549c970fcc0ec805d06861b841a88e4f05ea321c0f78049089119ce02e83430dc20d4429885b10b6a54847238e4f0992116c5ac8b5f0ce62c7214dc3f303b201741a186e106a206fc27e94850536) (ReplayFast.packedGroup 6 0xf601e8003000e06fc7788ef5046616c434f403d80060efc003846d0dca06fc122822b1ee63b2c14d84610bb252ea001c007010a0104236800303b201747828f31089200f479a8d6d1b9a3b9422e8245169100f60018f051e6201040038085089211b40ec805d08b62d241228ee4800f000c003803d1b1906ee23d8e04807b000c02e81d900823c14798803d1e6a3b940dd8299820637320ddc59d0ffa1d340dd8f3904ee381201ec0031e0a010423681d900ba35b42308dcd1dca099c01e845d20461ebc94a87530fde54bc70281bb04ee3ce4121943283773afcb4784e0800f010402e81bf000e06ec14c8d9d1b1235b42d885371ade1d1c6c285bd09c2360214cc2c507ee14dc73e82c507ee0a6429b859d0082408c94a87ef00ea07642ee85c3091e3b3a29bc3bf0082017437386e5037e35b42d887470b2a16ec2e88de11dee3b4c270c22d1c890fde1df86e70dca06fc78a8f190b6217442ca42c588da07640df82c51e2a16c423087471dc2099c75d822d052641ea162c5bd0082076402e859d053217743f7929520460fdc3d482c51dfa509440f43f780ba14d429585310ad10b160ec85bd008216742ee87ef252a408c02e81bf272a000473e8d6d0b621d1c6e285371b810a6603a804900ba0a620ddc007077e0104236805d0dce0d54372834b037e3dcc7888d6d0b6237643a385951de2117476585d11eee0abc14982291615001e0ec81bb000e0b1478881011c1e040c778874d1bb10b161628f190b3207642708ebb0b8617743f887911dc21664b42822d1c0207e407e828d07ee3722270c05d0f4a0a3477081d9048641ec13783cd82063722162c04900ba0f341628075091f06fc3a385b500ba057c2ec932f253d0b16020845b0b3201242fb83bf08da076402e86e70dca14c40df848f0ba216542da82c51d6e3b5c2b98ec70986168425484e10f5e2d64691856f0ff619743978603057e330a2b9ced700ea14c4220940f1c561324a0f42c580ea170c162822d1df6138414c8eec89c3168494a85c6858b170c2e885990dce1b8c2f087ef252a4f1400096970589123e7698ef70cae08b45ae43cd80ea0a66220809a800f06ec2fb83bf008211b40ec805d0dce1b940df8d991b4236242cc85d10772116c2ca85b51b4a0a649bb87ef0fda4a549e593c50b420f3400380011b2a17fc2b9848f1b02361411682c5095f0a340fc448f8ba2057c04082fd253e133427086a91b510a666cc85bf1b524fc45a48b5d0532113a0ddc0410376362422d862f0bee11b402e865727e22d720ddc0410c5e17dc23681d900ba123c2cc85a70cae180422d87fd19f2110425780fd0bf237542da81bb1bc512be5ae862f06aa0d2c15987a517f60a5c25746018b3218bc1aa834b0c0203f41598e010f4a5a1475d46018bee0d541a182891b92117c1378bba8b4f0764020846d0c0216d42d341bb837616822d3c62f0bee14c477086571df6116c67c84410b4e3bb2300c049008218bc2fb846d00ba0d2c37181bf0e8e07b477086572512116c69a8bfb0c66346a2fcc04900ba07b41338599008207642fc8dc908be3844a3b93e08bf3012402e81ed04ce16f42cc804103b2116c9f094210b8f1fbc9bb448f808217dc788845b1de23c44317846d03b214c432b8cf908823d8c24785b51ef6169e26184a91a45123e0ec846d19f218bc02e834b037e1d1c75a8ecb25120a4c5fd43d18466017c16241e58bb2175476988111f2906ee94a87ef1c21060e999941a817308ac02f940b2835010600181d900ba1b9c1aa85350dca0d5c295834b0dc21b8c0df846d1e523c241df8f4b008202e47a785b10c4e52ec3a393191dd216ec2e88ec3055e3d6c7a9822d052650cc58a8b090fda10043278b0f0d4607ea05cc04104ce3c240018f291e9616741dc83bf03b20174373853506ae14ac0df85f701723d5c0c18f530bd216f470887ef0fda50843008ee90cae090c46187350cc219c47ad8b2703c64c620c1c041037e1b9437380031e520efc2e8859503ca078c7a580ad0172099c0ec805d0bce1fbc3f68ee90306170c76187a5051a41ea0c1cf571e124a545628e3b1e9616741dc86e10a62060c2e38f4709864e542548007079a2db459085f90fd1060e7a58f571e1216741dc86e11eb619840c1815f1d8606ec40b83010e6a4a442fc8b3a83070d2c1a8831b063a02046f940b980063ca47a583bf1e12076402e86e70a6a1b941ab852b037e16d4a1287472632165471d85bb1eb63b0c2ce834b06a20c6c11883011bca2cb42568d9108823d1a020cf0900063ca47a5859d08da076402e834306a206fc0c18dd108c23d3c46092950fde01047ab85b5284a49443a395671d8623b46c840419e12167423183b90cda0f4405680b900810f463708b5f19f60f4412384411b21118637386e12c490f463368f090dc214c47a384c3095234920c1cf4b00ba013c0f685b51eae35b47a78f090b3a0ee423681d90dc202b402080b908c22d7a05ccf5f01721b447ad40b991a219842df87ed01722be444d85f90e6902e62fd85fd115e1cd2020cf571e121b842988f47098612a45ac8afd0bfa2db2001c00300823d2c056c2431dd1000e056805d0006116c22e80b90b4e3dca05cc0b9015a000c22d845d030601741e88d6d0ca637a21e8c0ad0006116c1e8418388da0a6c7b9880101d3))) (q (ReplayFast.packedGroup 6 0x32120c1cf391f2a133c7b44119807a000c2db800909f24c74a4595d7016a175c37383bd0dca4cdc295853109e201746ed906d1a7e090c05ccee51dfe133c77640b58006522c01e805d1bb602d483680b90ce6090c01e40b98dc22dac2a28b78816b000c2db8009263a13e401e95d703b2173c05a8f2d1d8e07dc7b640b58a56000c2db800909f24c7429895d70b9e13c4a45803d000e01746ed80b5094e02e4a1286da816b14ac00185b7001213e498e85312bae173c278948b007a01746ed81d906aa0d0c08c9403016904667728eb703063bfa05cce371c5e391c7288e2b0c3a133c1168b6e816f19849d9934b0cf102d65b58d4f045a35e475f403d8012000c05b805d1de2110c7b1803d1e62575cac585b71bb60ef40ec86e70dca14ac29880b51d964cdc2eb8f771efe13c423b84cf1a7e41b496c948a816f002401e800300ba376c02b84091e620d541a1809b00de01cca0187ea816b08a49f181bd1efe173c7bb403d800610fc0ef4009807a000caeb85b7077a0174373853506ae14ac1a58351037e00246c68747263217446cc8d8100630c6c6d483010231002601e800700ba000c6ed82672bae16dc1de81d90dce1b9405b85d9266e4fc479a8f311dca3ce46b68dcd25c241ec01887ef0fe21fd414b87510f224dfc70282c9011a05a41d78175001239a47a18f2d016a15940cd8181036d02de01e8003016e0adc79840b7807a001c00195d70b76076402e93f1016e35b41158dcd1dca3afc01880b900be208c1498f3f0b9e3ce2115c0032bae01746ed82670b6e015c1de81d90dce14d41ab852b037e4c642e883bd04563adc769907b052e37e40b4816f02ea39747158ec709c61e02115c05f10463bfc1f78f94816f01740018ddb04ce575c79a8ef51d9e174402f83ef1f0900f61f980030b6e0ef437386e5007a4cdc05b844d27e201740018ddb081241b40ec8b52816f02dc0308003007a1b9c1de86e50b6e4cdc00381d900ba4fc4162822b1f0a35b46f0947b0bcd08ae162800303b2017423b822b279e2d9ca1284bb1c2a3c3c32b42c5800e01747b98f771ada1d2c6ec422b80c2001c3a58e490b363bf205bc3f30dce000c1de86e50b6e00f499b800700ba562c6ed834306a236746d0847708da1874204948b0e76113201ec03d1de2076400195d7007a36641f980070b7601746ed86e3016e173c7b98ecb1ada0f4405c828d0c9a18742049635291502de05b8241058902de0ec822b037a3dda01ec1d9016e00f46c28d811b4208b40de403d800e01740ec8061007a0b14a13808d006211846b683cb1de911866e281bd1bc10b16003805d1d9e3b4c6b6874b1b8102de00380032bae01740ec85cf058a018401e80b71d9e35b41e89488816f000c01e80612bae173c00381d9016e11844118efe88c30764230941a816f076402e83d11ada208c05b446183b2509a1e8c1d900620f42162c0032bae173c0ec8d811b5207de0368822800f000caeb85b700ba06fc2fb800708c207dc1628d8c83ef36146cc835506961d1c2e88d810cae3684157822d03ed0b1602e80031bb617dc1aa834305120764aeb800708c236642cc8d850b761b8437183f3091e3604162822d0b9e17846d487ed01a612aa247c00708c2017400185f70b6e0ef437386e5266e195c6d0847708db4fc45b3446180ba000c6ed85f706aa0d0c72541e583ca376a1fbc47908ee385a162cd8d1b0a36846c085e908ee0a4c402902c830708c49f140078bee001c162818287a337646e096371bcd0b1600195d7058a174432b42c580ba000c6ed835506860a24042844d03cb034c2044183800e021400181e5056e11340c141f9899e2dba0f2c007010a017400195d70b6e07640df8599030611343a385d106aa0d2c371803d055e2dec5b38b130c6607920c1c1d900ba2f9201ec08527e1001e001803d0bee01746ed85350a42001ca454041897a0bd201ec5f7000601746ed85350812001e06984708007000c01e805d02be02042ec8007010a0d2c1a89393253e113c2719524807b00f40018007008207640c18599058a3b8475d805f07a2208414681f91e310b16020803d03b2001c0018183171a4a543f788ed1d6e09149bd41839e223bc476580370b46116c0c19314807b001c0ec82c51e2a3dcc01b859d007a3b3c77a82958466170c275403d858a06fc37286e700060efc14a8f850ba216542da8f89000e3c5401b8f7303b2017413b803d1c26016c046937f0fea234433a4295858a3c540018f730b3a0ee400381d900ba1b8437181bf0c5e16f41fb8ecf0e8e16d47c482951eca00f432b935d16a62dec5bc87ef285e2d9c289863087ef0b1478a8f730b3a001c0ec805f10423bd2162c2c500060efc003804108da076402e86e5037e35b42d8829b08c252ec3a385d107ee11746ec8de11b8a37042ce8b8087ef06fc00185b10e8e001c0ec8f1107ee3b8475d805f10310b16001846d00ba0d541a581bf058a3c541fb85b10c5e1d1c770803d055e3aec1498b0a858b000c1df800708da076437281bf006e0b147b985b105361184a5d87471de216ec2e88ecb1eee0a4c05c42c5800e00dc042800300820b1422781d90b3a4c1c94a87ef007a123c9e98536891f167401e81d9091e1f64767448f807a000c00381d9037e1d1c2da8f8911a202dc3dc8bd8858b11b40ec805d1692) (q (ReplayFast.packedGroup 6 0xac00c83bd0786512c07581308b0f05bc85e42698cea23b41348811108216342c3802b00420e9435a8635056a1c1c0ac864b29b6180c463463590821c3c4604269902215741348377036d09a6408884111c2230c371858d0b0e15fc01580210032009c1d286b50cf24b5c168815904d2145436982f505e62ee49a486352279238640888f5074a238247ac02b00420ad40ac867911db2044470c84111852346a9881b69187250c1968928918314fc4de4811873e1c6c4008841035e21bc38d839f076e0dcc0158021056a0564457854d102122ce38d88b1873e2002338c6710ea122be1cf86b5063a0cf4456c71b23051a861bd86a09137150429d885c91171ddc3688eea90d310947f748638e1e2bea420c8630a822102431c7eb10c60dfc40b48638e2e1fac29e881701c25832420c53f0ea218ac43a48238a7e21d233ac17b0ce9208642c854d1329207e1d582b480bb017405d48198a7e14f44a4862b1265205e29f853d130120464958329123520161cf83b690030db41db47af873e1c7c1b783b68ea3150429e88548e77000c9a446a1819e4a0233ac6e3290111b630c9502830311b44d986a110d2060449e83330e4219d448887cb28951a863a889b325ca11b639d893d266a204439d893d08da2444400895f100a26dc3d786a0902326dc2a2899a900b0efc1de8e9303b2094c47082bb11ea080c196892690030efc1de951288db1cec23647fd85761fee12b829f81c60a7a3f5c3c1077a0344237473b83021cea3f4c0d11dcd19d61968333124e2444168869e8b4b186ca6841818b4a26dc1b98181122219d41db83990652249a2d2c6e90b491ee61b983b683031ee41b681810056006409986750b4a1a7c3ecc345076d1ee62a695db136d1ebe0818ee68f5303440c7475192220ccc0d7893c8e9b0ef41e184c48e870dfc0c7473b835e21a2354c36d29651a862a688688d3f1a2c1bc82f48cf30b441d294968ceb1c942d246738dc219c60bc92788cdf0e6418c45c983aa0bda0f4c1e90a3a1722330c84110f637ec431463583aa080c1324631874a4ea2315c3c1077a5372301c94306622452300c5510e26159a2ffc179059117e6069846e87970efc1de844509760efc015802112ca17840d8884f0a9a25a439385670a9e154c4ae888b02b2050c88d83cb224517a62a784f08bc31c742eec5510acd17264b4854d109d171e34d86de8b6b08e411091aa856f0adc8e045a78a9e13ca2b7d1c5229209cc81a453787364c8225dc4bb0ade14da25dc537082a109c25d45a58a9a26da2d0c5a52d0d15be1df83bd0ade47c421991ec8adf108420d91fa8a6f0ef429b856e8ae70404850456f877e0ef48f7921f085248422b4c26b209914de29b91f9082e48ca29bc41d0826480227cd4210f1d0ffe2e483fe89d758a42118439085e47c2270c6892b050f561b6948e84d3155413443cb8aa625ac4aa888b08f211dc9ab41e989c20efc1e083c303d20fbc2b2856108263d047a1853883d30efc1de81e907aa0f2a0f4c3bf077a07a21e5c3bf077a0f2cb3944e1877e0f041de83c309c259cc2b181e907aa14e2270c3bd0aca15847928f2324f112ee1df83bd23da10b490944ab88625052253c557036d123e2478fed08363fba247c427082a3fe2236c333127911861b6958887df15942b08f5d1ebe49e2134c3bf078609a21e8c56523fd0f2e2b1927887932644242897a85931b8c2a89278858b011479942b7a3ba1354881429b886e167401b931526660232115c5eb0bde0aca0fcc5790b0618aa0fbc301052607ea0f7c11f0236276a0efcb21023a274a046c05b086e02320ecd1b71fc106f6135803b08be073c982952e8273117409c41198cae0a1c5d940b784de0fba05ac4c52942131a056c489090e346a02ec23d046a473a020c59f047238b2004c0432881001e02b8003119e5432001c5310a561b94373805d03b2000c1de8ddb0b6e575c00380091e8e0104252948b1dd23d2c12180ad0bb24cdc2eb8f2920da3d6c27881f8815b02b427c81751b2102b676182431e521d0c9f188191eb6173c7a94041800e3d2c00380091e8e0174020942502e638ea020c0070006575c2dd81d91eae010405690f48083001c0ec80032bae0174ac582dd00123d1c7ab859b00823d4c3f793470cf219847ad85d50bae3ca476193dd1dd101062e885d30b9e3ca43a180b71eb500f635b84f08013001c7a58007007a3d5c2cd8008807b001c1e44009800e000caeb85bb00ba562c2db8ddb03b20d0c37086e306a219b417a8be1097a3ca4a45931d077636449f880610bc61fbc3f6930f07f600247a985d30b9e3b0c5868f5a801318bc836866f16f1001e001805d2b160d0c1a88009016a001c9c58040800f00f400195d70232175c05c8003016a0174ac586e106a2548c0038b690a9a2762003c0b500ba000cac5811903be1a4436f95d70b9e17540038ddb03b206f40f7829b0e5e1cb497f8485167e0cb459741ef87ae41b45a941df8232000c35c95d6837b3cd423b8f8483071cb42b34119816a000c02e92d92b1502e61218672816b00f4004805d0006376c13395d70b6e0ef40ec86e70dca14ac371853109f2522c98e80b5266e175c83684f102322dec5b38b6f0172060c319907a8233000c2db80b5007a1b9c1de86e5266e07bc00185b7001213e408c847708f6) (ReplayFast.packedGroup 6 0x118c7cf84fb09aa2f72034c01900d2000c7598f01046a1b941a186e306a23e040eb87dd1e860c8414786cf1c820bcc7af8f25083a07fc0258c3f12063b74a3f865d0d96573c9b6432180063acc17086cf1f390a3e00c8f8100d2075c3ee8f4300063acc780823506860d443678e4105e63d7c792841d009630fc481865d1b4e4db20ebcf8100d2000c7598f01046a0d0c1a583b706a23e7c36b938b1e4a075c147831d064239047a185d90f690c860018eb305ba0b7c72a8047097e4d52147d38b1e4a000c7598f01046a0d5437283430dc20c8472a8047097e0a3c16e869b026e16b40858f91050a3a14136830306662e6a147c003051e3aca190c0031d663c0411a82df051f39040fbd3931e85075e7cf80031d663c0411a834306960d4476e824d06360c04a078e5505e20b7c58b406980d23b749c9801903823dbc0018eb31e0208d41a1834b076e1b9c1aa86e50a5614c47a184af03ae07dc27885d7062e165436f85ad0b663e047c882851e4a09b47208b9d064a2e920fbc1d72b2a1b720ebcf6f02da3a12034cf6f00063acc0eb8e8500d23d0c257880e80d33a1403482ff06960d440f9831903ee17540f98f6f00063acc78082350dce3e0412686df021222944018f2483ef3a140f98f6f00063acc78082350a5614c47cf84f509a6093486241d783ae1eb436e41d79e023dbc0fb877f0f7a3d0c19081d71f2e12bc8ad828e895f106c7af446380064dcc583432183e63dbc295834b06a214c418d84f1113e05cc72a41d783e6075a0fbc0031d6608d40fb8f430b9a0c84147c1011c3d07de0018eb3046a1eb47cf85cb060207dc0fd84af1f2d07fe0018eb30b3e1b9437187dd1e8601b43c18f970b9e07fc14782fd2b9a3a1222dc34b06a21a7418d930a87df0dfca3884650df10f2e00c83a104b20b4435390b102fe0d4c33d802d2bea564a1e4c34d067e0bc21e1c0571bb6513c99f43c1847209ac4a643bf8e7a02ea0f7c0190182581a064c01901924bda05ec0bd0261077e0f781de877b00642d88338859300643ff809684d300549b840ad815a33e20f4c0190d7e3b8a0ddc489090a340a0c0c1810376411c22d903e8377117c23191f8830348d4826845d240500ae998926925e500863909178803300840d5818103460064134802b09fa148428a81bb01ea0f241d392a10a820fbc1e48859108e21ec42788350716121c2af87db0fca499c3a286612a520afca71883283770064015852109fa00840d58181034609a40dd88590ea2213c41584872bd906ee01081ab0a820602015c021034600641de83c30c061312013c0f5074e4a82010c021118e008400c83ef036e0f2c16481e88043008400c851507de0f2c0db84bb0042009c47a892e804f00643a6812d0796060425d84cb06662412010c0270032008428f818080430fbc2ae8020804f0fbc1e58181004306dc2ad86730fd5006600c889b030100662c983c90b1a15fc1e083bd079606c42b28561003249e43708821004203fc32c884108de18b2010c3c9037500660158019036204cc2c983bf00420ef4013876f0bfe21644108989023a18aca068deb1c6a38c471c80dd0c0a36ca164c3c90b520b222c9c02b0032164c1e581b10aca1584099892710de04744cf49279caa394c93c4817874e49c22c9c1810a76267a270c5510e09132e2c9802b004200641de83c3004e226c29084cb098a138409887eb8fd6205a44dd60f0fd6226a270c52109c11d861cb8d870a0a1d8248dc39928c1245684795d923d124461cd928891db033c14148c1872e361a45ed14f04763fa245cd2c5046a088ca46483986e656aa411c39f0e0d1d4642c887b266220e21f7c1b5030206bc1f781b503021d44b2c81af104521d6139826b23a11d460d781b50ea2060242ec26d1dd920660018e9d1d2212a475647b1800602ec1368ee88ce30d5446043f7883a10dc7f641bb83760fdc7a9847d1c1106ee1e483bf1e7206ec79445ff87920efc45e88b90f623d421e4c5ff030206c41e488190bfe0604315885d0ce215342a389a290bb0f2440c85ff030218ac1e588750a8a07a442e4855846e088411c8fdc903323b442a854d10322602476c5490a96206443a484181fe008404b927906860d540018282903317fc0c083cb0ac20f240108019004e1b84a06927901ba025a338c1e9079517fe2ff8671102d1e7e07a81528ce317fc1e488190ce223b42ff862f2c1e0e2c37f882b0f3e157c27e84e090331d440d788188ce317fc33881a30ea119c62ff8671108225bc24489549083121424389508ce317fc1e488410aba0efc1de853d0a7619c44b9855b0a26111247ac51b1e3d23b61e488410bfe14f44c248e186da460a44bc26d2065208e2a088228ceb3fdc4708ffe8c6b037c9ab45ff8a820f2431587eb10450f261e083bd0bfe06041e4846f01a20fbe2a0886e879317fc0c083c907dd17fea2985ff0cea18d44374675a9de588416446358c6a514c33a897b112e259428f85ff077a267ca25811d078e38c41644897912e17fc01580210a3a145ca25899f02b226ac08e81431c420b2233ac67528a5238620b9018918f17fc13448c3819e063a1f7d45304d20fbc31a48c180060a12408c37929811f863f0968a8ce319c43708816900b1c541b988048c97142408e90e484d309a40c046358796060413494528c07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c427a86db28e20bc40e98301162e2cdc59a850300bd074e7b684331eb50486037872f00d101be0078003017209340908b5300960d2c1a8806f0632000c12680b90a5614c40e9828f2cde13ca147c351009607fc1a583190dce1b9437086e30d9615e41f686290a6a4fca0e9c6db0a6214ac27a81ff00061b9c1a186e106a251c4aad82f127fe074c257828f053a45ea0e9c6e315ea2c0c57f8af30d4600d2090c069001e01bc001824d01720484366877d015f1b8c5ab834b06a20c64596852b0a6213d40578b4e82430d2c1a8800f00de0c64001824d01720d0c370853105e6130c0908b2d190e3b5c17f8e7e82431df4007406f8006093405c834306a214c480982f100de131409081b916362c8483b87ad03a50486809853100de1314001835106860bc41aa85350dca14ac370869b0b5a0a149be8045027211cc95e8af315fa2be457b89d1078e048471941d788b610cc0eb445b85c23daa171c2e11e75074e1a8834b0636000c1a182f310320b8c22d84a91dae074c7cc445b86a20d2c18d8ec703a63db2171c35106960c6c75d8f2103a7088c0e941d785c23d5a0e5cd7d02ea3a720dec0031d1a0b8477d41b9800606e475682e31c4d06e6170931e8273000c0eb8e8d1b8a09cc77a41078a8e342202fce3f05be3a7201ac0031d5e0b7c728400f80d2000c1a18351006a04e400782f10206000c7508ef106aa14d41a1852b0dc214c46ec8283257a09ac5cc854d13c9003e09c80350006017c12680732b5a3a8477882350032011c0018ea103720d5429a81010206383c0558dd91e9606f404f802d007609ac7b981070216072c73a876d0ee2018c3a9800f2a5e0ee422c922d1e2104e601a800300be0934ad68ea11de208d417085a91ef63c4409c81010206383c6ec8f4b099606f43a385ad1ee504e60018ea10206376409c8f4a80bf00d40018ea11de208d42c98f1100be116c58d82e105be3dec7218047202639d404d80730b463b2a22dc5931e22017c01a800306860d4417982f1008e026c039845a8b27000c7508ef1046a0d0c1a885a92cae164a2d4c0031d420b8416f8f7b28e2390a02fc05f078a132a02fc03500063a8403a85a900be0b7ca078e428b5301d4001834306a2503c178405f806a000c7508ef1046a164c9c9805f0fba1b347b18f110a623dec26184a91641017e765834b06a23dfc18d81d2806b000c7508ef1046a0d0c1a88d9904aa00d42e582f31ef60b84a328b1b0eda193c02f859327261f822c9cef100063a840ff8af304da09ac2c9405f9b32000c75082351d96017c9a18f7f0b5212d222dc0031d423bc411a8ecb08b61b347bf45cb9b321b4c74145a98f5a202a2d1c04700063a8400e8075026e3cc425f8f63082a203a2c9cdd90eaa3dca2c6c003047208b4744457f80e60d541a58d728aef000c746456b8006167c2cd8eac89cb54ac21b84391e8d132e95f8774896b0d6c25a44bb80e615e410c44af9de23ba420e8ee488c737646e8841d1b990f4e11c82211d950c867078e09083a381214ec28f04da1d3c7b2424f9d8610cc763409d80060272019c1ff00061b9c37080330b5e1d54314865300c2027605d8ea11afa3a546de8ea9048a1d2a030c26b1bb235bc7018dcc8067000c147829d00663a947b98e031e6900ce00c829d03ae0144001826d1d423a5421b82450b3238b42e0806129221fb4724905b0066027423c8e271bea0284190824f1d1222ac753901b1cb10c8637386e30ba60aac328429d800635f41368d9c851f1ec47a741d780060a3c0eb8ea4851f09b41358ddc83ff000c1aa834305061d5433841f78b46010c136951683af09bc6de410995022d5c584802b1695039669f8c0d0c66358a04ec0031d5209b47c2406f80964df2034c0691b5a3e04037809d1e861eb4072409d80063acc2cf823b006a10949b081750fde3dbc96181d680df000c7598f810b3e027403780691b5a08ec7cf85bf02124e4c7a1842526c205a40b787ed1d0a3954987810b28ae370a084cf9f0dae3e040018eb300d236b411d8edd04a215dc22d877908624b0c7928e9728e2395204ec09d03ee3e040348dad021203920ebc32103a104262e080031d66167c0348dad084a01bc11d803526c205d40b787ef0fda3dbc72a92c3261e042ca3281d11b863e7416e84cd097e056429281a70019027617e80031d6601a46d6823b006a0d2c1a88edd06360c643d681d680df000c75980691b5a08ec01a834b06a201bc17e809d02123b7418c807f03af3d0c8a58779258605d47b783212b023e02084c06f00063acc0348dad047600d4295834b0dc601e4104808100fa083c0d08f431f0210942e08b5716122a040159324813b0d2c1a8831b00fa0c72037c0691b5a01bc03e80e480df006402c801f0dce14d41ab852b1dba01bc7cf81d71e8601fc04e93191d0a3dbc36f85b305fe3e040848f2483af3b742e6806f1f3e000c75980691b5a08ec01a86e50dc605d47b786cf1f3a51943b6864f0ad60f4c742807709ca387c365829d0b9e3e5a037cedd00b2000c75980691b5a08ec01a93430ef21dfc96187bd28ca3e740eb807700fe387c7a1806f22e63d7a0ebc0691b5a03960b48e8480df36b489c80e527623dba034c0031d660d54295834b06a214c4780823500d201bc039807500e2387c1568edd1e863a1418c829105fe) (ReplayFast.packedGroup 6 0x17e001805f0176382c6e8405f800614d4295853100be4f546de9153020237d202fc59f1c16373402f8db880c3167c02fc06b1c9101660198058808701649c98043043e0404001805f00c23ce4754859f02064d846f0806f8fde4b0c7c140618006179c3f7806125863a547c1829880c3000c3f787ed25864c3c8ad8df51f06040c6d8405f80063a3477b8ee51bfa167c7899360808701cc10c937d289201141aa834300060a0c29a86e108de164409c8118806b01a4000856500060d441a1800100d21b4c17986d1008600cc9c986e706aa14ac3708531006a1cbc08181010506132c190805f037206a403081390b5e18a2030cb7f171e038c545403580060d441a1800100d21b4c17986d1272614ac29880350372017c2654035808601cc0198069001e00049c9834b06a2132c01a821f2892002201ad3930dc21b8c39886d30da2132c02584af0ad6000c081810108c6016432b8035295a177c28a87ef000a4b0c13581cc80b31b9c37187e28087003c9c9835a80670064021800100d21b4c368939300061b9c372834b06a2016499b8277006615fc18e80e9289249d2019c00100d2000c1a883430da60bcc00793f100660d6c58d4033a7e21b4c0de803301d1017e25e92d50a4a042c27d403380060d541a18653050a16e41ad803315ed016600080690aca010c001835106861b4c179800f27260d541a586e1056604049f880ff06b60a0c1478af7037a018404e404380060d541a5825528f2006437286e70382081c2ca820300d24154021865301d1010e0018255000201a436983430dc616e473d92850e5a012c001835106860bcc00085350a561b84298810308e204e41f584bd03724af45288b98807f012c1f540358b7e16f47ca40018002003c001823d04863a32004d163063a0852000c05f272600640218009015e017c0e0800f00061b9c29a86e50a5614c400093d50b8200d401f806f0bae1654401859703724d8402a87ed261e1d5c1fe8e5900b2019c9a78317021637d47be92a680df000c36d947102e6389a01fc05f008600042988535000614ac9ea8035001202bc1a18351007e1a742788c3b23b61b6a01fc01900be010c00085310a6a000c29593d5006a003c2e083bb001202bc0e081f30dce1b941a186e10dc60d4475785d70b2a200c2cb85af05e64d8475289011882310c61d87ed09e61aec09e934f183639ec1c88b8b061617ec1678734806b000c26684cf09a23abcaca8e5880030064007805f001202bc0e080030dce1b941a1852b0dc60d44298859f000216cca38859505e216ec2eb85e309e21fbc96180351636310c61d81d1041600fc60d86a31ca100d600c800f0b3e017c05786e50dce070400480010b6616542dd85e30fe61f5c370800306a20d0ca3882f10d361294298852b0bae13c4021803500de133c685853f0a1d01be16f8e368003006402f800903821b9c37280010b5e16542eb86da8003003c2cf805f008602bc0378f351f1217049b082e10fde1fb4961930f0db607443ab80011cf20ff4266959480df000c1a8834305e6003c2cf805f00860024057806f05c606e42e0936100aa1fbc3f692c3261e073c3ab80bc8243042c9d540bd803207041708de31cfe01f408580bd005901be001835106860bcc05786db0d3a01bc3388b8a80df1b8c0578c4300d209b461f872f18520e2c92e94b880870024057800f000614d429585311d3a167c11e81cb1e5a4d843f792c31d2e38fca388f6b08b651940e6803b1b161d540374009815e017c00780431e1a4e4c0018e9d047a167c37286e11e5a39049b082dd08b61fbc94a92c300121ecc252869b0b5a01be42e8f64808702bc02f800f00d2072c0e9859f00863c1411e93610fde4b0c0ba8d891dc23e0c1e640438b3e08f4828812103ae22dc79d81f70086167c37286e1252a4b0c00487b303a2129416e869b0b5a01bc79a41d78b3e1b9429586e10a6236346d28e4126c20b743f79295258600246fb87b3094a1a6c2d686cd1b3a13c46d485fd099e342a090c23d20a2167c0908f3b03ae07de3f782710d9a3cfa0ebd3851c6e07dc0b68e68824308f49c290510b3e1b9437085c11c824d8416e87ef0fda4a5498780090eae12940eb81fb1c9e1b3434d85ad024107ee0fb8e6c83af167c9b087ef0fda4c3ca09818503ae36e46da81f78216011c3ac41d781fa37c431b8dec83a700640e080030a6a14ac2988e9127aa16742e080bb1d1a090c7169413095a1fb46de8e27261e01343ab81851cb237d4050901a83974e4c02f41219c8e38bc72885bf03ed02be007805f015e4e4c6868f2c815f108421993931e5101be1368ee480bf003c02f84e5001e000c02f825101720d0c1a8806f05e62c6c05782e1039502be7388da480df003c05c800300be0944034834b06a21b3418d8b2d015e1cbc03740af801e000c02f825101722d4a037c32d1679017e001800f049a02e41a183510242017c038901305e2026c025877d00de2cf202fc1210006003c12680b900d20d0c1a8805f015e2cf436682f300df0ccc58d405f80de01a4090872d06960d4418c8003001e093405c806906861b843be824f03fe170c02f86cd05e615ac2ef87ed0c9e074c0fd81d7051f2ca429f8b2483f7000c17f8e5883a7000c1a8834305e62c5c57a8b2b03f60aec0de405f8efa000c1a1852b06a2)) (q (ReplayFast.packedGroup 6 0xb040ab81c1037e0be416f8e5705fe3a1a17cce2905fe3882170c029003e05ec1608157002e05e41788131069206fc41f88fd02363894710833305c205b44908e4d1c7a1b4c1db42c1869205ec0e0801f0052071416042f1802e00a40e281bf05e60bc4348813285cf1544a6a42c18632093eaef831a83ef181c0fb870b0a524a5c19f85f483ef0cec94b41e383f64b720ecc6410e19074610192d6839b05f40bf802d0ede53ea03cc35107360db41db828d04ce09640e6807902f614cc1a7852d02f20d4c17882f5037e07540e883cb28da0b043668d83036a034c07f82ad00fa13ec177964f16b62b845b284831cbe41ec739407980f2034c1a8839b06da4a0c12c82e724c2078c79380792162013c0fb8109049e18bc0ec86a703520be42758485159e34d49a98c9689d7352c64f935315b10be612c835100f20e6c1b692832162073408180ff00d20ab403e82ef85de3f140b790ba85df05940b48fb685cf01e41cd825906da3c9c0e6828105ee16b407f81e58566073c15641d987360db41db872504b20b9c93081e300f20d441cd90b106da4a0c0ec80d3020601a416084492c6a519a0ecc25905ce498403c8351073649cc5f881e500f203fc1cd825906a21a9c93982e717e206d4156953900e602040d782ef03b256e45ba42ef9a1e153452441d9ac7a076412194e71ffa104c7f942e780f2034c0e6807905020bdc2d682e70736189c07f822a85cf01e41cd825906da3c9c1a892831d1e042407f882680f30d44353839b24e609641b6927b0506078403c833901de54e203cc36d04b20e6c793807901e616fa03cc82700f224420e6c25906a20db41cd81cd1f260d4c1ac41cd81a60732160c07b01020ab20e6c39b04b20734930836d06a20b9c1ac81d128da075417792c70a6658b41e5804d2162062407f81b5055a04cc27584c302be0db4ac4852105f20b046e389591b1d13ae0af8daf089a10220e6c04d06a20e6c858825903ee0db42fb85eb005e3c9c0e685af01fe18aa247c4eb091e58aa160cb550a7e2d420e6c25907360db430180ff055a15e42cb83510bee00bc353804d216207dc1db86530502099c16e828d039a040c74941cd875e4e240af84490c6e1984160878f258607341df8b528cc307645a946379faa22f411e82471f9d180e1cd83510bee00bc12c836d1e4e013485881f70bd6016407f853686a30db41a8800305e61a44301462d849a22e444e462b80b20ab2301c39b06da0edc0da81af0c060d4400182f30dce0d5437095890da61b343158671079e0a0a315c35100060bc417986e706aa1b84aad862b027219ec9da810301fe04cca308255003a54e2315c00108221b84146862b0c5a15345e48509178118b60018eed1d3a3d8c11a907a8c5727bc29d89f28c070d4400191408bff0b44a5e45fd84924e222fdc2612b61167e0d78c810bf617f46518ee70b3d17f60d8853b1959084e10982b08bf706c4656853d01a2325a2f3d26d25e5178e09e862f0fa51736011801d0721172e36186bd0069035e1bf812b01ad16fe12c82ad25020ef414145bd8aaa1c122d4c54f0acd168e34886d88b3f0ccc61245958aa21c24020870a8b27050ca8d457f84f609fc1ac456b86060bfc8cb4535a2120c0487c448b883a122c99393808a630de434595748233160c16885850af20462281cddb2c0a11d2272c37d2b8a1bcc94b860f006901062e792970bd60102265c6b51b4512be03d92ba895b17ac2e88034895311d46e980ba88e71cb432d446380a23c3c1f8845b8b661be21e6c5ed078f029422b40198032406a1c8c0192c110d6e00c8f1a86970064342433980323caa190c0191ea90c2e00c8fd085c70064ac342cf803254fa14ec0192b9d039e00c80e685330064aa4428f80323b8a142c0191ef9093e00c8ede842b006479741ff803225820fdc0190d8907de00c8bbc83af006452041d38032369a0e8c0190ffd073e00c83388397006446641bd8032254a09ac0192975046600c8eaa8213006473b40e980323a7a05fc01929ed02f600c95008173006434a40af8032496204ec0192a0901be00c92a280d3006405f406180321e0202fc0192689016600c9336808700643414041803204d201ac0190b2900b600c802c80674ae42c18456806315543598704801f003c85484792441003e23b847b2131002603a92ce8003000400486d100d1002601a8033001e002402081010b8602e4001835b206200c421b80bb1eb6167c6f24031800609341a8834b0061010676184370202360201ac00f001202e4000806900060d541a583510da21b4c18d824d055a0104021800306a20d0c1798035162e0ccc595404380060d441a182f30dc23a2476b82e10aca0a3a020c35506960ab4001824d06a20d0c179831b01721cbc59c80411d123b5c1708b268083000c1a8834305e600d600183011dfe3abc7cc8e1b05c20a4458240338012000c126800f001202e400080690066003c00480b90dc214fc5aa40338aca2d42004c00f0006010412a8033001240742e980350dc64fc45ab8b0927262d2c3198f391d52380c6d040098006010412a93f1006a00cc295834b0dc60d44004807903420422020c073006a00cc007800127260d2c1a880430012087c02c8103000601047468ef71dca3ba40308e608083000c02f8f391d5237847a9806f0081) (q (ReplayFast.packedGroup 6 0x7041d887a124d6499c31388a1005622d2170c2e7037e21f41c481c106560ec43d0926b0e1e0b848cc88a524b60c2476291eb0d6622ea195c0170576228419588c4837f070c0df835d06be2274315883085c30e9417042e785ce06c41d988be85cf0e7417388a68bcf179c96942e18f1a1ad49a082e08077027c01d473f8a9e14640c1473da4d6499cab994ab1b7d144624b851109e91cd6171806f297d0ce632d85eb0cb9078639186f081f3078419c40f781f203dc01682cf1b6d1c4e129804904991c2e189830d06b11c1616b94d28b43168413687c48db31abc16c831c830f14a429392f9030e557a362c6890e421b52361c68925c51afe1bf86f88d7b09f413c830e8d4f0054008815c8d3701249f2435382fa01a41a94695ab1611d2316c3a10dca1b8c95086e704b20ab402c862d0c2e4a12342c0cf1dcd165e1d985972c9e58fc1bf92f10b2e14f41d9964f2c7e2d7430d8333065a2c74a4f82d1165d165e29d859707661a1430c8b6a8d0b165c29d854113b60ecc1bf92970e422daa341c875206d19ce06d8ebd0c4a49f4a1282868ce31864b3e4597875e165a2bfc3a52a8d0d46001857e83771c9c1a840ad837602b22ccc59927c112ae21484aa8cc30d14ac84327864e59da324c003100d07de38881f683b30ea40ec45cd802a1732090c39925ad01360268120830b10740c24215868e0852265c59f145511a638c84ca879b11a41e6462d868619c2301c6111db117761bd95e085330e8414c45cbabae526210ac355042907fe38b81fe8b2f0ecca1d837f2cb60ccc593812d0f5116562aa85cb0e11163e243855e8b130b6433545378e1e03821e7c71122f10f2e1cf871b05690ece29f853b16da58cc2a089e301a206bc7738b4706662ca2178c2591da10b860e095e485831c4c2ca402986fa18949e6402586fa177200fc0d3241d005e160858f0b1207040e181c5037e005c00f836f2c5a0a0c2fb802f05e2009430d80290c920e641d982e101fe0dc61b890b3052246d2170c36f038606fc473862b05c100961b781c3037e0a0c067802485e3070c0e286e3073e0d62012c02510e2070c0df836f0506034c2a5897c804b070c0df836f05061534069862c803f0b0400f962d06fa0dec17382f12c59007e00b82c1038606fc1e5802506760a0c00f810311ee0af4afd88c4804b17dc01781c3038a00a400f802480531b84ae14025837e070c31583cf06ea0ccc301401f838606fc30d862b003e00942a688f8804b186c0df81c30c560af4014861b00490f2e16083cb0a6e25142a680cf108514de30d893e87970b040e181bf05060bc61be837b128a1534421401785e20b040e081c3037e005c1b786610a6d005e0df81c30c56165c42183cb002e06da178c2c1037e070c31595ad066e0ccc17888a28cdf0ea41ac466181fe0a0a315c37b11d916060e081c3055e0ab43178634879f163c2c081c3037e0a0c1e7962c807700ec6d593088bbb186cb16432b8382070c2ee4327864e23fc19588fc802f530c00b431982f61b8418c460385ce23fa2eec3a90c05103638c85dc85cf009419b8029ab5a2322012c54d003f21c4435801f0a7e219200fc5890382007c0148025002e1cb40d5882d0c5621dc318855105ce20fc0ab8567106e050428c852310be212c206885701f6038c1fa905e8c5706ac41680170c5620dc01588568c5b1524428462b83820cb441f83a128890bc61ba82f08c4f55bcab094ce8c07190415745f58a9e14442b345978382070c1d385328ad71e84a94424f849e0e6419d8597035e0b8229ac56b0a69165e12783990b2e56b44524597838216360df88b889d741fc846830920b90f4e0e482b922ad0dc63178915052e0a4c842424fab5a093c1b886e1073b23240d7839c86e307040df83711de23a341138eb686e307040df858d07a63a82127c1c3038a093c1b98359005e17dcb2e424f849e0b060e081bf0c59093e12782c10386007c0e2873f06b10b061da824f09d6040c0df82c1112e40f4160c1bf04e609bc8ab424f85820db4afd824f06e10b061db81c3038a0ed4160835889d700bc27592828a6703d415644eb86da13ac127c3350352093c19788fc89d756b41b8c8c906e20e762a6883086330e741b99282849f070400f8029038a0e6412781c1038a19ba16fd55f03124be200bc1b1036a0c640da801705be0ccc1e5c54d12890b7e16f8017802e06c40da854706330f2c41d42ff85fe0c6486b842b219d0c6620c841f21a10bfe7da8fb308263eda00bc0170a3e14cc484401783620c6400b802902620bfc27585470a6706d4199893489d713ac18c42ff8e460bfa275c1b507970ccc42142ff8d120bfa1a8c5670c3252c2193c3270662248218cc1b110760c642a389088633005c01494e502620c621a7c689297d0c6639186890a3e0bfeb3384c685f31554ad342e180520bc400f82e102ae06a4194832d11fd0b86014801705e204c416081c10386071417082f906b20e0c194832d11fe0e6c1ce839f11ca220c48e814125ea42d43b48301105642dc149870085f338ac17f8e2285c30ca4178883b065a047447f89092bb60b7e2a689168583070400b801f005205ec0bc82f102620b040ab82e105be220c41d81411cb63884180816f02e604747408d771cde24243ee85211cce39ac739841d12050b7e014801f02f6) (ReplayFast.packedGroup 6 0x21b2160c3bb09ae1f543b5874d0a7e0b0442d88452bb621ca160c2c1035e24da160c2c1035e1d42160c1af128e06ee1bf8536832b0134433804d032a01343a680ea835b0dfc231874300aa22a41f885af0d7d060e0c1804d035a14ec43341ad8a7601340cac1a31125060e026874d0a76219c075c1af127501360da80eb037601342a38844809b03ac0c181bb1272013449684ff034e22241b3854512960b044a340eb837606d40d68183037606d449c80eb1296013449685070d361f543b592f508d2248a075c75d030606ec02683bb01d624b449c8845034e22241cb81430a0e1e3c6c340eb8eba03ac1cb87350eba060c0268143032a1d943a0869b03661ec239ac75d03061cd23aec1b5037624dc0dd875d0a9624c23aec1bb0a9a251cb2d8940830714640dd81b50a9e060c4a04757a99e11ecab7474f88a200d23a2c845035220ba288c54f0a2116a61689368837706c42d481ab03761d1444688530e9a151c2a6897512e225fc39185f48e8b06ec0d887450eae1d7439f874e8ebb1d344cb85470ee91d5e3a281bb03621d5c39f85f50e4621b42a689ba8eaf1d343ba854d135a596c4d44745837606ac0d8882f0ee222443ae87450a9a1d5a3b8c1ab0e7e22520ddc1b103761cfc3b8854d10d91dc627e81b10376153c2b387230e7e26ea0ddc4fd0b5201343b887b10a9a1ecc0dd877f12c506ee39686192cb6568c0dd96532cc11ece4d6850712cd1ec6430850710991e3e09d84d68f0719643c0c67d02111dfe28389a88ee3253c28389748ea71c8c57d4727880e4aec2bc801107d916a63b887230ea61dc439385a88ea71d4c3b887cb0666244a3b8c54b0a921dc23bec5d521e51d4e2a1854b0ea51dd63a688608edf0e1c1c488808ebb06ac3a688948eaf26b43a688988e9f21b42a3899c8e9b1a6c09d964689b70ccc48f404d8356136c0268899009a06c42a6882e89b706ac26d804d29860ccc4424745acb6151c447468d85a24c4226dc1b5009a06b60d5888881d706b40d9882e809b136c075804d0a4618043a644db809a148c300838901d6013429184db1b0e26bc2a7867f8e46159a26dc0eb036221e41af804d0a461d8c3af8547134a1c8c2b381870a96260a075c04d0e4603aa1b3c39706cd03ae29185670a9e0e5c0d880eb0a8e21841b3cd870a021dd2075c523009a159c2a7852901d60e5c1b3875d24d619fc6c387451de618644d443678a4606c40da804d0ace153c29480eb072e1a343b2874109b61d141b38ef30c3221b226dc3bb12ea25c40a184db12f21a7436243678a4601342b381b515f61d140c3835f06ce234a3a2c04d133a186432e468d8cfe361c57d893910c223744cb835d030d19fe6c3897481d7013407585a9836a06c4408854b108a0b7e199883c81d71c8c026c77d0ede148c02680eb0ace149c29485510a9a152443c82df130503ae2b385510a8a2692026c5a9009a050c3be854d0e8901363b785230efa15342a485450ace149c294804d0efe03ac429874f10da3bcc346867f0616196a075c76f0a4655cc3b287410b521df42a685490ace149c294877f0f0203ac0d982df0ead1e0643082df12e903ae1dd86a309b501363b783bb22361dbc291877d0ace14a429385490a9a16a40c8815b0efe1e0442983d72abe4be4075804c8f031dbc3bf82fd0efa15240d983b9077647dc1eb875792620ccc3ab89068eff1df42a2854d0ea516a63b785230b511df63b785230efa16a44d6477d8efa27042a8876f0a46159a3bec1430fa618bc23989ba8edf1dbc39689ba8eeb1d943a0869a8ee306c4439476f8a9a06c4396886c8edb026422a4759933a04b448947579b963ac449247538362216a3a8d573032a0e244a5474f90a6550442d474d836a252a3a5c0991d250b0634d87d50ed60dfc16083831b0d1d1e3ea876b11811d160d888608e6b06cc430469b8776050c26b468386da4cea333c5d5001116d62da93f8845f406411791b08833199c90684192455199e218842523ed18ae30d8711298d16560ea93728b1b183401a4581a0921a0a27dc0d106fe1864a7a8671296211c4a76852f29d210f427d453184be02aa272c1731f6112b607a82b0873b1c6c411435386a6046c08f8a4486a7284408e8c38869719ac837852f08e2522a195c2490d35005e00b873481ef005c07b4327802e0d4a18cc0170b29078e00b81e28617005c2564041802e0102184c01709c90b0600b82c08233005c08c40c9802e03220f7c01703dd07a600b81e88033005c00c42e7802e0d2a171c01727e90b8600b8666859f005c185429d802e0b8a14cc017059d0a3e00b829c81cf005c0734285802e0a62127c017051d07fe00b828483f7005c0ff41d7802e07ea0e9c01703ad071600b81d2826b005c09a4109802e0422074c01701d1070e00b896c817f005c05f40bd802e02f205cc017017102be00b80ae813b005c04e406f802e01ba034c01700d1018600b80608383005c4014043802e010a01ac017006900b600b802c837f0d440f640178382163400b41a58c661fea012c54f253d005ead682e7004a229c00b81c30dc20ccc45183791d920cb44524025802e0c64464854d034a20c200bc2e7002e229c12780251189005e173887d038a0ebc17088cb037e005c15d8267114223142c083a1064e1c8429841bf90fa0b8446581bf0712)))) (q (q (ReplayFast.packedGroup 6 0xc7a2cac1d50b2a093420784f09063096c055482f80e201d4a1546c18d8200d2279d34f09e520b620180828e0b053438245b58b6a45348c9822723ad209e36f8823888a1134025964a844702ec11e822323511396865817509c920862bc9136903f05f4960481983aa3e1c93d44f7881e4d4427b48138cb60ce432845c7a706171a0b1d0dd2002058c88e480f851216c4141480ba9f21dfa0aac20f02aa5002403c53f0a7a2ff23ffc439085a3fba34fc68b0ffe1a7a401c445009611323ffd57925f91fce02c828a8fd7097495747e5892e13c403f9390869f1454a1684972ae20d3c307840100790e161c58385156d1f8e2aa870f29990d3e28a849706fa1a241a792f124fa49123f0c53f0a8228f22dec515092e155435982f90e2e16f493b84f08fbf150429d8a3481b30f8c06c84748fbb1c8457d47d5a8fa0a1a3e2c717103d1f0e387881e8f83012c9b647b582fa54b23b5c49d0efd031e3b580c7005919be37182590cdd1ece9c991a68f6305540a6802c8eff188c30880348ed71dac01646b188a601ba117c6b1045d1dd6345927c8ee31b3417a476f80064ee233ad4e7095621a48f64033806614e220cc4190ce91dae02f93da8cd7127433540d58046127c92740c3818603523acc53b0eb11d7629d853d15951d6629e8d268ea319047b344478806111a3a6c1d524f60a1c3768f86826f007400881368e8b074c31e839c81c30df4070443b88760ab239bc1d32c851cd629d853d1a3d035606a802c8777126c1dd46218226547a307c6210c1e00d2383c68b1d4519566e7864107521c5c32a87070d5604d2384c3a129951b162eb86ca8d63091c7ef46ad8dca4b6a005c00b0e6d1aa612d82988d4b148c36f457586de07da2b8c11b023a316a284c5230819036e30e80db296113ee290844e89b7150453744bf9236591409044818d62138223fc5950db910ee088843a88c70e2c1ae93310576497a21dc07d02b90f3e1c482bb2c2a4bca1ddc1252abd07de3979182809b07dc01a400b809a150400543b98d22550a1b3c6910d510c0614e86d68583074c384428f8d8a184c30380eb8d6e1ab401a404d809a0a3c02682c101d626d216fc25f05310b0602682c112ee596c4d842c18a96002a147c9990a8e002a0fbc49d1ef104b631c81f681d71534005c04d001603ac4cc812d0a8a26d2096c04d0016120443340f186f6230a075c00b009a03c44da82c1009a002c43380eb0f520ddc1e740eb809a002c433812d01d502fe2ab80bf034104b6026800b10ce04b418040f1809a002c43386c31361031636e828f0cb9002e1b380c50a7e002c07880c500161434284850512ae265c4ce83b9077611b439080bd035a10048fb40f18a122682062c53f0016031428295db0d8626a4a8c80f083070f5cb35846e81e3244c1998940818b031428289ac818b546448c81af0666251a005c2df0a7e0b7c25f8183001626b41bf853d12ea14ec0d787a9132e24e409683331219002e25f81af05be12fc0058947018a14f44bf40c58a762684062812d06662462062c3b9077641c44b38993090e157c3ed87df0f861f0423f843b01be021406881048017002c16f84bf01e2136c2b880c50a76118c236899c88c70dfc1dc846329ea550c4c7848712c5031606284a5032a157c3ed926b24ce52e434e833303462214ab98759027a13ea062c55f0a760e2c199890b0fb6499c37f862f0f860eec4c380c508fe4cc44ce80df11e218642fd821305cd03163ed87c324ce0eec4c3833308fe4cc448580df11e2031416745718a7a14ec4b881950666241a26dc2df09b614f449844db81e20b7c25f894106fe53d429d8937098219c2078c4bf06fe1ea416f834f01e10b7e25f82df090301344d8804d25ca0f3e487833301d50b7e02689b5035e013449d804d0a8a0b7c4cc804d01a23b9c1804195892e065434b9571025a3b9c3aa84c880871c44a6394e10c0e1a6c0214195892e1a5c0968513098d002e25f8183009a002c0ca83cf090214fc4d383cb127512064d683cb128d0f3e1e789ad13761acc2aa83bb0e2e53540188d75132623ec3b7862f1132038c24092b3032d0f3e026853f134e0b7c02681a3112615544d8871729aa0ad4018898d11e60cec1a3862f28061ff446f43018666243a0cac183097e002c4e0804d0a7e26e2005c00b0e1e0c044d78195134a546426d4195809a14ec4dc400b832a531c00589830c3226fa005c37f032a002c4ba83cf1351002ea7094c706fe038440886e102f2002c2aa81ad1e1e23543a1849f25a90c06392870f1295065639a81950e1e26fa0cac45906fe03840ca400b8cfa16b42ba83b9001615c41dd86b300620c2c0e591f5233647c4352881328b60c0411893e88e6b116436181948d3718f401844bf809a219c1b3c53f10e614ec1b3885a85bf013429f82c18a9225da0cac04d01e226642a1897681e314ec29e897081db03c4076802c83070b040a184bf0e8a12fc0c1885b032a21b416f853f10e50b7e39087cb05bd12fe0d18183058206bc0a28143111e222444383331b962212231c4bf098259f437692068583060c0ca846305821a6c0d181af11111a6e0ca853f0306118c34d89a10666242c972899c8d37065429f818308c60b0434d81a311311a6e0ca818308c60b0436181a31129118e42d853f10e60d9e29e88532cb6) (q (ReplayFast.packedGroup 6 0x1a8c6488333017a589a44bc53d0a7e57bc17c889703462b42438cdfb028a21c244bc0430a7a34ac2828143072e1bdc3518c991b96313c19981af19950be629e82f90a822954b0888750666284a44ac32d19250be629e82f89127097c01642f98a820be45184891a6ce18c434d867889b3051435184d8911f196c32e83390c2603a436b867d0396565a446c0e90dad1aa61ba817b07460b44a59957905e645148a182e901d21aa2444c7691056552a443cbc50f86303a442c55901ea19040ec88e90562538c3fb43ab875610ec47448838c7a00d2440c6170cb9195638b86410caa44fc578487d85a2549a2b8c5711432047c531418f859e063a43dc20b25ad21e61b788ac84b7097c42f4209819e075493d83c904b60b3c0478209296921de1a6833f05e921d639087ca8d531aa45d742df865a326a07bc2030e2603dc6bd82df2b3521ce22f8fa290e31a8ca5b4851835e33c23dcc20f011e092a394c091020912267938108817b0e6439487b8808714f42448871008602f442e812910a502f629e8871091202f442892e502a9214605e853d10e2201e29f880682ab0ccc42840bd8086122405e887302531aec1d0817906ee0464168942d081605549e08035029a0a14a908129005a0bcc12f82e890e714f443883330a7e313a438c0430a7a21b42448cc9017a57c2244c87310e2010c07a8153091214f43884873891214f44368cc890e321b4a11486f8e4a2042436c1af05f11c06317863b0e020a74ae8486b865230ca0edc1db04a921a61968cb290cf026408248658c7e553242fc3a126752176196859e90af06b4abe412b874205e41bd8259019e4a0440786ad026a04248b64125825604943e2c0ef01e600b23c5c203277635ea3b7c2030e97026412940bd817a1c843a2c63f0cb51bee1d0817906f6096406786a10d5a203c0f24193874249ac933878b0c4e0cfc12f820f00de064c0c746d58f6a00b235eca130652289a271d39309c6500217cc2f914a912262448a5485f3576cb0840438a7a010c29f82f917ea2ff435e81a915261becaed885685f314fc021853d05f20f2c69b95db0eb10be629f80430a7a06a436a95db05f200ac3ae46d59a3a00ac56846bd87962ffa352c6171e2d1a6e2e9901c8d1b1a6409795588d070d3436a464b81260412279c4f309e106fe2d881be8b7b000c35e43198e3e0c62174c2e90edd16562c18744870b1cb4352434987321a0a14ac30d2bc50a3e1c4838483a31c5c34d41cd84b235ea0d6c3a103a104661d0811881730d240e640ad886e0a52021c53d035a21940d6853d008602e4056828f05f314ec68b41ad8a7a010c05c80ad05f2121c5f781ad158600ac67e85bd0a7633da0d6cbef0aae1f1467e8463175a14ec199833719ee30dc5a484970a2a1a342ca40b9817214f443280b90a7a06b4325853f17f9192e1a7802b0c9614fc69b434f8a7e34ca0d6c2f9069e14f45498acf035a118c19b8a8d06662a0c3a58a98835b14f41a7864b15a502e629e82f9035a146c05c41ad8a7a0d3c28d885d051e06b4b08485d959e2fec015886d1a69215e5fb802b0eb121361998c588c97146c325478d8666315a325c6b30e2e1b721a7c64b069e0be4432878d034621342a68a0114ae118c19b89eb0666275c3a58a1290a30cb460e484d8666313c3468807865a32623c6c7c5066631343468711865a325a36ac0ab0059192e1a781a30c9502e61998c451a361c8405c464b890a12261479610890b1504529434f869e010c17c84850a7e0ccc42f434f80860be40d184850a3621741478721017200341a7833314290d3e199864b18a10be6af88851069e0be46608ccd157200ac5f342f980861214244885105f232dca11828f0a3606b605e81ad29d51ade34e86dc8c570ca463d40b98d1650b46b886d50d6e02e21a7c04305f21c443c69533069e121463c832918550d3e388878d10990be60218cc9090a33520cac53d10d5010e021880705f2010c1a7853d17ee06541998bce869f0d3ca1142f990ce010e021834f0a7e14f417c95f31a6e00ac68e42f98a7614f417c862b0056215c015853d1a3518ae29e875d051e2b3a17cc53d0eb20a3c69a41938e0a0322021c043100e010c43485550a7a1acc29f95ef092e0be428a813d09e234741f980e30325010e021870f056a0cec29b8bf6808714f44348043069e157443787110c561e341968c8f079e2e7a437c53d10db1c3c15a833b0a6e21ae29d8d2290d3010c1a7853d159e1c5c3c6832d1555010e02195f090cf14f45f3404390ce14f42a09627008628c2315c62b036d219e29e8cc890cb14fc68e434f869e068c52a48618a7e298242fcc590d1a0cb4650485d86660cb464f868d18ad216e1968c2490b30cb4265434f83460d3a42bc28f1a2d1f0e1c38856869f1f0c42885570a7a0d3c2a08a00869f0d3c2a089eb149a118c52b434f8a825844199834f1425215e15d952890a70ccc6264851834614f42a08a30909f0474617428f8a2a0a3cb1d484d98f60ca4616484ba85a1a3c01a404f83e2014c0278742908f08fc8ab484580960fc2421c29d0db509160b49000846f091411b9188863318e418c437186e2245218cc39f063121068349089044e41fa41fc3990d5920f67ec87a5089920ee1189190906f15549774835893a235212ec2890cae0974b4c48338d92) (ReplayFast.packedGroup 6 0x240e481834f035254cc485853f19dd243629d8cda921723b4351490983ba580a483c63319a924169988a5e92070d3c2a081a9032a240c0d188af1475240e0d1853f14791f7634886a8869f1f741a78541034627ea480c53f17a91f761a78155069e1f74480812d2b3e216a480c9010fba0d3c47681a3143924063ee834f11da153463848ff8a76317a3eec1950a820d3c47f81a31442285423189e50fba287247fc1a30a7e287a47ec0d30c3a588c00f434f8d460d3c2a081a3141622bc47dc53f141923e699681270226131a47bc1d5003d206630e865c869f2064a99834f0a8214fc0d18a7691eb14ec6ab48f391ce07ea1a7c8ed069d23c60a4932c91db07ec38b88e78c2a197240cc81911ce1dd435148eb899637ec53648e791ce237c2a081a314f1239e46f8541034623964fa846314bd237e45786a290c31a4424d81272c16131a40cc8610a82068c29f834f01a614ec19b8a6913c61a4440c486183461504430853f13ed218643088dd8a7e29ea430c46310c1234e0ee9508919b14fc2a08a1e91971abcac748c98d2252fa463c61d26191a56069861d0d2a007a45ec20307421ad4af494db063603bc07981110e2600b23e8c39301c64cc4319882910561e243b482a10fa20e4ca3948a58e2e1ad489f86d70c7218f414e47ff8e2e190432d44a9817607ac25442338466419a3e8c1f329511d3e23a847107c21d3a39ac0770e69058600a801102c101de03b87ff085d01de2138433086a3fca01cc07725a200e23a6d0032bf210847fc47359fe24002392c50b0a0e3532383c05507d91a5e79b964a8c37004c39a460f812a024401645c9a44249248548849246d16962d2817302ea3ef22d2d0e302de404226cc10b2671083626c87d12a9502f62d288110e4a186c97f85a5017a1a2c2e48e0d10320b4c06780cb026608343e542d58b9e00d2106d5710d2e1d34706806905aa023c307820d2969186eaee80bd0b4a1c1c95a88a519d1169605e861b0e4a169445e48ab802204c230dc0bd1156186c461c7210cb922ae4558ce8917f082c14548af8c3258e20ccc39704ae18cc071873303320a822b5d659036d02f62b58721102202f2450c8bf19d91bc61bc917c825b1c8430c86f10cfa45e419d95a3025a074ca438034911f03bca7847878f6a07ba05ec56b0f0e5964aed888f017a22bc50d40bd865215ac3c39659017a3254447854b1451223e0d78787817a4b7c05e83330f0d02f62b580bd111d1e0e39086192b461e0c378488f918630c444788a0918b0afc15d8b109187223c19b833316491e2e1cb926b24ce55bcab980df027a538c94c878a8e6f07bc39b488f8ad61c8444748bf8056334a2b5c56b19d206bc53885472bb6354245ecc6b0e4a0dcc8c18329195922ee34488b78a42060a45ac871006920e61cd8838915f151c2a58d209147050c3e948a1866a2d123c3c32918fd15ae45187870ad6228445388a5866e2dca450cae70f0e35a42b588a511551e1e3c38d2d01ce15ae2b58d431ad230442318bc68ad715ac65683252a6631aa2b5cbc7182215ac6a184631ad115ae2b5959f15cd15ae5e38c1111420e1c2b58f8f1821229e07a82031af657a4256885784c24a2a39bc47508e20f8c229802c8bf71a2c16880e910ad039e1d4870f2b461cdc073833d112e093c2fd8034912f1c3c33e92ea8e6f160c322873685cf187c1734787912e1e1c0d18ae68f0f228c4538d6906fe2f1c455868b2c720b4445285f705e630440e388a104eb095c3e1878704e922ae1998c6a914f0dfc29b85431aa12296168868b0b5255f2451c32d19591e2e1d0878a86474fb4191404f86fe532402748a185762f1a1a2c345113b0d3444dc2d503c922663769514912f152c538470d874a56f2182c3a525ae518434d870c83330c140cc48958e2e5332444c15b221521c61d0820301d256da429c8891d89201e40384068e3b4edc32e44818e3a18f424041d783ae1c320d2c2bb034910be8fd9233085e400a403c4af0ebb17449c982b08e6b004407d466f82f20dec33747158d6a21e49b3863d0c8218e4457819d0dae0c04134901d29be1b7435ec25501321492351c155069e54cc0ca434f869e14f443688072be105561a7853d0d46068c0d486bd02aa30aa35ec541066628c2351c735069e065429e86a306fe06bc29b81552c4d1a8e1a7804302b6065429e855d0e1e1c543ac81b72bb6003486086a30d791cd639a8a548eb305140a18aaa8e2b324c1948c48869f1c541a781952a621d620f1c57903c51d6638a834f1b9657ba38ac53b0a7a06541a787590e2a0dfc475868919860ccc6234759869e1cd629e81af0a7e57c41998c4e8e2b06bc1a7c19514aa567c1a746c38d46284c08f8a4e8d47046c08e8c46869f29542ae834f036e065438a88e0869f29540ca853d0a82284c1998a3106e61c548c141e38c7a078a17cc1ad16b9065629e819505f234d20cac2f90d46065429e8043069e325c242c50510e10d3e44a8cc4832b0be41a786a3090a14f466486c310fa0652361c53d10a5121617c853d09091a8e0d4834f0a7a010c35186c30a7a141429d873510e22aaa39ad3bd2bb63242361d5db0a76347a351d5dd069f14f41a782f98a7a1a8c17c853f1a6e1b0c3ac46a385f2068c44b853b05f214f4021872110221b0c62387350eba14140a183970dee))) (q (ReplayFast.packedGroup 6 0x136e081850287cb4f04142423787ca08dc7eb43e5a3ca211c7f543c9874e529c0a8814b017e07bc32540bf81ea0e9ca538151029602fc138c1ef04e1076e04981da80b7068c02d4245869a0cfcabc41e787924e6202dc05b102257fa02dc2dd010a157407a81a90cee016c168955d03ce156433c86310e1a052410186430afe07bc14293db05320414281935e84570cdc4f041e785a219dc39883792c72229c44c405b83ce0b7404280f500b623a4a99867703460e9c26d822b0c52553c1228f872a79079e16e808500b63b340d181e701ea23a412281d31dd6093c340942d2aae1b6c0ae94751115091692a8eb9008e4bf20f3c2dd010a0e9c07a805b11d254f419f81a30cee1bdc76688e9074e50b47b381510296191412787ef10960f940f3405b85ba02142ae81a90e6222b434283a72c72187c07a889d0d160de433b81a311321a7c179957910fe52b407a887f1a0a1574292821f0db650dc25682492c56016c122800f19fd016e8948fc720c2445c8929127223a166c02d8e4890ff026443f8866915b0b7404283a70aba06a439883792c72187c07a889d03461a7ca53488b874e05ec37183ab06b223a4445960b054a227c129489b83da22647c3889a912754e43f7834d2af112261d3817b04b23a3c1ba8489004d221e8ea9563211d21f63a28829813a1972412c04929351fbe44995388fc3098415947d9a23a135490842138c7e084a3d1c34d121208521d5c34d05a20eaa37bc6a72af610ee1a6843a8dd3114c05f468581ea0e9ca1784ad055a4a1c94285d1042919de07a83a702f609641ba802701a63c9c2df458780fe14f6a17932b0959136e115955a86cf09641ba8ef885830414025846e84e3097c9ed4241892e55b20e8c57d0af21b2a0cbc5871f8d05de2f78628810b065c282808502aa0d3c43781770a7e14ec1208399058209c41b381d084830e4c6c38769105614ec2a0853f10de22cc26d853d048228b42428a7a8a7b13340d788eb14f5136e6ad93bd194905de042834f02ee21bc26d8dcb0de1136e437891484e30db44564177810a0d3c0cb886f116614fc0bb42418e5e0db43ec952282ef2ad42428aee810b02140cb8155069e05da0e3c3770f5105de35188df02ee0e1c1208d870a7e49ac3d087c3066e0ecc0e387e911ee24020e3c1c7118e57fa120c8df0d4609043f486f08483237c48a41778d461f843f49616810b02140bb824104e209d62a0853f14ed09c6342853f0a760cdc1968b6d04123292120c7e10d0a585a0bbc085069e15740db853d0d4502160cb8155069e0214a1181770d461fa40e3c3931b0e49ac3d0853b0a7e585c3e18bc082ef1a8c08bc7e9122902161a7855d036e02140aa81c709b614ec43e891e810b136c0cb850502aa071c1c98d8702861d943a084d707e64b9c37b853b0aba58e40ca860d069e1fa41d684cd02b61a2c0bc837904e21ea4068811702ee021412081051dde0ba412a8597168509c634e86e9099a441c15b86770a4a4d1c20891050f521fbc2cd811704e2091c0bb41c789b61a2cb1c85f706f2065c0aa834f11f61e8c16882f3038e2af413a8a908f470d3c42e8aa7090a2b0226dc34f0aba2342160c393099a050c37b869d28c2591496b41978582065c3d188250ce6136a412c1af05811e8e16081970a821e8a3f5c54d1ac11e8e0d78a6c8d4b29e40158a5e832f055416086a5035e065c1ea88f50e5e1a4428a86de832f05541e5853f035e065c071886f1a91065e1c981970ed220ac2a0890514f11e6615c87fa8f0b2b643198aec8d4b0b041a7886f122a546437842c185821a8a165c40f09e50b0616581550f0a1e64412853f115e3504457802b25e6359493587170f42221c30e80d30f461a943f594b105812096457853f19c90c1e18382a083334cc4412882910561e243b48198920315044fb47998f320b2ca8c88af0f0a0554018890083a3074469e49018a7e14ec48081d18056356a018d42d0e2e1acc0e880310c723d3401a4913915e1f8247ac5410a7629ac0158a5891cb333c0158cde8f470d1c19d94028f0b0b2c1a78785115e14fc5724785869e15743c29519036d1e16165834f0f091e661a794228f0b22bc48a46f18a7e15044e7435d8a8214ec4e442cb82aa239467186a3059614fc6b042cb870e0de434587750df21bd45e182bb04ae0d743e187a10f461e643c282cb0de1136e29f84da91cb010c1a78155122e246447a88e5124200acaff89130a8229e2490c54114bd23963ba95330a82239453c48f5869e246449095190a7e23d2490d51902aa54cc29d891f9a7600ac6ac4919923224762a089cc9233546429d8adc922f245c2a08a3a922f546448649158a7e14ec56f49138d66145496c49018a7e14ec69e48fb957a0aec548486d941a576c5024673acb21a8a0aac67302aa15044fd886d08da2402476c555112921b65e986738ce623b443688af035e23ea476c86f11d9240e60b854d141523b629f8c168ce71a8c47688af0ce623ee2a088fa8ce71a8c3f488af0ce523b61a794230d461fa429d8c068ce714fc29d8c088a7b034c31292930ce509ee13d827908e90d3e0d48903069e30cc1a789030a7a23b4489453d8a7a30aa489c1a912060d3c61981a912060d3c0ca89112cb614ec61749118a7e30d2487c8b9230e3f62485c24d0e26579a062c51b0189) (q (ReplayFast.packedGroup 6 0x2a74242c6190ce21afc260874284e3009c02d86a30a82287c30c963b0a76285a0e6c027069e1ffc3518027069e016c0d487830a7e0d3c61a8c75090a309c19b80f71651009e29f86a3004e0a3c13880d1035e068c38b87ff10320ccc5f68abf19ae2eac1c992f32c2e1d8c0e6859684e31334013828f05ba1a8c2ae869f0a82273c1998a3d0e3e1ffc38a8819141a28b413889f7072614da34fc1a9004e1504147833314790a3e09686a2804f1a8c39281af08da1a7c3518725051e068c178846d035e0b7428284850666320c55f8bab004e050c4608615168e1f4c3b281c90e8202ec26b847719ad0a3e351872508da06bc34f87290d461c9423681af06662fb41478abe8e53068c392c5410d460ccc37b86730e5e29ec0d489cf0e1b050c3e986f98c5e196a37bca3d0c32230a374c333147d1a7e1998cf28d0b0ccc51141cd8e2e44fc44a86b503c618e4a58829d25f60272013c2f1040609344858dd32cf9007e07a83a7004e0964069801f0cee073431f868505591a2e3c28a968cf333542438cba8cef187400f861501a6513a337c21f121d19161d094d689c7146c271408381e6020a022c0452ad101de27e80768c63143439246158d2a4d922c1c57d10e1078e2c181e28b2b15e42ca45fb82aa2f42042c2dd01090976940825c8bcf087c41e40d582fa03522eec581017515a62b4903904de40ba2b4d1810ad247622cdc2bf1625165e1b182cd190514de16695ca8a070acc1088214895349ac933875688330aec2f343ab839212a21bccb9717520c945d14367a202473426891be859f448491c84d124350b0643689fc82c30584b2892a501b90a3e0158cd6828f33940a38c8284b7190438b865884270a3c1d8411782fe096a02dc11700b61b8c16e8085075242c435182cf0cde0dd412c80d305ce0d9c144880f058200b202dc6a3022e0dd416e808504b2500c2ae82dd010a045c03c86a300b606dc76081170d460b74042837504b2034c1448611101e49ec2ae80790eea1cc416785dd04261b7c29280eb0dad0b3e16e8085022e157403c83aa822f045c351421385ce071c06882cf01e61ca208bc53f0a061504109811705ba02141bc85370fd214ec4578d5b0ee6106229bc32d115e28b4a628a7a86f3140c1bc8213022e0b7404285370fd222bc20c85a90aff0cdc2cb45378a82166c196965b145a16a419b89e28a07084c08b85030fd24b94b0b45038426244c08b43ab80b606da1bcc05b06f21fa408b92e512290de608b805b06ba596c3784213822e0b742308084822f1a8c29f850306f20eac0e381230fd2045c83a837702f2084c20c805b05ba02142ae83a105a24f04142812f05e6097c016820f297a18c496b813d26de1cc434e80e9045e4dac0ee8b7c8a070de41d5821305ba0214094853f10d233ba20cc53b2c2e0cb4652411786f2084c02d8116875706bc1bcc27504271a8c10982dd010a0de434586f90c1a17ec43783ab0fd2217448643ab90de016ca1142fb82b64cb2173c25f01de114c06080aa858303cc44e427194de3b14516424183de11d211bc1ef012d084e2bc857b05cd07fe7f182472385079629480cd058104be168885f00060bca02dc6a305ba021433b86a303ca0b74042805b0d2204bc17d81ff01ea15fc000880704264cb41388083811e0814041421381ea219407b8691074e10ec10982ad00fa057424d812702f60bdc1248105033e56ea109c691067e1e8c17a958d113e1d6c129412f83ca0b74042805b10ea11846cf8691074e03d40d18241025e14dc28181a10a4e084c261960107ae3e1c9cc82370756586c282850d0a82291a1d5c3ab090e2cc41968b40846f01741d9421385ba02140f2805b01ea0e9c348812f0a6e140c99687ef0426068429382411b3e148440386450c2a4adc04e889d05ee3e1cad984bd2732106411b83aa8c8b14a49d3964d2559140e16e808500b607941d3869101ea04bc29b824110ea54f419f95510c8a1fba0f2c1e50d450ee61eb84448757140c5a741e585ba021402d824101ea1a441d3855d025e079429b83b911d20eac785869f0cf21ddc7b8824f12124954a3a92cc8cf3156437183a70d2203d4097824102f61ba401688610936049c19f95bb0cf20412374d4751e7a242412787032b191a7e16e80852a7a0cfcaa888930c8b4e7403e8fd907650ee61d3869101ea04bc29b81e5048206a439883b90c8a0d34169843b055a06841028529005a07bc0554645874e1a4407a812f0a6e0904322812705ea0cfc38682b28c8b03d4322947504e119161d3817b27820bd417982e904be00b4047869e8a6f03d416888f12aba09c6138802c87731c3440b834d067e1ba20f2c3a70d2203d4097817b0dc20de43e595710a6e1a4c1dc889d11360d6412f802d011e3cf432292b0825f0f8c097868d048a1bdc264849903c9090628a8241017d1c369c786d68dd33dd40e88f4c87730b4c43041ff8d220e9c0bd85570a2a0ee447c800103fe1ba496446f787c604bca9d956a8d3f3cf43228646872355e41c846858bfa041233cc3a7055a35ec4748249113e0bda322c20704a5016e02d86a28aff076c433809901823ae4129857f040a542c016844d10fe197432b86d12aae0422321c41f243d016e02d81a30b3722bcaff457f8d1e1a0443e81090da60ac432b961f0899140e596848516ad) (ReplayFast.packedGroup 6 0x14fc3944027808620e405740178a8201bc01380170352013c378401780de005c021959d066a0eca037c06f2bb6009e04280270666013c51d40af809e50ea042c043015e1e7c04240af809e508a042c04f066628da037d5dd009e039a00bc541009e005c46e8017009e0cccaee8a3e809f005c0ca805b010a035c02785050a1a01bc29f8c6903b23102037c0d103ea01bc0ec8c3e80df22ec61d404f8346035c252808500b6005c0ca8155009e14fc29b404f80b6021402780af065a01bc29f8c2680df14fc0218017032a035c013806f009e021402d8c6918b207640c98c410fb6163a0aac04f010a016c0dd406f809e021402d80170a7e31d2027c0d7002e0654042805b034607d45518017032a035c0fa804300b6021405781cd009e0cb46128017032a0b9c068874300de1ee42bf40d7810a016c06b853b0a7e318206bc017032a11b4042805b11fd02be0d7808500b6244402d81af010a005c0ca846d1865021619981af0a7e05540578017032a0ee465e850d19ae121c2af87db24d6068c0428abf25ea320a057c1550f2d0216933926b0086005c0ca80d705e22eac057805b01a2068c55f956f299e1e2c66b847b010a2d1a0aac0d7002e11b40ca40d781ae04961948c8081af049400b81950086243467780d105ce0dfc06b86930e861a24978806f0c1a03a497d803519c614543d8840527f504960578329024a068c553853b02aa31f2092c1a3121a02bc00b819500b6010c17380d1024a055455f804f0e8601bc3dc833514fd055600b81950ec233bc0688689116e19e2057c53f002e065405781af08da33ca057c01710a1021610f83aa8087010c0d480af00860d3c0428333002e06542a0853f0ded039e19987de815f010c0d48043069e02142a08333147502160d180438a7e055405780850d46010c552965b1545010e07380af00860ccc0e4404381ce02bc10b85410085085e07380af123907262a089c481cf14fc07341558a7e02bc1ae80e7815e021435180e7154a11b455140e7835e1a8c1998abd08da2afa057c53f0a82072405780e7094a055419982c0839302bc073815506661a8c0d78bed03ea2faa073c15501ce283419989fd0ce6282a073c6a30a7630242368c06815f14fc2a080af01ce00ac0e48a610d4615742b541c9815e005c35240e7815e0214351801714f6288407396590dd1039e00b8a78815f021435181af015e00ac07381c903ea213466b41c981ce02bc01580850f1a00ac0d786a30392085c0ec89070cf232dca67850d25d1085e0d78cd0839306bc0a189070fa5039e057802b010a1a8c07381c908da21320e4c02b0d4606bc2368cd681cf00ac042878d035e005c29d88e4815f06bc04286a3002e039c01381c9015e07d41998c7483eb034424240af81a233cc67386190ce21d0c05783ef08e107260d78085002e0724199853b18c5072600b853b19bd039e0d78085002e039c0e441d981a207d20e4c01719e1039e1998c72808719cc4e7401780b6039c00b81c90ab20d3c0ec864100861a8c013888501ea12b447487f707920cb461041c981ce1ffc0e4801702aa085c29f8aa4842f010c0e480e7004e1a8c00b87171032085c196827111da2e2420c8c1e84e32e4c20c8c52842f31a419688ed184d010e0e48017008624420e4c28f01cf016c00b81c910b6005c07381c9117a59b20e4c017008630ca073c017069e02145518085002e039c0ddc53f18e1039e04280e7002e05540dd8b97079e315a0ddc8630d45039e00b8043010a30ca00bc6a3002e1c5c47980e6802f15041998017008628ea096d2c90a2a11449f785d126f1039e0e480178666005a010c3a50db1005e3518021002e068c07340178d6615540bc86e3092e4b2428a84f108a2114c3f2801700de1744afe87a881cf0084351804301ce1d44096871711da0ad440c838304e1039e02180e70a8a336a073c04319de008416e80430fc61152010c53f004206ec0218ce5004e33ba010c0432c2e1a8c021870f06fe0084073859719c507d697c845320e2144c1eb83bb0c1e111c037412581e2049437d41c9a846010e40281af04ea06bc33981a90796165402d871f073e157435180270e2a1ffc40c88290d3e4d943558217073a18bc0e4815500862e4c6298799164507260e48a0713e20f4c4ee41c983ea07241978bdc80871c7c0138043153d1d5e25e85248c570274238431984161ae418f429f80e20562021c80d0086239c18c4005820200120e4c1f5039215345e241f58a9a2dc20e4c25703920ae489981f5155e0a7c64d42718eae18ac3ad877504e24bcc3b18363059a151463e47758652320a3adc32917351d5e1948aa68e530ca45164725867a595235fc1c50cb91a7e32e865b1216174c34f46b1a1da43ac11690f68d3f542448595c703e200449554625909e167e08d811f1469165e04284cd08aa479c1bf87a9037604dc9ac94c70c1a53842d681d30cfa4d9c0e7831e88ab21ac2cf43b981a211541eb852125f20ee403a86b1282d09c61948bd6839b034c312837d2501009e29f8271051e009c0e6805b0d462a942a08a1f035e30d4b23926b0f421c5c3ff881902aa1f0c5cc42718a7e009c02d86a304e206bc2cb846d1869165e1388027039a016c28286a308da2a9463a81432c8e1f4c3b2926b0e821f6c26b8d7f08ee316229bc0d1154a))))) (q (q (q (ReplayFast.packedGroup 6 0x8961198fab21060894839423384663ea41138fa6846708fc11948a1a3662a2244ec5f108e1226e44c841d2019226621186430866106c7fe4643886e10d4321474d885e0cb43fb44238e9a57e421c84232425224e07189fc911711049ff4043808633c2442cbe30ceb4df41fb41d7874a075a255c4cf09a244b2202c26926f90fde202867509560fda43fd11f2232104c88848759f663edc2148fba8e231d640a08acc880b19d4202842b08263ff2202cff3083e47c217cc40505f206d466442f985f2101443a84050a3e151c69142f99a361c4469a840503562b3c17c81b114a619fc2a68d3285f310142a78d292c8e1da4415832d00560ccca5c8c97066e2fec0c3869d05f121ee19981868e231014234871090eb06c4529411f830e047c5334871817a20a2437c3330bf521b605e87db0d670cb43a343a38e520ca435943758e520ccc342435b85a20e8c0bd83750d5245148a1868101d221ec1ad486b890e0cb427847d586661d0a2c7d3b70fa904ee33c858f0276061ca618bcd0b47153406b458f836219e209dc0d70276151c5df413b81ae15345e695db06662ea206bc0d7138606ac2c740d793ea04ec43589e70b1e1464291851f13e227a44f789ed0286035cb23413b90d6279c2c7813b13de1cb439f89f1081a27e4b23876910560ccc6df89e50d3a168a09dc86b13ce163c09d94c30666279209dc54513ed035e09d80d690d706d42c7439b87360db416883e505e521a60c9853890c7447c0b290de832f065c0ba81731f5920160a1814515651ebe05e81af07721d962a687828d3f06d440281af0d3e0ca43f7854d0fb51a7ea47836d0e3e06d43d787e9065e19cc3ff869e8ebf13c419483ba8e831d142a5857e809b07740264241813a0902247c5af0cb90c8624782531fb2144a07cc32d0d65032e1ba8359064203e4065833d27d51ba6069847528fa598a26bcdd704a50d7e35586810dad09d6069861d08e9061e374818703562a8a0c3c6e9030e1c8c63882750a9a28720c3c275143a1ba40c385470a3e317a0c3c275143a061c2a38c5e830f1ba40c385f518cd061e3748275143a218c619835f0712050c6c387630eca1d7c3a0854b189a159c62b8187187e0fd428384d690c706d43744017802e56ba2e4c0170b91218600b88c4817b005c05e448b802e122a42ec017194d216e00b8ae090a3005caf5484f802e5722426c01725fd212600b8848908f005c5c2483d802e2a5241cc0171825123600b848c9053005c6b34819802e34ba408c01714e5203600b8d18892b005c24a4493802e124a287c0170a1d1fde00b8bde8fdf005c51447e9802e308a3f2c01719291f8e00b8c888fbf005c63f47db802e32ba3e5c01719611ee600b8d208f53005c56d47a3802e33623cfc01718091e6600b8d528f2f005c6aa478f802e33823c6c0171ab91e2e00b8d5e8f0b005c5634783802e272a3bac01715611d8600b8aa08eb7005c55d4751802e2b9a3a3c01719d51d1600b8cc68e87005c65c4735802e33a2394c01717291c3e00b8c4a8e03005c62e46f7802e3192378c01718611ba600b8c6a8dcb005c63646b7802e31ba359c01717411a8e00b8bc88d27005c5474685802e2e9a33cc017178d19ce00b8b248ce3005c5884617802e2c02306c017150d178600b8b368b2f005c5a24595802e2dd22c7c01713e515fe00b8a388ad7005c53a4561802e29222afc0171435157600b8a648a83005c5bb453f802e277a29dc01716b514de00b8b728a27005c5a84491802e1242286c0171a89141600b8d4289ff005c52e44fd802e34e2278c0171939121e00b8cd2890b005c5b24473802e2fe2236c0171411115600b8c0a888f005c608442f802e2fa2202c0171a590fbe00b8a7087a7005c6a843cf802e32b21e4c01715ad0eee00b8c548773005c57443b3802e343a1d5c01719d90ea600b8aea873b005c6b44383802e34c21bfc0171ad50d7600b8c14869f005c5e54331802e3442184c0171a010b0600b8c3c856b005c5f9428f802e2ec213ac017036231aa138c5610a71085e65a8333186d073686881c9a1be105c86b41bb8c2e57020a3c01719d607240a3851919c9051e00b8ceb037609c4641838f099a051c0e481cd197a361c3b287412ce2085a138c1cd197a59c400b8ceb039211a467981430e8e085e27e84d6839333bc00b81c9157e33ac2f08cf3072e085c6728cd7039a32f41fa8d8704e2050c3c74271839a32f42838ce5042f005c675873f19dd0766055860e839b33bc00b8ceb0376085c67281d9039a33ca10bc0170e7e33aa0ecc017072e335c67585230e5a07646c38cdd0ed220ac10b8bed0d6e544210bc51d0e5a11cc3a2870083eb042410a82b283b3005c6758547036228f20e6c0170a1233aa0e4c017035633aa0ddc1ab157d06561f5949500963e820c9c6e50dce00d20aac3a92269039e19d930281af13fc1fa84d6815b00dc2ce80ac815f005c19889de80ef1cd403b80af085e10ac90040af886e58ba02fc37b00be030c1414085802e2fa44508aba80df1c8c184405b802e351a027c6bb22ed010e4838bea802f016c00b4027813a195a00bc541002e013c4668017009e1a8c02187831439005e2a08027002e013c042806f03521bc2037c01700dd0216037804f0d4659640d489cc80df0ca40278684804f005c0278541004e) (ReplayFast.packedGroup 6 0x9c486c841321a503162918807033a147c00681ab018a0724241814505be3342138c41d04e106760ce83ce85c3148c10681e10c46108c4038613021218fc3908607111a1bd41a0833b0a3e5694a61965f001a5034370835307de242c82a8205088e056c785815d0aa60e6c1709556888f42ec85f90b91092414a211c721041a078430986070dea0cec19e94c3281a242c2e981cf112e19421f7c1ab15510f3e88f910f082e44520a2c19d028605140628483155909c621490ce841b083431185230cfa1a1c367851f281a530c39083390cba016430c93b7121619bc1388b4d0a862d22138c1ab07de0c7c29a8b330a862cba106c6230a4619f43439161079e147ca0694c30c5e1c8437083390cba00d402c85f70c324edc48584810cde00bc10683f70846026c00d801d04e1108e3708013002a09c622b84a304e10fbe1348884841b2d3c5848b4d16ae2bdc10682bb0712577459e43e58be61fca1e9c1e101790f3e3438780877b1ae431f82110bb50ede1968388876b15841da81b5145d0ed61da8a4b065a0e242b081ab1486271c015833313fe0cdc50885a913a90ed62b0839d865a11a41c4c39d071231da1cec1b50fc50e263f183331836530c645854d07110e6e22b85f10fc10e3e1f6968307d50e260d88a2486e708c410f8dff1bb64632193c86503e90c861e4883d26620ea2164c5750431032e19380ca85070d841b48684843302f43ed86b3043202f40d483b88433064410c886d017a1f6c14183290dc90a0e05e87db071e0f540d7837f10224bd43b4882b017a151c3cc86912a1e196a10cc0bd0fb606b41968146835b1cbc0c8c28303220f3c196873483230b240d683ef0322068c3a841ad8a9a21c20c8c283032206dc14187350712372c1e982190f1a591c2c9926b066e1a743d08537041206b433c87c3088d086610c839d0252111c015850484330ddc0bc82d1074a44f4363883705160c742e980790be601f410c804d909601341794283817a0a0a164c87111be061c1998734850706bc1f7854d1051092e1a69544846b1d748ba41e988462264321889b1ff5067643f8429083a4432062c7110eb2324a022c1b50089014e15688570561011602981a9033a07a406280450d3a1ad435d82350dee1adc9df88c0846b06bc19a844a83d31d8419a860c833b06a40d780c50eca06740d780c52b3a15342b5419d84060672062c0bd008a03142ca81a90772567435a837e818b02f402983350dc901160da80bd008a53640d78053018a1b942a6855e818b02f406241b9866a14fa062c33511c901161d081af00a601141db81b5067a0dcc18d820311ca031419a80b8818b0e8402283b7067a0c6c1088053037218ec18083a1008a0edc19e831b0406014c0dc86150c8211641a18341036a06a436b81e90822197443e80c50cca50bc2ad805d11aa125422487c9000a4a546fb8235047a46f20f4c045036a0e841db833d063a0c6c02980790242080c15581b90c2a06bc1a183412a0e1b74006852509be137432e805d0e0a23540f781e9049608f484491c3237a181481d424ba28e0efc8148625229d07a6006823504860efc1a990c882b319acaab815883730cd40c3404580f204841da804482430e84a414045836a01e40d78053008a02e40dc8203024106e60da83a1035e01e4156810104a63f6409cc53f0a9614ea03cc2a50515011603c801503de04e46bd81b500a60414022865310b904e603c8015027206d405e81af00a6040415581b9049619bc47241b984a64d9209cc1b5017a06a431783a1035e096419380690d5a4a04141880f0b7e194c1de81e901be1ebc9ab83ef0a9a0dfa03cc1af00a601e41a682d7005a1f141738d7b036a02e4090c3350a7e152c19a853a8173157c2a5870e80f302e40da80bd035218bc1d081af00a60c6c18e820305560a9409e936306b21ab437180030c5a04840dc8079020618dc47241218ec21f4c35b4079839604e42d186a280a70e8403c836d05a206bc0da80bd05920c84090891b035a083c02982a507ca509447286370206011c04b92fd27821ab434c805880a70c84090820f03520b2425f891b05a20db41d0888f0f6219ec029809707350c864708321062e1e2a1f2c203041e0b4417988d9025d0c8616481b503522384168836d0742504408583e50d761b349ac936f22620bcc03f82ad0be61b4407485b706410f9616881a90592555435d935885930db447082d10ee20db416882f522d20e84090820f05920f92472c5950897153429f432188960c823c5c78b0e5e06d446fc1af0a9a0fba3c5c91b036a02f40d483b90f161c6c1bf478b8d3a0e5c6df882b0d761da46c3878a86470e8419148dda6621432312c45d2046502424a459f8c4a167c507411f830e046c08f445b87d24edc22d48d191a2237492084132415237620e841723f9234690d91f5085248a2431d227243210a48f941c990c607248688165221d072620b84290392059488a43958de20e2e19487de870f0e1c217839507550e1e1c5838706b91f563ea82c08e030ca43f7461f823a1c022c6c61f0b1923363a2870f064a1f92463c57f0a8e1e8a462c5450a921ee245ec333065a1fa245dc3330d6d22de19987e891670cb43f748af866e14fa456c3350de1229e19486f091430ccc37246238a9e146433f423f91422d9a119c62320d5)) (q (ReplayFast.packedGroup 6 0xc241d380f5035606440d481a3003e0684474807d029203141028527285e0574081809310ca17f40028099020e009c2948271017207d43408f87102e02ac329802d2962049c3a08707027102e60e89078804f1b4c0c08327004e06ec32994b101721d7c1d18581090623320c0c6d10da614a429395b32aae1a0a0aec865020a06cc12a814f00a216dc36986d103ea555c7bc806903e1053e22683528173219436583270db6495475c81dd01321d5c2dc40278cae0acc4328327004e16c43a08f87066602e20a4c07d035206ac42640c5835601f41d380f5003e068429388e9034606a40c884ad0a66194c1a6833f04b2097c1ad810329621d04062884d01260264126808f005a045447195570db60c9c2928909117903163a086cd03a21b4406280930132041c1f684c3027318c419681810fc9031687482e2815f08342cb407d803e0e9c03e8533069a4d6a03ec1ab032203dc1d380f5003e06841078211285e01f435786d103ea02bc0f28f8b020e026c0f440af835603dc0d181a905bd01f60d580f70352007c2058144803f068c0d481ab032203d41d380c5003e053c0a4866100fa041c8c5815d053203dc1de8139033e0c5cac681f50d1a0f9c1fb8241281e07243a080b9023602ba0cfc1ab032203dc0a4814f034606a425686530e6e0b7a09cc1ab03220ef407b80f502ba0a644128149029e068c1d3819f095a14cc31d828b0d5e03a41f388b9048204e20cfc661062e5634180857b03e905760d581a3035203d4173825f1af60b7a03ec01f0356064406280f5074e01f4447825f0c7618fc15683170a42210a03ec01f0292031414c860f07be13ea00fcf0b018a067c0d58191017a03d41d382e500fa50bc0ae8113003e0924a9e821b2a6e0964ada865707ae1642124c1ab032203d41d3817b10ca02640d983d707ba0e6c434401f85ca01f40ae8113285e1a9c062819f0356064407a83a702f6007c15983550492195c46a936c84930984083807d02ba044c08586a709920a744328674803f041c172807d02ba044c085942f0356064407a80c5033e05ec31d863f054a54dc14e82ff04920bdc03e815d02260e9c07a843b1e16067c00081a3035206ac0c880bd01ea0e9c0bd83590a720e0400f839a85ff041425a83f71d3214e2172c6a7074e06ac0c880f51e1603140cf81a3035205ec25685330c7618fc1aa825905fe041c8c5829d05ca4df408280dd03d20fdc25e84b32b750b9631f863b053a462c083825904a6093444f810310ee374c87781c90172046c17242ff8e9603140d58191074e14cc12c84ad0c7e068c2908f0307ae376c171c8b9027103160cf81a90356064407a83a702f6031429282ff08760d0408182e306b7094c42642e39e16149403e942f02ba06cc0898f0f0cba195cad9863b0c7e54dc12a82e30006493a17fc14f0a7a0bfc0d580c501ee14940d181a90366025497e838885ff06ac07b81a3035213641c44217891e4fda062c35b0292053c0d580c52316041c0d181a901ea03dc1ca8105276a07bc10b949505fd0e560d5835b01ee03140d490130713085c0a2435b818a06ac0c881a3035203d41d386a725fa0d6c038809b04e20c221adc0c523160d4e0f4810685ff005c17f40c5818a0d04081858708990d060d481ab01ea219c42640c58682084479b8341062e1b6c108829905ce03121a0c1ab03220e9c25685330c7e097c79b8298866301fc9954309917a0e52172c55f0afe0c943f7427190ca49540fa868105ee21dc9654217874e03d40c88271042e0cfc1bb88172a7a18ec14282f7104a0a6417382df8e820b0619b813884e30b4421d4217874e05ec9e0884d050a52ca106c32d0bc106ce22483f7020d063e1bb818e820f085c0838743036609c465e41b38366083210bc1b503660ed42a682de836706c408381af0e85041e10b81b3020d0a3e30586390cb1085e1ce828e836706cc020821705820a3c0d981b1076a0a3c39685f50a8e341a160c2c1051e06cc0d8872d041a1c3468542c1851e06ac0d883b50a9a2b220d9c2171a2606cc1474217842e0a3e1478331076e0ccc16082e18ee6064215ac8ed03210a3e17083af00020cb43ea83370712144c1ad80f7051e0ad4231830885c31e141968389075e0c2401582b50faa0cdc2d4851285bf02f41d94271836a010465d41b386660104a618186820f0cc408383b504e20b7c6218dcb071206cc1968cbe85bf0b8416f4271820e0ed468482710a8a3452170c107076a06cc19842718662530c621833304e1041e2a68d15020e0cc4a618c432bb60b7e1998cbe84e306cc65f4217836208362a683b483d721d40f590d1086e434a0f5c4310856437a0f0c14302822cd20e6c335065e30620e4c2710399010602087210cb506760d580bc8083010405e4145828a0cdc45641458b2e0ccc3394017802e187c2af40c58d2e3c0a020c721018a230c0a286ef00821b720a2c7210dbe031629186230e420834ad2965f0e56458406283b50a46530c2a58216818b031428f85230e420834ad281e1276e188c1fb81ab080a0314291851f0e420834ad281e1276e06aca61940d03d60efc30386132cbe003431181c904e215c40ce8143028a03a446884d510c60b9454c848315350316390820d0a3e148cad281e1276e181c30994c32cbe1cac311888d08460b84a1a80c484e3) (q (ReplayFast.packedGroup 6 0x204a17849702a6028401680c9014a055c29c40a1829a4cb2012c00300ae233c01485d900120414003840f0102034406981ef08d6374c092907d0692009424f929e804b1764040802527ad008e0018057119e4e4c01485b70bb200240828007081e10f404080350046028406880d3018207bc6e98265094214e41a48025804a129c94f40a180ae16dc1f880a11ba64e7c813934f062a035408e40a18b6e015c1f88499000609e42de827d0b121c2c454811c804717640148009020a119c1e340078052015c4679393087a001c2ec80090102080c061812701420a941548022814316dc02b8003272600a4061812707e2001c10185d90012020400f810511ae0a041a2813101420bec06440a1919e17640048105003e0fc4101843d0102058406e932d0146028498081568263041400f88cf01020f3409880dd0146223c980833b02ae12e425b82f482af00940db413181924cb427687b4824f1764004846b0209008e08280d500ae008c08e40d580ae16dc00182e9031207c4098827d103d030e01485d90012041409380030b6e015c4679393000e087c014820301aa0aa4152843d0bb20024040811d05d207c413e881f018604c2093c0030b6e015c4679393000e087c014820301aa37bc093815727ae13a43104157805217640048104824f000c2db8057119e4e4c003821f0052080c06a82a9054a176400480810047000c00f81052552055c1ac802304fa063206ac28d087a104446785d90012020432b8191004a06c400f8105036a0284011812507e2037406a84a5254e1694272826702b60b0c26687930f2a1f5c3e6907b0a1e429c919847b09250496233818081ab195c1f8932d0249028601681ef02ae02941f884b9023900a602b80290556049c32b81910f8a00a42db80570102001c00188cf272610f41558203024e195c15180d52916518c2ec8035253e007c15394f905b6127414684590822087c004802503621ed49eb80a129d20d2c95382eb03e2099c27282c320f61e543e68495023e437a050c4ef0cd2028400641278bb250f406a948b00520a8c153800300ae233c2db85d9021a1f1405081f104fe202a050c2d305d2534a014c0d52916000c02b88cf0bb216dc20780a1034211940df84e70052155c5d785390ed607c2014c00300ae233c9c981bf01aa522c0d084650b6e001c050840f087a176409388db014e07240ea802904fe1dfc30e86ad107e12741d28539004a1cc42e341c980ae4e4ca45843d0bb200246e981c90bb250b404e41c9823a04cc0d88190837f1764a1e41a18b6e4e4c06a948b014210f42ec943d081e176407f8197a94a52c423884f508a21b02050c40f0bb202840a6943c8143015c46780d5081e065c186934f2916000c9c9843d010200b4053870b0142374c17586da821b13a427688d4814302841a8944c81ab035402b88cf000e16dc0d082ab054e0a8c10182e903e21f141748003021a207c1a8836f039106862ec80810006015c46780d5253e13049c9843d081e068401680fb05ae4c420d0c5d901024a7c05484e70db503569c9843d0bb2002408e80070006015c46785d9272610f41eb81970336020414a81bf0226049c26382ab0546080c0d0929f06b200940da80d505d614e42f681c98cae04960c38333024906fe4678081005a44c405484972785068646785d901021f14155929f022613b406a85390bda067e32b8190832f0a9c189840e804b176404080248303195c0c8929f0a9e1ed2049c093011e00b20bdc2bd180d058e3e282b0802b005400e809a82a3282c35289cc81c3058c070816702e23f120a5c68b02860392093c023003a03ea08ec11d032d046e0da80bc81c3437485d816b1f6d01de03b844f020d01be05e94c30e4603840d8875306fa4a5c31194a30de601bca06814b0362046cb258f0f108a519c0d58013002252bc082411b801a049ca1785d50dba148c08393ff023607aa093c00d024e041c2918826829702f4a61872302961b742eb85d5001a1c4c41183f1024e041a0a5c6232986148c006810708b6049c9ff84d6829305b488f4127823e072208ec16502da05a47dc411b9fb2077a08ac52f093e20c401640f587ea041a05fc11b023a2e4205cc8090cad020e2b78083205609b4821408384d609bc8b3407d906a0272013c3c3050d007e1d380f5035606a400f8153294e05440a5802703de02fc325884c804f03d40d5801f02a6068c0d48741065a1fbc2a587e4803f0e9c07a801f0342149c47481a3035206ac0c8802700fa041405c84890cb618fc09c815d01060b4c08a8127029205ec32e8f870dae4e640e282c082f7566c433852510290526082865d0dbe58144338524810703d41d3801f034214a403e85310356064401380b90cb618ec082817b0c1e201c0a48011010651b41a68181037e19720c0c1910cb618fc7c3815d8d1e1a040fa4149805a2094023809303ce0a1417b41398afe02f407bc54d028d02e60d581a3035202f405c8147018b15342bf40b9835602e407b88bc817306ac0d4814480fb009c0d481ab0322040c03e80b88117022c08340b9828a574c32e407d8206009c1d380f5003e068429388e9035206ac0c880bd0912196c31d863f0172213475c865d03ea01f4a0c40b9a822102ca1780e9091e06ca03ed29d1eb211ac0d9942f06b5009e0d5807d0352) (ReplayFast.packedGroup 6 0x5860b0819a859f377c1169404859b33540718abc82ab13840aa8f8c859328cc44989c481af15e406b801b257109ce7a281d11ec1084e7dd81f11f69068688f825f2221065639195a082e343c410940d78af60f8422b40bf8d8600341f485b7276e525416780d702e206840ca85dd017d065600b81d10aca0b3206bc2cf007e52549db86c3002e0b2406b80290aca0ae206bc03f276e0fa42db80bb200a065413981a1017f02fc06b42cf8e3a047a166d04b248e117c91942c985d2405215cd00110e6403a0b8c17103be090486f42298452090c84141b9808a06e215ac60d090a150401586708543035421786850572165a14dc0690a9a143213ec333077506e600f81b6835b0644acc81b680d309f405e8811035a035c03481b90abe1aa4348812680d301a4459857e835b01a42bf81ad0ad609f400f846d08c613fa0d6c1b90abe06b417087ee8517156444a819084fb01a40db41b980d20ccc2bf41ad80d20cb42bf406980d211b40d6855f08c206420d6c1b90e0101a60dc87ef035a157c166806901ae0e340d4878306c61d8c13e41ad851606b4400428b83521e0c03480d704ae06e43f7838d017a204416d839f0ad64bd43b187670e661e2427f80e30c660c1ca88406980d20b240c84069837201a213ed2f309fd06e60c883990e5e20042af8575035201143c1846d09fe06e41c980e325e61d9c3c4865d01ae095c0208811121615140f9855d05422294319856a84f30cec9f34277a21613448e5426d86520cd42f040618b8a11dc0304027804e11d2133c2cf0fb2134c2679114839b073413384d309aa4262133cbb520bd073684e90ab09a2418a0cdc1cd16560ca458c418b8316066c85181eb2135066e014820d212d062e850909903e2429a085d0a304c64242061d26f2c62131a053c1090e11029612982551bae030a046c5f52cce153c46a93b680cf01bc410403780be3f3c01b817522990186046826c80bf029413e843f2292453c2e08277006e45340b6817321da430c133807102161eec3eb8279094a4ce4a2a8067006e45340b990c302da43b4085827d014a453c13b843f2292170413387bb0fae09e42529339031601c4025805f26aa4ed43de87f50f3a00b41e280bb05fa0b4417985b311521164a2680610bd60ad48aa96810ada197c9ba81cf06e5019e01b914d02e6430c0b690ed021609f4052914f04ee10fc8a485c104ce1eec3eb8279094a4ce40c5804b00e200b42bb8e8b00da019c89990690336029c38592a684cf09dc05d80a504ce11e4080906884fb451c081827d205109fe03384790516041a13ec0bb037e453a13bc4cd0009091e2a792c881fb599c2d3408da64e09fa030d15108ee122a01bc0a501fa45242208fcf006e01ec0b78169218643b40cd93de806f41a4052914f00c2451c2ce80fd229211047e78037048e02ec0468749252a09f425282f50535091e05280fd229211047e78247229d03f603083f30366001403083f30366029404c806107e606cc26691470176453c07e906900ce3874081902881fb0294266914f0b8203f481490231c3a1eac036930f2266099c13b847722a10186052914f087a110c8a48fcf02d205bc87690c300aa0bec28d806085f702ec4249068814b02948a78fcf03a202ea052d14f017609240f891472292012c03a80a501350bd622e902902de05a486193b521d90a2e993828a85db00449fb42eba00e48fc10d921685d3400c22f8fa485cb376c17642b78dbe1b7415b865a85931cbc1b78801068e500c0da82c9035e2942171cadd0f5201040d889c90a9a2b7a16fc3370c190b6e1b5836901ad0b563cf933109f90b4e45780bd232a1dcc1c383b10f42499c2a6883911ba0dfa160c4c5056a131a15bc66305a90ad62e781c08557012c1c742a78bba15a40f5808285471f14298429da386468c1109164852b16d41118029029a46848de822122bd0a2e208848c8503104424a427f8822124a13ec411288109e6208850e84e310441fe426d88220fea133c4112625041e20883f88113022408342658862041a131c42d020d0986241810684bf10ac08342498852041a043c087020d090621a8106843b141c083421b884a041a106c421020d07d620f810683e3107408341eb8836041a0f4c417020d079e20a810683cb104c08341df8872041a0e8c437020d00a62198106804700a401141c98e2e0d7a027c3a1009d06fe2148624834352542c7418d8b16160a0c4d4c30179060638d871482c30cdc199832d162d055e3f58a6c82a7007445540a3806232a41968ce28063028c018414d884e041a098c6e5017a0ccc3a341278a8a15342ae412586661d82018c0310aaa0f2c09286f1032222541c541258062049417e88bc824b00c415a88b681ab218442382bd0c2d00c605180310321032619687e4818751f40d940a5a7260932051c5190e3215542b340a18a16041a040c723017901a63f783290abd015e15b84d1099e4422014c4ab224a13549254025a1fe0adc26991c88047446490f84d32451001e02b85b7000602042ec88cf001200a4003840f020a00941f8802304f216f4067827d00d21c2c16b831d2c2608740db8511253d008e01280230006015c46780290bb200240828007081e374c05081af0692098c06e40a1800e374c2db8057004a00a400183f1119e17640048105081e)))) (q (q (ReplayFast.packedGroup 6 0x2bc6e5837705a2005c1d780d90262016c06781c50c120134091815d0c661152095c017075e0364098805b015e033c2fb8333024a015c16881272ae61d8c3b4881d10564c5c2a685450cda01a47cd819a824f010434982bb107904961d78131008253cc3d0926b24ce55cc19040d9815e229401040af802e0ebc06780af061207240924017819e005c06c8127018a008409286ab273d049e00b80f781ee086206cc0170432036407bc1af033903661848017817a036403480f7002e07ec06780450aea1cbc485865b0672082c0e586d70d6a194200bc0f701b216140c688cb002e204c39788c681ef036403480bd024e0db407b412781b201a405e81f701ed036605e81af028e0364168952301e103660d780bd028e033c06c85450f4622940938139040604ac48540d9835e013c01880d8819f010432e819f0e5e1c5c09880c503021aec027812d085e1d6c1d5819d0a8a1e8c4658487019e1a1412b87d0825b19743978717018a06040278131025a0672027c6bb009e080caf482d70e261f12096c65d0e2e1cbc02d819f031e01041e480c5107a4e84067812c831f197438b872f033e18bc0ae41818cba1cbc0cf862f0e2e049c09880c502ba01042a6854500d205c61718dcb0515057602d8635005504b62318692824f01043ad83ab11461e3a08cc041010a00ae015805a819f033c1bd81bb04ba0a2206cc0410109016e02d83370a81016e062805b01b20d741d080410262080c45d82d12822013c2a68253040a01a49b781c681b301041d48131018a0cdc2a080d9069e0ccc35b854d041201a206cc419026100ae0ed80c50082036401583c9107a118c349828b066e0824306402b81b204c40ed80c50232372c091802b0a8a1e7a091c54509f90466437802b04f9036e2a480da822f0cdc15a40db88e600ac40640d983b6036406286fb074205e406d814503220ddc168811904e6217c08b815d0b9a5454122802d033e178c2ff40dbabd2566c188936881b303140ed83a10082064406c863f0c760a2c19b815d06ee0b4430682f303ba22d206cc04129c60b7a068d0e92c0a15e42bd8651033d032630b86710a82069424240c5808202bc3ef83ab0eb603149de878e818b21340c880c50192000402080af0eb60eac3ef886b026203e406882830d0a06643a680d9114d0346068817906f6187447e82f120da036c5db825d025903e62a48744818b02bc0628130819302bc09383ab02e221ac09880c90c5e04e43198191109a087c04c8657058e1e543c887cd0fe2146ca7f9535089e053c2d781930a9217dc01787450502043488f40c9815e049c020875b0fa60eaa057c12302e2076c07c80c9015d03e615f82bd01f21a843a640c983b6048c06480f9019e4a4c18440c9826203240b882bb0e9a06a40ed4123808206040db40d985ce03440e3818f0246023c06c4181834605c40c080f903520aec3a641a986120b9c068818f01e60414047884c83470644098861d0191060609880c98a9203220b8c86b109a04c40b8836106ca0a0c1b586f1037a01a20b8c29b035204c402081710fbe1d6c0c0881b2aee1bfc37e8dfb0c5e1a743c7819f0bee1bac2a2866d05aa1e8a0c0c0410eb6501c3ef4171853601040c081a900820cb40d183b102e21e84935926705a6189c76a86ff08fa05a40b691bf1fca1fe48e642d58a2a1b6a093c041024e1f7a169c86b065a12a43e542b790b62222102c549070504c605e814706fe14340988041017a0ee419683370fb600ac2ca85a9107104c605e813083b701040db41a9808206a206cc25303b60812020c04101b2086214dc3ab065a1f2a14cc65b061606ca053c215014d0a2e184833300821d82144c3e505110816102802c84e71b9c1aa835706860a1409742419fd2473c12091d683df4e4c41992b883bf07bc1398f4903be363a139c2410052365a0f7c2731b25078e88d84d32461075619c82b68353213c428875a83471fdc278802b0f9504e61d584870c6610ba093c1410eb503b619b853a81ab03540a68263239d03568dc80292379010614581a901aa064402080d91032152c0ea40d98346067206ac01f01aa06440208139024e068c14d80d91196078c14c82d111e2076c9a680ed03de1cdc01693db038a22fc04e4299827203641ba886f08c622ea0f1c6170ce2118c2a040d5832204e40d180d9043e035416981448273068c09c40d98322010409387dd034601a406c81e303f715343a341e380820ccc52886e481b31f74465861d01a61a5406c944d0e9e0a6418c419d8a9a01a2093c19d0346049a0cec1a300d206742a3879883ab068c034419b85aa1e5a0c0c32d0ee9008601087170cb90086010877300421c5c0e4812511622132092c7170ffe196c19c95c71105008601081fb002e06bc0cd8181298a44fc31780f1024a0ccc39483bb0bf6015c3fd4181802e06bc1844017833606dc018819b030200c438f800d002e066c42d815b218106b642a86b08043195438b8021006206b4184884d08fe075435e41ad80421a7a09bc8830cb5008601081fb10f203c62a287a280431c5c1d781ad0ee603c409b819b00624d640f1913f0c722204010803483f700c40cd81fb043202f43b988a083f702f410c874707aa06020cdc7170352007c0d181ad03f61ddc31e830911a6213202bc5fb05761ca2012c0570049) (q (ReplayFast.packedGroup 6 0x1dc019807501ae011c0ba803b0092026c10f806500ce027c67a8809249209249024065820601da01dc17501ae011c06a829100ee01940f9812f052a037c2dd81fd0ef24b0c01d810300cd00ee01d8f832401037e03b91750065035e0ba804723f207cc06f80d70c9e1fb48e69233045a170c2ce85de808f01dc023817f02e605e2023c047006605243d68045271905260bf817102fe098c0a4417f82fe011c014814d02ea00cc03a809b043e040c820809f19ea2024904417f805205340c0417582ea05fc0c6814d005246820c6d19d04c646a20c0c17321a505fe9c9803282f3434413190de82eb00cc3d9803302ea09249c991aa807716ac135803a82eb00cc9c9919e82e305b488740d581aa09248dd412f825e45fa0aecfa31fa60f048064159abee0b34112415597d6166c5c34145866e010a0a1c21d225504f62a18c0680433f147e082491f91004e0108012825f09248ae403b88ba00ea06bd233239a42846ef91a680cf40fc124904a804302bc0188021002201da010c06722e9004e01880330f820082007c21d001e04ba008c13d0e4e000424b80db03be14e406b83ed0e0e0044009413d87d200fc1f585790bca053a097c21d01ea4842019c033025d02d60278404806702d40148032816b02d40f5814d23e102d68fd81e7242500ce097820d04c647b2009c0b503be004c019413982fe49fa09bc5ad03a904a6094866701e1001e129800704a904d641d91ce826304c409a9237041a485a09ac02903e24882098d249244a07ac91f40d581aa475a097c12f23f247bc0f89200825f04bc90881e9246504be0f28249243d005e0aa8016825b065400b408d811a005a095c2ab002d04a6b34801681fb03f400b41278b4e005a092c247002d030e061801682471cfc00b41198c46005a08bc67f002d04261e8801681f30e1400b40f78a12005a079c40d002d03c6288801681df17d400b40ed88d2005a06ec601002d036e2a7801681b3147c00b40d18a3a005a067c519002d032628b8016818b148c00b40bd8aa2005a057c72d002d029e0d38016813b1c6400b40858ace005a03cc563002d019e03381f880d3040c02ec5d3039e227401a40098ba2002202dc1b5002d01662f4801680af015c02c90090492405a02cc26504be490202bd20b1fea07448fe404f8356005a026c2ad05664a1402c4041808218a2022c1b1002d01062d686da806f4eb40ba967e8063159400b402ba53a50dc9c14021802e15940a7401b82023f6200bc1910036005c0a28031003600ac06280210e2e0a3c44081d3273e04da015c7730056006c00b8041022e0212018c01b0056005c02082a1008a00c40628131070e0a0c02680370d76013c45c87a500ba015cb3285d3033e17dc02d851b0db619b437587e70109016e0228037002e00ac00d8031018a0a84026804f11721e9402e805700e6010404d861b0231015e0ff814f0a3607c40fa8fe8809f1aec02794011fb243a4024937d0a3641e201bc04d005600c400b8037009e03447ec404f9bb61e940d984bb21d100de0268045003600ac00b82a1008202f401b823d0476013c3d28fe900ba470cb32939b0ba6478c32d819f23c2164423b845909221f1c98783ff220a4dbc17b90cd0da605cc8eb404f9172013600d802b0062005c020859701921832018c045002e006c01582a100821c5c0188891056d0116034801b8e5e196c07b872f0056005c1cc857503ee23840d780450036005c05e865d0cde0714528859480370e640fb80450d7206bc3978575253659949ec801b0022041435f80dc808b0cf4392869b063500ae026825b008200ac0228461018a04a40db4045802e051402280f68057013412d80170056015c062402b809a013c12d804500b60b4403c802b01de03cc0dc8377072101e6027805b009a096c02281310f1e0674022804d04b60eac020875b072e05e46e583770f4604bc2c9819f0d3a01e202dc04500d1013e026825b00b602740628461009d0276026819f0c76005c02282850289016e02d804505ba01a600b814480b7005c136405788c209b4027c0c500821cbc3f487610d6e1bdc37c8852809b01343ff80f7018901360268211008a53140988017009e015c465809d0a9203b202bc045298a04c4027805b009a083c10883a10bee005c0208057262e15242a2866d0f72071404e82d902b21b6202bc041103645c416f404f808a531409880f1008a531402682110262232c04e80f8809b013435c863f0c8901361d08057009e013435d8644809b0e8402b804f0cb60abc322804d042a1b4478340578d5e56da027c045298a04c400b809d021216c445c85490a75013640383a1002e010432d82af0562191412586d1080a053a00bc0cf015e005c3b7818d0406013c403824d077a16c40534017802e0ebc06c813100b602bc06785f7009a1ae4105831f0e9604f402b890b05a2036c3e9873d0c5e206c2ed93170a9a19b403486db1f36138c29240db875e016c093812480af02bc026820b002e0ebc06c8131019e187486383330a921c3a026c017075e036409880af019e013430e813511962312026c017075e036409880af00821534034804d0a8a05c400b83af01b204c402d94f30f4249acab780df023101360958017075e0364098854d00d20ccc02b81270286013400b83af01b204c406d805a809b) (ReplayFast.packedGroup 6 0x20a026c03100560314009402b819e0364062802a808f0bbc7d982491f7500ee010831f00ae07841818a7c805f033c062802e8033006400a402f81b251f4018802f04a209a40ad83170f4e1b5a00cc16f002a0bbc0b28fc903e23f0a00ac019002a43640fa90de802b006400a81d121ad00be0198be3289200c4009402d806200bc016403397c600cc017c031005e0794124922a80672f8c018802d821200b492140218042068413281d1221d004e01d8013006607d480c403ba486487410d900a806707c4009402f821247dc0f8920c805b07a490e402ba576101c2bc82ec8033084c7db40178886012c98e94ad0af245d4018865d002e002200ac21b03e23eda004c009020606cc2db800901fe040c9428019002a07d40f89018802b02ec175900b0116022410d90a3239e005491e401980263fe405d82eb237e485484b808b0112005614b85a0802748ac0e88ffe80134a14004847507c216dc37480450002033c09d80830bba07c40088d3f08ee494a008c0f514be151c69d40098002011406c8011050e000406c82f902761774004826114bd004694284090366040419582f905620dc409e40098106177405981e503e207d47d2803f208100060198011000210243e081030012197400c4009802200cc00081030f82102405780188003000403c86dd0012013c0008527017a01e400881032962004c019804b295a16bc296852b008a016c36f80e90d121a4430885ef07020c3c4854009800201e405e801100124ffc080804f02b60054098865b0dba4e0c36282b1005900560048011000202f403c8103005652c2009c0330022012ca5680450012005404d80b500e600bc009802b80561b72009c013063d00be008800927fe00cc02581310cb6058c016c0e50296050a009c5eb0b9e0b0432885ff02a5000604280af0001003e23d847d242205b488a4001802200249ff80130262040402280f3022e000419582b101ca003c10e9081140615346014001822e03cc008800927fe004c09880010066012c080818b0206016c02780190bee16bc23294ad005e14e424d802d1062031c0498073056222e411f402d8c5217bc0558093005a01cc1588043066e08fa00cc01100124ffc14382a70275004e00880090066012c0808103009e004c04d81c3003200eca52944d29fa00b40799285250e193432393f700ba173c13c95e92502056c99695970db500ee00c80330022004c0e1804b01360004081810108ca52b446a849b0126031c151928d01ba193200cc0af0109004e04280af002201cc019804b0202002407992850c9a4fdc009938f0742014a009c01100e601c4047810100b60c8c96c8160801300cc008804b002600640958103001251f49fb94ad049a15e4a52937d0075002606d8033002200640958001105e125c0e1853911aa1144004865701720b0402c40098032232400880330026012c06d882f0136093424b80190256021400081c311aa011c09c81290f6252fc081810100b6013c02286cd2b2e01640738009046a554c0a881870a9a33bc1928cb2808f01bcab88dd28033004c06d8045006600440258047003220bc027809b00020134204824c809b036c417804b027204a43d892a680330044019804b008a011c9fb84d90af200ea009c0450066004402580190026011e24b810e802700cc008804b00e6026c0098203003e00649538207007745d409340198066004402580730136004c1018207003e070c19580db02560214173805b0202040c0168001093e1ed446a845122ea0a1c1538059024e070406182f727ee15f400c82a505521c0c091804c8033195c1bc40138066004406d80130256040c00c8497272613ca00cc0db00964fdca568579294a45d42794013802200cc0258073008a004c26c810f024e07bc27b4013802200cc02580730136036c24b82cb09e6082c8ba40118066004c0828051008a00449fb8579029e4ae4abf807f023900460088033002604143aa812d003201140a7939322c2201c32b821d2102240a008c0330026041407980190eaa013c02d814f0022458440380d30cae039409d8c0d1a7e2b8c3fe8ce2803300cc009810501b6125c000814f03be4f5c00840138066016c07f814f00f6025c00884af01b6000400983e32592015405480190f62232400381608027053c2578123029e12bc0098045023200ea009c14f00f64aec0238fe72062404403d80ff1f46013c01980670026116403e944d201e4e4c07d826f2c324034146859909f20b0a03ec0db006603fc0238fe700ce004c6ca8d93009e235424b947d295a186c146815c802736546c982f90572004c0464067a062011c07f80330022036c7f390111b2a364c019865700fa23542ec84971fb651f4149815c808f053c043808b008e074403384af01fe01ec818809700664e4c00882412492412c8d58f63016e04349234067808e074404580ff029e40c401984af00aa51f49c982412492412c8d5917f04d64ca202ac77d01e1011e045808701fe053c03d8097206200cc7a391cd208e48dc9c991a7016e48d42d7804701c2015438393f708ca04942574047a46a3d1c07f807b012e00cc257808d021a004a01dc0a114ce15346ab4033806601dc01d8047029a00a40809094808f00ec03b80330202042a01dc077006615cc03b80330202429c12490928067))) (q (ReplayFast.packedGroup 6 0x2c82c4017801204040b990ac8023435487381bf2041003e0b990e100174dbc07792fc800b005c07e8011000a003c005909f215a42142e08e070f7e516c98d400b802e03f40268011000a002c0198849059e4692005c01701fa01340088005008a002c8e591a5052208b46ef877b0132040c3c8879b13ba411416180b30501002e00b80fd0015004600b8011001d001600b80fd001e0014008d24d215e48ac268800b88f200ac69f4005802e01342228073038603f400780190016427c847801100d61704030827121661edc04c85d32586172c7c180048017006400b804d088a01cc0e1880301fa026402780450036002c424801d22de16dc39d85d30cb636ec917401d84720f045b180e31509002e04f800f00c6013444391cb020e262c56a8a5b04fe1edc09f80b10015006e026809900e6070c00b80fd0066212401786492736001414683c080330064081901e8033005c42481032089005e026800f087e040c0b68015a476481c92681bf209d004685684d1213d003e8918009001e053c88d912f02022124832400fa25e00540089113087e003a00ad12f0052002489540118042040c81281bf225d003e01b8fcb22460744064800f285e43f2007d12303a210f488980ad2215001e00480010132001a001c003001200440a74003809e00ac00a804d0022002422283d90006024401f800f008a00640ad829f0072044c02d801701ee193200bc017028a1b8c05e853908a2075a00cc21f0022000c00a8009009a11141eb800f0032006c01283670d3a116414087c7261e007428082e31a76301c07b95111ab100768eb91c102020614843401b88b2087c01a8ddb00de055a00cd39b004a011453685471a9d003e0808003002a087c0268009002211141eb801901220f64401800f02b6016c00d8501003a16d407b8ddb0c9a180c02980e90bb5007610f929b0b920cdc07b80428033011460682bd19c6046c0ab400f843e0064007939b0486008a007c44507ae03dc02d864d003614048d685c9001e300200dc17b19b5006610f81cd273608a200bd1d323c2471c424908a802b000c10f8011002a0364064801928fa005c9cd88b88033032401640158002040c008821f088a0f6440180db0006040404880151bb6004c08c801b0a5e127ca5281770031006e27988b8802b036c00d81150079000e00e821f000619dc6ed804b117201cc009809a8007016c00e8101002a0f64001801f066e0cbc640401f85620e8428140158096087c000809b01b201cca3e88b88007024401f82e70c1e00741ec84430022093c01d8031002a009c10f801d05ce183c1d080030022110c1ec8091007e00ec03484590b6a088c08080050472088414e9083235e133c13f401580220074173844307b2183c10f8091007e093c01d801f02b654dc9c7803100b6040400a833719c500561338023039a0054116884921f500ee06d849f29fa03ac02c4031803a0f6403482e70c1e007c01d815b07420444018831a8007000cac590b11bb500d608080348077040400e8443002200c401283d9043e0a3422c8041055200d46ed80d3003616ec09a8047007609c413f87bf28b60122023c04723850126275820120fd011e118918e808300742218011004a087c1ec845900d20ab412c8ddb006b017c111884104fe0a74113918e806300741ec824f004f173c01a92b108a24fca00ec04d002200242224011809a00c41ec801d0022010401a8451043e011c1eb843d07b2064c1ed8049285e1e9417380268093087c23885f71706011c89d9469020a011442a943d01b604343da81ad0266059c0b58fae8083087c0188047002217647e64031802200c42ec88b88063013400e8475006200442c6877f08de114423a821f00123c0c45c815f0d760102018c01d009a00c41ec80510bb20122028c03508a218aa024c21f0062011c0088fcc8063007400884752c3e22e200ec1030092004402680c1019a00c403b83d707b2119c23580270cba195ca1780790ba2366c00e4031809a012421e803111ce0a6432e4049809a040c028804d0022034c02d8103043e01dc16283d908ce013c0608027285e51a407f815902aa0ac42e88331265608540d681210029009e06d95650806064c36a401b806a1dfcb3c40118006013410f805b00ae013c013806f008a034c00d82330bce01d421f804900aa09d413d944728de14a422980cb0efe0c2c08080850802175410f87a500ba0c7c182936f066e010c0a380110a9a0b2202ec09d0759009e6ed84db00ed006e026821f01a6009c119877f0616176400d82b080af01342208051819250bc028405585ca10fc2fc4053806a180c0f64051806208ba026c0090001011e03a9262807f05f411b401d83264a7c01a801d08a24f4201dc06d00d643e2019c27723bd00be0f192228057002400980008043002401b4019820604040ec400780ee001c0a74013815e1974004813701f1004682b81732151002606280cf0012004406c8033004206cc6eb816502d2011c022804f2afe23bc0094011819e222c0084015900a32a40a08ae2802702947ec803a802303140168009818a03640158009007e587439c8015003202fc053802e80130024018802b018a036410b804b00250026018802b018a0364a3e805b009a4c742d780450012598c08180ed018a036409d80a30022) (q (ReplayFast.packedGroup 4 0x11400040058006016c0228014800701340098005008a0134006876d13c20cb400188cb09950036002804514ce00140228333030e06242a28a76800b00140068619031221ea006c00700560cdc2a68b7880030624040800d00023efa005c005009a03441eb844f0002040c3768182800b00240158045009a00141eb800b14ce002c0158045009e273400585450056011453b8005078a01341eb800b0a8a003c008802b07a6062433680192c8e140400b4019808a29b200bc0450ec61f3c08f84b08023016c022804f138a051c51b80dd0a0228fc46087630f9e0f4c0c4866d0b3e12c2007c54500b600442a2800b0056011400780dd14ed003e005802b008a013c0a8800f10b100560158a3a801f0b9c026800507b20f6c00a87b1020603fcab28193001d0056a2684710f62065c36494e88017151c02d800b009a00141eb802b19b5004608c8146801f036c026810308ce1e1c107882c80170cdc026800507ae00ac003854716d50016032847480030024002923b2cea0014004923b008a013c0008095001d00160048001012a01140278101000a002c00890e702e64932008c00900020254022804f0202001400580170206004400c843f02e6005200cc84902e6488a008c011109210fc86d401780120404022804f000202548528005002e) (ReplayFast.packedGroup 1 0x4d00260004022805b1476001c11540018002152c17c40018006016c00081470a9a0012000c0090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38904 : (runProg 6 (evenMask 217) (s38904,get4 s38904 0) p38904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h46 h56 h64 h72 h76 h80 h88 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38904 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R Z6856 u104 104),(R u1 Z3 1)⟩,⟨Z962,Z5106,(R Z7748 u116 116),Z962⟩,⟨Z1799,(R (R Z5562 u56 56) u103 103),Z1799,Z1799⟩,⟨(R Z2756 u56 56),Z6132,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),Z4199,Z7100,(R u65 Z130 65)⟩,⟨Z1140,Z5198,Z1140,Z1140⟩,⟨(R (R Z2003 u37 37) u47 47),(R Z5659 u56 56),(R (R Z2003 u37 37) u47 47),(R (R Z2003 u37 37) u47 47)⟩,⟨(R u124 Z2976 124),Z6286,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4429,(R (R Z7335 u88 88) u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u28 Z1369 28),Z5322,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u12 Z2246 12),(R Z5763 u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z6492 u64 64) u88 88),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z671,Z4616,Z7547,Z671⟩,⟨Z1552,Z5422,Z1552,Z1552⟩,⟨(R u113 Z2510 113),Z5980,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,(R (R Z6672 u64 64) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R Z6916 u64 64),(R u65 Z27 65)⟩,⟨Z990,Z5126,Z7778,Z990⟩,⟨Z1826,Z5592,Z1826,Z1826⟩,⟨Z2778,Z6170,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z4258,(R Z7145 u104 104),(R u65 Z221 65)⟩,⟨Z1174,Z5242,Z1174,Z1174⟩,⟨(R u109 Z2128 109),(R Z5685 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3015,(R Z6380 u116 116),Z3015,Z3015⟩⟩,⟨⟨Z478,Z4470,(R Z7375 u104 104),Z478⟩,⟨(R Z1411 u92 92),Z5345,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 Z2282 124),Z5797,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3301 124),Z6564,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z776,Z4667,(R Z7591 u116 116),Z776⟩,⟨(R u93 Z1590 93),Z5449,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6016,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,(R Z6723 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4144,(R Z6995 u116 116),(R u1 Z44 1)⟩,⟨(R u28 Z1006 28),Z5148,(R (R Z7806 u104 104) u116 116),(R u28 Z1006 28)⟩,⟨Z1853,Z5615,Z1853,Z1853⟩,⟨Z2822,(R Z6210 u116 116),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z277 72),Z4296,(R Z7187 u64 64),(R u72 Z277 72)⟩,⟨(R Z1222 u8 8),Z5267,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2182,(R Z5717 u103 103),Z2182,Z2182⟩,⟨Z3041,(R Z6418 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z518 12),(R Z4539 u56 56),Z7497,(R u12 Z518 12)⟩,⟨(R u93 Z1487 93),(R Z5365 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u46 (R u45 Z2333 45) 46),(R Z5826 u103 103),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3333,(R Z6598 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4731,(R Z7653 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5492,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6052,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3656,Z6769,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4167,Z7061,(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),(R Z5170 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u46 Z1941 46),Z5636,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u49 Z2895 49),(R Z6248 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z314,Z4352,(R (R Z7271 u64 64) u104 104),Z314⟩,⟨(R u28 Z1322 28),Z5298,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2223,Z5738,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6456 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z564,(R Z4574 u56 56),(R Z7531 u104 104),Z564⟩,⟨(R u29 Z1504 29),Z5389,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2468 80),(R Z5858 u56 56),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3460,(R Z6630 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z926,(R Z5084 u56 56),(R (R Z7674 u88 88) u116 116),Z926⟩,⟨Z1755,(R Z5528 u56 56),Z1755,Z1755⟩,⟨(R Z2651 u56 56),Z6088,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3762,(R Z6819 u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3843,(R Z6861 u104 104),(R u1 Z8 1)⟩,⟨Z970,Z5110,(R Z7755 u116 116),Z970⟩,⟨(R Z1813 u103 103),Z5570,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2763,(R Z6140 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z156 12),Z4211,(R (R Z7112 u88 88) u116 116),(R u12 Z156 12)⟩,⟨(R Z1145 u88 88),(R Z5204 u56 56),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2041,Z5667,Z2041,Z2041⟩,⟨(R u124 Z2984 124),Z6352,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4442,(R Z7341 u88 88),(R u1 Z408 1)⟩,⟨Z1380,Z5330,Z1380,Z1380⟩,⟨(R u12 Z2255 12),Z5773,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3260,(R Z6540 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u80 Z708 80),(R Z4624 u103 103),(R (R Z7556 u64 64) u116 116),(R u80 Z708 80)⟩,⟨(R u29 Z1556 29),Z5431,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),Z5992,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3540,Z6680,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R Z6947 u88 88),(R u65 Z31 65)⟩,⟨(R u28 Z994 28),Z5133,(R Z7785 u116 116),(R u28 Z994 28)⟩,⟨Z1830,Z5598,Z1830,Z1830⟩,⟨Z2782,Z6182,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z233 65),Z4273,Z7154,(R u65 Z233 65)⟩,⟨Z1192,Z5248,Z1192,Z1192⟩,⟨Z2150,(R Z5694 u56 56),Z2150,Z2150⟩,⟨(R Z3023 u60 60),Z6388,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z502,(R Z4500 u56 56),Z7380,Z502⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5350,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2319 109),(R Z5803 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3305,(R Z6572 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4679 u56 56),(R (R Z7606 u104 104) u116 116),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1594 93),(R Z5460 u56 56),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z6024,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3620,Z6735,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4149,(R Z7011 u104 104),(R u65 Z64 65)⟩,⟨Z1018,Z5152,(R Z7819 u116 116),Z1018⟩,⟨(R (R Z1867 u104 104) u116 116),Z5619,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2835,Z6218,Z2835,Z2835⟩⟩,⟨⟨(R u72 Z284 72),Z4306,(R Z7209 u116 116),(R u72 Z284 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5275,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2187 u110 110),(R Z5721 u56 56),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3045,(R Z6426 u116 116),Z3045,Z3045⟩⟩,⟨⟨Z550,Z4548,(R Z7503 u88 88),Z550⟩,⟨(R u93 Z1491 93),Z5373,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u46 (R u45 Z2337 45) 46),(R (R Z5833 u56 56) u103 103),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3352,(R (R Z6606 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z894,Z5066,(R Z7658 u88 88),Z894⟩,⟨Z1729,Z5501,Z1729,Z1729⟩,⟨(R u49 Z2589 49),Z6064,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3690,(R Z6773 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4172,(R Z7083 u88 88),(R u1 Z102 1)⟩,⟨Z1101,Z5176,Z1101,Z1101⟩,⟨Z1960,Z5641,Z1960,Z1960⟩,⟨(R u113 Z2934 113),Z6260,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4386,Z7285,(R Z323 u8 8)⟩,⟨Z1350,Z5305,Z1350,Z1350⟩,⟨Z2230,(R Z5743 u56 56),Z2230,Z2230⟩,⟨Z3158,(R (R Z6464 u88 88) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4584,Z7535,(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1509 29),(R Z5395 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),(R Z5865 u56 56),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3465,Z6640,Z3465,Z3465⟩⟩,⟨⟨Z930,Z5092,(R (R Z7684 u64 64) u88 88),Z930⟩,⟨Z1759,Z5537,Z1759,Z1759⟩,⟨(R u49 Z2682 49),(R Z6100 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3767,(R (R Z6823 u88 88) u116 116),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3855,Z6865,(R u65 Z19 65)⟩,⟨Z980,Z5117,(R Z7769 u104 104),Z980⟩,⟨Z1818,(R Z5577 u56 56),Z1818,Z1818⟩,⟨Z2770,Z6150,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z174 72),Z4231,(R Z7129 u104 104),(R u72 Z174 72)⟩,⟨Z1154,(R Z5218 u56 56),Z1154,Z1154⟩,⟨(R (R Z2054 u8 8) u56 56),Z5673,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u124 Z2988 124),Z6364,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4452,(R Z7356 u116 116),(R u65 Z446 65)⟩,⟨Z1402,Z5335,Z1402,Z1402⟩,⟨Z2269,Z5782,Z2269,Z2269⟩,⟨Z3292,(R Z6548 u116 116),Z3292,Z3292⟩⟩,⟨⟨Z724,(R (R Z4636 u56 56) u103 103),(R (R Z7570 u88 88) u104 104),Z724⟩,⟨(R u29 Z1566 29),Z5436,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),(R Z6000 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3547,(R Z6688 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4126,(R Z6953 u116 116),(R u1 Z36 1)⟩,⟨(R u28 Z998 28),Z5139,(R Z7796 u64 64),(R u28 Z998 28)⟩,⟨Z1834,Z5603,Z1834,Z1834⟩,⟨Z2801,Z6194,Z2801,Z2801⟩⟩,⟨⟨Z265,Z4280,Z7165,Z265⟩,⟨(R Z1197 u88 88),Z5253,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2160 u41 41),Z5701,(R Z2160 u41 41),(R Z2160 u41 41)⟩,⟨(R u124 Z3030 124),(R Z6398 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4519,Z7390,(R Z506 u76 76)⟩,⟨(R u28 Z1424 28),(R Z5355 u103 103),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2323 109),Z5810,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3314,(R Z6580 u116 116),Z3314,Z3314⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4695 u56 56),(R (R Z7622 u64 64) u116 116),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5468,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6032,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,(R Z6752 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4154,Z7029,(R u65 Z68 65)⟩,⟨(R (R Z1039 u92 92) u116 116),Z5160,(R Z7835 u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R u109 Z1905 109),(R Z5625 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2839 u103 103),Z6228,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z288 72),Z4318,(R Z7249 u104 104),(R u72 Z288 72)⟩,⟨(R u93 Z1281 93),Z5283,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,(R Z5726 u103 103),Z2198,Z2198⟩,⟨(R u124 Z3084 124),Z6434,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z556,Z4556,(R Z7508 u88 88),Z556⟩,⟨(R u93 Z1495 93),Z5377,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),(R Z5843 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,(R Z6614 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z907,Z5073,(R (R Z7662 u88 88) u104 104),Z907⟩,⟨Z1735,Z5516,Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R Z6072 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3719,(R Z6798 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4182,Z7088,(R u65 Z116 65)⟩,⟨Z1112,(R Z5183 u56 56),Z1112,Z1112⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5648 u56 56),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2953,Z6268,Z2953,Z2953⟩⟩,⟨⟨(R u72 Z331 72),Z4395,Z7311,(R u72 Z331 72)⟩,⟨(R Z1354 u92 92),Z5313,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2236,(R Z5749 u56 56),Z2236,Z2236⟩,⟨(R Z3205 u110 110),(R (R Z6472 u88 88) u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u12 Z580 12),Z4595,(R Z7539 u104 104),(R u12 Z580 12)⟩,⟨(R u93 Z1529 93),Z5406,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),Z5958,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3491,(R Z6654 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z934,Z5096,(R Z7735 u116 116),Z934⟩,⟨Z1763,(R Z5543 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2719 113),Z6108,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3795,Z6841,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R (R Z6873 u64 64) u116 116),(R u65 Z23 65)⟩,⟨Z985,Z5121,(R Z7773 u104 104),Z985⟩,⟨Z1822,Z5587,Z1822,Z1822⟩,⟨Z2774,Z6162,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z186 72),Z4247,Z7138,(R u72 Z186 72)⟩,⟨Z1160,Z5238,Z1160,Z1160⟩,⟨(R u109 Z2115 109),Z5678,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,(R Z6372 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z466,Z4463,(R Z7364 u116 116),Z466⟩,⟨(R Z1407 u92 92),Z5341,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 Z2274 124),(R Z5791 u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3296 124),Z6556,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4655,(R (R Z7577 u64 64) u88 88),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1580 93),Z5441,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2523 49),(R Z6008 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,Z6704,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4136,(R Z6975 u88 88),(R u1 Z40 1)⟩,⟨Z1002,Z5143,(R Z7801 u104 104),Z1002⟩,⟨Z1838,Z5610,Z1838,Z1838⟩,⟨Z2815,(R Z6202 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z270 u8 8),Z4288,Z7179,(R Z270 u8 8)⟩,⟨Z1202,Z5259,Z1202,Z1202⟩,⟨Z2171,Z5712,Z2171,Z2171⟩,⟨(R u124 Z3034 124),Z6410,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z510,Z4531,(R Z7493 u104 104),Z510⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5359 u56 56),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z5818 u103 103),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3320,Z6588,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4707,(R (R Z7644 u88 88) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5476,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2574 u116 116),Z6040,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3645,Z6757,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z4160 u103 103),(R Z7052 u64 64),Z88⟩,⟨(R u93 Z1070 93),(R Z5165 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,(R Z5630 u103 103),Z1924,Z1924⟩,⟨(R (R Z2890 u88 88) u104 104),Z6240,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z292,Z4336,(R Z7259 u116 116),Z292⟩,⟨(R u93 Z1293 93),(R (R Z5288 u56 56) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2212 u41 41) u47 47),Z5733,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6442,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4564,Z7522,(R Z560 u76 76)⟩,⟨(R u93 Z1499 93),Z5383,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),(R Z5849 u56 56),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3432,(R Z6622 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z922,(R Z5080 u103 103),(R Z7668 u88 88),Z922⟩,⟨Z1750,Z5522,Z1750,Z1750⟩,⟨(R u113 Z2617 113),(R Z6080 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3756,(R Z6806 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4187,Z7092,(R u65 Z126 65)⟩,⟨Z1127,(R Z5189 u56 56),Z1127,Z1127⟩,⟨Z1984,Z5654,Z1984,Z1984⟩,⟨(R Z2970 u60 60),Z6276,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z343,Z4414,(R Z7320 u88 88),Z343⟩,⟨Z1358,Z5318,Z1358,Z1358⟩,⟨Z2240,(R Z5757 u56 56),Z2240,Z2240⟩,⟨(R Z3209 u110 110),(R Z6482 u88 88),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4607 u56 56),(R Z7543 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5413 u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),Z5968,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,(R Z6662 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z957,Z5101,(R Z7741 u104 104),Z957⟩,⟨Z1787,Z5554,Z1787,Z1787⟩,⟨Z2742,Z6120,Z2742,Z2742⟩,⟨Z3811,(R Z6848 u104 104),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R (R Z6857 u104 104) u116 116),(R u1 Z4 1)⟩,⟨Z967,(R Z5107 u103 103),Z7749,Z967⟩,⟨Z1800,(R Z5564 u103 103),Z1800,Z1800⟩,⟨(R Z2757 u56 56),Z6134,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z139,Z4202,(R Z7101 u116 116),Z139⟩,⟨(R Z1142 u88 88),Z5199,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2031,Z5661,Z2031,Z2031⟩,⟨Z2978,Z6288,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4430,(R Z7336 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u28 Z1370 28),Z5326,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2247,(R (R Z5764 u56 56) u103 103),Z2247,Z2247⟩,⟨Z3242,Z6534,Z3242,Z3242⟩⟩,⟨⟨Z688,Z4619,(R Z7553 u116 116),Z688⟩,⟨Z1553,(R Z5423 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R Z5982 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,Z6674,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z6918,(R u65 Z28 65)⟩,⟨(R u28 Z991 28),Z5127,(R Z7781 u64 64),(R u28 Z991 28)⟩,⟨Z1827,Z5593,Z1827,Z1827⟩,⟨Z2779,Z6172,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z226 65),Z4262,(R (R Z7146 u104 104) u116 116),(R u65 Z226 65)⟩,⟨Z1186,(R Z5243 u56 56),Z1186,Z1186⟩,⟨Z2133,(R Z5689 u56 56),Z2133,Z2133⟩,⟨Z3018,Z6382,Z3018,Z3018⟩⟩,⟨⟨Z491,Z4471,(R (R Z7376 u64 64) u104 104),Z491⟩,⟨Z1412,Z5346,Z1412,Z1412⟩,⟨(R u124 Z2285 124),(R Z5798 u56 56),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3302 124),(R Z6566 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4668,(R Z7599 u116 116),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1591 93),(R Z5450 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),Z6018,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,Z6724,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,Z7004,(R u1 Z45 1)⟩,⟨(R u28 Z1007 28),(R Z5149 u103 103),(R (R (R Z7807 u64 64) u104 104) u116 116),(R u28 Z1007 28)⟩,⟨Z1859,Z5616,Z1859,Z1859⟩,⟨Z2828,(R Z6212 u116 116),Z2828,Z2828⟩⟩,⟨⟨Z281,(R Z4297 u56 56),(R Z7203 u88 88),Z281⟩,⟨(R (R Z1224 u8 8) u56 56),Z5268,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2183 u110 110),Z5718,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3042,(R Z6420 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z519 12),(R Z4540 u56 56),Z7498,(R u12 Z519 12)⟩,⟨(R u93 Z1488 93),Z5366,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u46 (R u45 Z2334 45) 46),(R (R Z5828 u56 56) u103 103),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3335,(R Z6600 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5058,(R (R Z7654 u88 88) u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5495 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6054 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3680,Z6770,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4168,Z7066,(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),Z5172,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,Z5637,Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z6254,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z320,(R Z4354 u56 56),Z7274,Z320⟩,⟨(R u28 Z1323 28),(R Z5299 u56 56),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2224,(R Z5739 u56 56),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6458 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4575 u56 56),Z7532,(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),(R Z5391 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2471 80),(R Z5859 u56 56),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3462,(R Z6632 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z927,Z5086,(R (R Z7676 u88 88) u116 116),Z927⟩,⟨Z1756,Z5530,Z1756,Z1756⟩,⟨(R Z2652 u60 60),Z6092,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3763,(R Z6820 u88 88),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3849,(R (R Z6862 u64 64) u104 104),(R u1 Z11 1)⟩,⟨Z971,(R Z5111 u56 56),(R Z7757 u116 116),Z971⟩,⟨(R Z1814 u103 103),Z5572,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2764,Z6142,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z161 12),Z4216,(R Z7114 u88 88),(R u12 Z161 12)⟩,⟨(R Z1147 u88 88),Z5209,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2051 u56 56),Z5670,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u124 Z2985 124),(R Z6354 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4443,(R (R Z7342 u64 64) u88 88),(R u65 Z434 65)⟩,⟨Z1386,Z5331,Z1386,Z1386⟩,⟨(R u12 Z2257 12),Z5777,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3261,Z6542,Z3261,Z3261⟩⟩,⟨⟨(R u80 Z709 80),(R Z4625 u103 103),Z7559,(R u80 Z709 80)⟩,⟨(R u29 Z1557 29),Z5433,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),Z5994,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3542,Z6682,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,Z6950,(R u65 Z32 65)⟩,⟨Z995,(R Z5134 u56 56),(R (R Z7786 u64 64) u116 116),Z995⟩,⟨Z1831,Z5599,Z1831,Z1831⟩,⟨Z2783,Z6184,Z2783,Z2783⟩⟩,⟨⟨Z244,Z4274,Z7156,Z244⟩,⟨Z1193,Z5249,Z1193,Z1193⟩,⟨Z2151,Z5696,Z2151,Z2151⟩,⟨(R u124 Z3026 124),Z6390,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z503,Z4508,(R Z7382 u64 64),Z503⟩,⟨(R u28 Z1418 28),Z5352,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2320 109),Z5805,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3306,Z6574,Z3306,Z3306⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4680 u56 56),(R Z7612 u116 116),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1595 93),Z5462,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),(R Z6026 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,(R Z6742 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4150,(R Z7016 u116 116),(R u65 Z65 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5156,(R Z7821 u116 116),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1868 u116 116),Z5620,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2836 u103 103),Z6220,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z285 72),Z4310,(R Z7231 u88 88),(R u72 Z285 72)⟩,⟨Z1254,Z5278,Z1254,Z1254⟩,⟨(R Z2188 u110 110),Z5723,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3051,(R Z6428 u116 116),Z3051,Z3051⟩⟩,⟨⟨Z551,Z4551,(R (R Z7504 u88 88) u104 104),Z551⟩,⟨(R u93 Z1492 93),(R Z5374 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u46 (R u45 Z2338 45) 46),(R (R Z5834 u56 56) u103 103),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3353,(R (R Z6608 u104 104) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z904,Z5068,(R (R Z7659 u64 64) u88 88),Z904⟩,⟨Z1730,Z5502,Z1730,Z1730⟩,⟨(R u49 Z2590 49),Z6066,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3691,(R Z6778 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4174 u56 56),Z7085,(R u1 Z103 1)⟩,⟨Z1107,Z5177,Z1107,Z1107⟩,⟨Z1969,(R Z5643 u56 56),Z1969,Z1969⟩,⟨Z2942,(R Z6262 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R Z325 u8 8),Z4388,Z7307,(R Z325 u8 8)⟩,⟨Z1351,Z5306,Z1351,Z1351⟩,⟨Z2232,Z5745,Z2232,Z2232⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6466 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4588,Z7536,(R u12 Z574 12)⟩,⟨(R u29 Z1510 29),(R Z5399 u56 56),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2491 49),Z5868,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3467,Z6644,Z3467,Z3467⟩⟩,⟨⟨Z931,Z5093,(R (R Z7687 u64 64) u88 88),Z931⟩,⟨Z1760,(R Z5538 u56 56),Z1760,Z1760⟩,⟨(R u113 Z2708 113),Z6102,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3774,(R (R Z6828 u64 64) u88 88),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3857,(R Z6868 u64 64),(R u65 Z20 65)⟩,⟨Z981,Z5118,(R (R Z7770 u104 104) u116 116),Z981⟩,⟨Z1819,Z5579,Z1819,Z1819⟩,⟨Z2771,Z6152,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z179 72),Z4235,Z7130,(R u72 Z179 72)⟩,⟨Z1155,Z5226,Z1155,Z1155⟩,⟨(R (R Z2055 u8 8) u56 56),Z5674,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2989,Z6366,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),(R Z4455 u56 56),(R Z7361 u64 64),(R u65 Z447 65)⟩,⟨Z1403,(R Z5336 u56 56),Z1403,Z1403⟩,⟨Z2270,(R Z5784 u56 56),Z2270,Z2270⟩,⟨Z3293,Z6550,Z3293,Z3293⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z4643 u103 103),(R Z7571 u88 88),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1567 29),Z5437,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2520 113),Z6002,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3548,Z6694,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4128,(R Z6958 u64 64),(R u1 Z37 1)⟩,⟨Z999,(R Z5140 u103 103),(R (R Z7797 u104 104) u116 116),Z999⟩,⟨Z1835,(R Z5604 u56 56),Z1835,Z1835⟩,⟨Z2807,Z6196,Z2807,Z2807⟩⟩,⟨⟨Z267,(R Z4281 u103 103),(R Z7169 u64 64),Z267⟩,⟨(R Z1198 u88 88),(R Z5254 u56 56),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2164,(R Z5703 u56 56),Z2164,Z2164⟩,⟨(R u124 Z3031 124),(R Z6400 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4520,(R Z7489 u88 88),(R Z507 u76 76)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5356,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2324 109),(R Z5812 u56 56),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z6582,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z819 80),(R Z4696 u56 56),Z7625,(R u80 Z819 80)⟩,⟨(R u80 Z1642 80),(R Z5469 u56 56),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2556 113),Z6034,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3641,Z6754,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4155,Z7037,(R u65 Z69 65)⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R Z5161 u56 56),(R (R Z7839 u64 64) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨(R u109 Z1906 109),(R Z5626 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2868,(R Z6230 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u72 Z289 72),Z4327,(R Z7251 u116 116),(R u72 Z289 72)⟩,⟨(R u93 Z1286 93),Z5284,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,(R Z5727 u103 103),Z2199,Z2199⟩,⟨(R u124 Z3090 124),Z6436,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z557,(R Z4558 u103 103),(R Z7509 u88 88),Z557⟩,⟨(R u93 Z1496 93),(R Z5378 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z5845,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3375,(R Z6616 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z908,Z5075,(R (R Z7663 u88 88) u104 104),Z908⟩,⟨Z1736,(R Z5517 u56 56),Z1736,Z1736⟩,⟨(R u113 Z2614 113),Z6074,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3722,Z6799,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4183,(R Z7089 u116 116),(R u65 Z117 65)⟩,⟨Z1114,Z5185,Z1114,Z1114⟩,⟨(R Z1975 u110 110),(R Z5649 u56 56),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2965,(R Z6270 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z332 72),Z4403,(R Z7312 u104 104),(R u72 Z332 72)⟩,⟨(R Z1355 u92 92),Z5314,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2237,Z5752,Z2237,Z2237⟩,⟨Z3206,(R Z6474 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4596,(R (R Z7540 u104 104) u116 116),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1530 93),(R Z5408 u56 56),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2499 49),Z5960,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3495,(R Z6656 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z936,Z5097,Z7738,Z936⟩,⟨Z1765,Z5546,Z1765,Z1765⟩,⟨(R u113 Z2720 113),Z6114,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3797,(R Z6842 u116 116),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,Z6876,(R u65 Z24 65)⟩,⟨Z986,Z5122,(R Z7774 u104 104),Z986⟩,⟨Z1823,Z5588,Z1823,Z1823⟩,⟨Z2775,Z6164,Z2775,Z2775⟩⟩,⟨⟨(R Z191 u76 76),Z4253,(R Z7139 u116 116),(R Z191 u76 76)⟩,⟨Z1165,(R Z5239 u103 103),Z1165,Z1165⟩,⟨(R u109 Z2116 109),(R Z5681 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2997,Z6374,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z471 12),Z4464,(R Z7369 u64 64),(R u12 Z471 12)⟩,⟨(R Z1408 u92 92),Z5342,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 Z2276 124),(R (R Z5792 u56 56) u103 103),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3297 124),Z6558,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4656,Z7588,(R u80 Z755 80)⟩,⟨(R u93 Z1581 93),Z5443,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z6010,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,(R Z6706 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4138,(R (R Z6976 u88 88) u116 116),(R u1 Z41 1)⟩,⟨(R u28 Z1003 28),(R Z5144 u56 56),(R (R Z7802 u64 64) u104 104),(R u28 Z1003 28)⟩,⟨Z1840,Z5611,Z1840,Z1840⟩,⟨Z2817,(R Z6204 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z271 u8 8),Z4290,(R Z7180 u104 104),(R Z271 u8 8)⟩,⟨Z1203,Z5263,Z1203,Z1203⟩,⟨Z2176,(R Z5713 u56 56),Z2176,Z2176⟩,⟨(R u124 Z3035 124),Z6412,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4535,Z7494,(R Z511 u76 76)⟩,⟨(R u93 Z1484 93),Z5361,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u46 (R u45 Z2330 45) 46),(R (R Z5819 u56 56) u103 103),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3325,Z6592,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4715 u56 56),(R Z7645 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5477 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6046,Z2575,Z2575⟩,⟨Z3647,(R Z6758 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4163,Z7054,(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R Z5166 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,Z5632,Z1936,Z1936⟩,⟨(R (R (R Z2891 u88 88) u104 104) u116 116),Z6242,(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z293,(R Z4340 u103 103),(R Z7264 u64 64),Z293⟩,⟨(R u93 Z1299 93),Z5293,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2215 u41 41) u47 47),(R Z5734 u56 56),(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨(R u124 (R (R Z3102 u92 92) u116 116) 124),Z6444,(R u124 (R (R Z3102 u92 92) u116 116) 124),(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4565,(R Z7523 u104 104),(R Z561 u76 76)⟩,⟨Z1500,Z5385,Z1500,Z1500⟩,⟨(R Z2433 u103 103),Z5852,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3434,(R Z6624 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z923,Z5081,(R Z7669 u88 88),Z923⟩,⟨Z1751,(R Z5524 u103 103),Z1751,Z1751⟩,⟨(R Z2626 u116 116),Z6082,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3758,Z6811,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4188,Z7093,(R u65 Z127 65)⟩,⟨Z1128,Z5192,Z1128,Z1128⟩,⟨Z1987,(R Z5655 u103 103),Z1987,Z1987⟩,⟨(R Z2972 u60 60),Z6278,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4415,Z7323,(R Z352 u103 103)⟩,⟨(R Z1359 u92 92),(R Z5319 u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2241,Z5759,Z2241,Z2241⟩,⟨Z3211,(R Z6484 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4608 u56 56),(R Z7544 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5414 u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),Z5974,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,(R Z6664 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z958,Z5102,(R (R Z7742 u104 104) u116 116),Z958⟩,⟨Z1788,(R Z5555 u56 56),Z1788,Z1788⟩,⟨Z2743,(R Z6122 u88 88),Z2743,Z2743⟩,⟨Z3813,Z6849,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R Z6858 u104 104),(R u1 Z5 1)⟩,⟨Z968,Z5108,Z7750,Z968⟩,⟨Z1811,Z5567,Z1811,Z1811⟩,⟨(R Z2760 u56 56),Z6136,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z141,Z4203,(R Z7106 u64 64),Z141⟩,⟨(R Z1143 u88 88),Z5202,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2032,(R Z5664 u103 103),Z2032,Z2032⟩,⟨Z2979,(R Z6292 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4432,(R (R Z7337 u88 88) u116 116),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1374,Z5327,Z1374,Z1374⟩,⟨(R u12 Z2249 12),Z5768,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3258,Z6536,Z3258,Z3258⟩⟩,⟨⟨(R u46 Z689 46),Z4620,(R Z7554 u116 116),(R u46 Z689 46)⟩,⟨(R u29 Z1554 29),Z5426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R Z5984 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,Z6676,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R Z6931 u64 64),(R u65 Z29 65)⟩,⟨Z992,Z5128,(R Z7783 u116 116),Z992⟩,⟨Z1828,(R Z5594 u56 56),Z1828,Z1828⟩,⟨Z2780,Z6178,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z227 65),Z4266,(R (R Z7151 u64 64) u104 104),(R u65 Z227 65)⟩,⟨Z1187,Z5245,Z1187,Z1187⟩,⟨Z2136,Z5691,Z2136,Z2136⟩,⟨(R Z3020 u60 60),Z6384,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z492,Z4479,(R Z7377 u116 116),Z492⟩,⟨(R u28 Z1414 28),Z5347,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2290 u76 76),Z5800,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3303 124),(R Z6568 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4671,(R Z7604 u64 64),(R u80 Z806 80)⟩,⟨(R u93 Z1592 93),Z5454,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),Z6020,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3617,(R Z6725 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4147,(R Z7008 u64 64),(R u65 Z62 65)⟩,⟨Z1008,Z5150,(R Z7810 u104 104),Z1008⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5617 u103 103),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2831,Z6214,Z2831,Z2831⟩⟩,⟨⟨Z282,(R Z4298 u56 56),Z7206,Z282⟩,⟨(R (R Z1225 u8 8) u56 56),Z5271,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2184 u110 110),Z5719,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3043,Z6422,Z3043,Z3043⟩⟩,⟨⟨(R u12 Z522 12),Z4546,(R Z7500 u64 64),(R u12 Z522 12)⟩,⟨(R u93 Z1489 93),Z5368,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u46 (R u45 Z2335 45) 46),(R Z5830 u103 103),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3339,(R Z6602 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5062,(R Z7655 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z5497,Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R Z6056 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3684,(R Z6771 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4170,(R Z7067 u64 64),(R u1 Z100 1)⟩,⟨Z1091,Z5173,Z1091,Z1091⟩,⟨Z1956,Z5638,Z1956,Z1956⟩,⟨(R u113 Z2927 113),Z6256,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4370,(R Z7277 u64 64),(R Z321 u8 8)⟩,⟨Z1327,Z5301,Z1327,Z1327⟩,⟨Z2225,Z5741,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6460 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4576 u56 56),(R Z7533 u116 116),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1507 29),(R Z5392 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2480 80),Z5862,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3463,Z6636,Z3463,Z3463⟩⟩,⟨⟨Z928,Z5089,(R (R (R Z7677 u64 64) u88 88) u116 116),Z928⟩,⟨Z1757,Z5531,Z1757,Z1757⟩,⟨(R (R Z2653 u56 56) u60 60),Z6094,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3764,(R (R Z6821 u88 88) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3850,(R Z6863 u116 116),(R u1 Z12 1)⟩,⟨Z972,Z5113,(R (R Z7758 u64 64) u116 116),Z972⟩,⟨Z1815,(R Z5573 u56 56),Z1815,Z1815⟩,⟨Z2768,(R Z6146 u116 116),Z2768,Z2768⟩⟩,⟨⟨(R Z164 u8 8),Z4219,(R Z7116 u88 88),(R Z164 u8 8)⟩,⟨Z1148,Z5213,Z1148,Z1148⟩,⟨(R Z2052 u8 8),Z5671,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u124 Z2986 124),(R Z6356 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4447,Z7353,(R u65 Z440 65)⟩,⟨Z1400,(R Z5332 u103 103),Z1400,Z1400⟩,⟨(R u12 Z2260 12),(R Z5779 u56 56),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3263,Z6544,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z711 80),(R Z4631 u103 103),(R Z7568 u88 88),(R u80 Z711 80)⟩,⟨(R u29 Z1564 29),Z5434,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z5996,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3545,Z6684,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4122,(R Z6951 u104 104),(R u65 Z34 65)⟩,⟨Z996,Z5136,Z7789,Z996⟩,⟨Z1832,(R Z5600 u103 103),Z1832,Z1832⟩,⟨Z2785,(R Z6186 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z247,Z4276,(R Z7157 u64 64),Z247⟩,⟨(R Z1195 u88 88),(R Z5250 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u46 Z2154 46),(R Z5698 u56 56),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u124 Z3028 124),Z6392,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z504,Z4515,(R Z7386 u116 116),Z504⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5353,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2321 109),(R Z5807 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3307 124),Z6576,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4687,Z7614,(R u80 Z813 80)⟩,⟨Z1604,Z5464,Z1604,Z1604⟩,⟨(R u113 Z2553 113),(R Z6028 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,Z6748,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4151,Z7017,(R u65 Z66 65)⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R Z5157 u103 103),(R (R Z7822 u64 64) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5621 u56 56),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2837 u103 103),Z6222,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z286 72),Z4314,(R (R Z7232 u88 88) u116 116),(R u72 Z286 72)⟩,⟨(R u29 Z1255 29),Z5279,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z5724,Z2189,Z2189⟩,⟨(R u124 Z3079 124),Z6430,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z554,Z4553,(R Z7505 u88 88),Z554⟩,⟨(R u93 Z1493 93),Z5375,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z5838,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3357,(R Z6610 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z905,(R Z5069 u56 56),(R (R Z7660 u88 88) u104 104),Z905⟩,⟨Z1733,(R Z5504 u56 56),Z1733,Z1733⟩,⟨(R u49 Z2591 49),Z6068,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3694,Z6793,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4175 u56 56),Z7086,(R u1 Z104 1)⟩,⟨Z1108,(R Z5179 u56 56),Z1108,Z1108⟩,⟨(R (R Z1971 u104 104) u110 110),Z5645,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2946,(R Z6264 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z328 72),(R Z4390 u103 103),(R Z7308 u88 88),(R u72 Z328 72)⟩,⟨Z1352,(R Z5309 u56 56),Z1352,Z1352⟩,⟨Z2233,Z5746,Z2233,Z2233⟩,⟨Z3195,(R Z6468 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z4590 u103 103),Z7537,(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1527 93),Z5401,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),Z5954,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3488,Z6648,Z3488,Z3488⟩⟩,⟨⟨Z932,(R Z5094 u103 103),(R Z7733 u104 104),Z932⟩,⟨Z1761,Z5540,Z1761,Z1761⟩,⟨(R u113 Z2713 113),Z6104,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3793,Z6839,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R Z6869 u116 116),(R u65 Z21 65)⟩,⟨Z983,(R Z5119 u103 103),(R Z7771 u104 104),Z983⟩,⟨Z1820,Z5580,Z1820,Z1820⟩,⟨Z2772,Z6154,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z180 72),(R Z4239 u56 56),(R Z7131 u116 116),(R u72 Z180 72)⟩,⟨Z1156,Z5230,Z1156,Z1156⟩,⟨(R (R Z2056 u8 8) u56 56),Z5675,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2990,Z6368,Z2990,Z2990⟩⟩,⟨⟨Z455,(R Z4456 u56 56),(R Z7362 u104 104),Z455⟩,⟨Z1404,Z5339,Z1404,Z1404⟩,⟨(R u124 Z2271 124),Z5788,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3294,Z6552,Z3294,Z3294⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z4644 u103 103),(R (R Z7572 u88 88) u116 116),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1568 29),Z5438,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),Z6004,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3550,Z6696,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4132,(R Z6973 u88 88),(R u1 Z38 1)⟩,⟨(R u28 Z1000 28),Z5141,(R Z7798 u104 104),(R u28 Z1000 28)⟩,⟨Z1836,Z5606,Z1836,Z1836⟩,⟨(R Z2808 u56 56),Z6198,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4282 u103 103),Z7175,(R Z268 u8 8)⟩,⟨(R Z1199 u88 88),Z5256,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2166,Z5708,Z2166,Z2166⟩,⟨(R u124 Z3032 124),(R Z6402 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4526,Z7491,(R Z508 u76 76)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5357,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2325 109),(R Z5813 u56 56),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,Z6584,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4703,(R Z7629 u64 64),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1648 80),(R Z5473 u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2557 113),Z6036,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3642,Z6755,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4156,Z7039,(R u65 Z70 65)⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),Z5163,Z7844,(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨(R u109 Z1917 109),(R Z5627 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2888 u88 88) u116 116),(R Z6232 u64 64),(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩⟩,⟨⟨Z290,Z4330,(R Z7256 u64 64),Z290⟩,⟨(R u93 Z1287 93),(R Z5286 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,(R (R Z5728 u56 56) u103 103),Z2209,Z2209⟩,⟨(R u124 (R Z3099 u116 116) 124),Z6438,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z558,(R Z4560 u103 103),(R Z7510 u88 88),Z558⟩,⟨(R u93 Z1497 93),Z5380,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),Z5846,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3382,(R Z6618 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z920,Z5078,(R (R (R Z7666 u64 64) u88 88) u104 104),Z920⟩,⟨Z1737,Z5519,Z1737,Z1737⟩,⟨(R u113 Z2615 113),Z6076,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3724,(R Z6800 u116 116),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4184,Z7090,(R u65 Z118 65)⟩,⟨Z1117,Z5186,Z1117,Z1117⟩,⟨(R (R Z1976 u104 104) u110 110),Z5652,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z2968 u60 60),(R Z6272 u116 116),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u72 Z334 72),Z4404,Z7313,(R u72 Z334 72)⟩,⟨(R Z1356 u92 92),Z5315,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2238,(R Z5753 u103 103),Z2238,Z2238⟩,⟨(R Z3207 u110 110),(R Z6476 u88 88),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4599,(R Z7541 u104 104),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1531 93),Z5410,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2502 49),Z5962,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3496,(R Z6658 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z941,(R Z5098 u56 56),Z7739,Z941⟩,⟨Z1770,(R Z5551 u103 103),Z1770,Z1770⟩,⟨Z2731,Z6116,Z2731,Z2731⟩,⟨Z3799,Z6846,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,Z6887,(R u65 Z25 65)⟩,⟨Z988,(R Z5123 u56 56),(R (R Z7775 u64 64) u104 104),Z988⟩,⟨Z1824,Z5589,Z1824,Z1824⟩,⟨Z2776,(R Z6166 u64 64),Z2776,Z2776⟩⟩,⟨⟨Z194,Z4254,Z7143,Z194⟩,⟨Z1167,Z5240,Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R Z5682 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z6376,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z472 12),Z4466,(R Z7370 u104 104),(R u12 Z472 12)⟩,⟨(R Z1409 u92 92),Z5343,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2279,(R Z5794 u103 103),Z2279,Z2279⟩,⟨Z3298,Z6560,Z3298,Z3298⟩⟩,⟨⟨(R u80 Z756 80),(R Z4659 u56 56),(R Z7589 u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1582 93),Z5444,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z6012,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3594,(R Z6708 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4139,(R (R Z6981 u64 64) u88 88),(R u1 Z42 1)⟩,⟨(R u28 Z1004 28),Z5146,(R (R Z7803 u104 104) u116 116),(R u28 Z1004 28)⟩,⟨Z1846,Z5612,Z1846,Z1846⟩,⟨Z2818,Z6206,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z275 72),Z4292,Z7181,(R u72 Z275 72)⟩,⟨Z1206,(R Z5264 u56 56),Z1206,Z1206⟩,⟨Z2177,Z5715,Z2177,Z2177⟩,⟨Z3037,Z6414,Z3037,Z3037⟩⟩,⟨⟨Z512,Z4536,(R Z7495 u116 116),Z512⟩,⟨(R u93 Z1485 93),Z5363,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z5821 u103 103),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3327,Z6594,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4716 u56 56),(R (R Z7646 u88 88) u116 116),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5480,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z6048,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3649,Z6760,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4164,(R Z7056 u88 88),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R Z5167 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,Z5633,Z1937,Z1937⟩,⟨(R (R (R Z2892 u88 88) u104 104) u116 116),Z6244,(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z298,Z4347,(R Z7265 u104 104),Z298⟩,⟨Z1307,(R Z5294 u56 56),Z1307,Z1307⟩,⟨Z2219,Z5736,Z2219,Z2219⟩,⟨(R u124 (R (R Z3103 u92 92) u116 116) 124),(R Z6448 u64 64),(R u124 (R (R Z3103 u92 92) u116 116) 124),(R u124 (R (R Z3103 u92 92) u116 116) 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4568,Z7524,(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),(R Z5386 u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R Z5853 u56 56),Z2435,Z2435⟩,⟨Z3451,(R (R Z6626 u64 64) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z924,Z5082,(R Z7671 u88 88),Z924⟩,⟨Z1752,Z5526,Z1752,Z1752⟩,⟨(R (R Z2649 u56 56) u60 60),Z6084,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3760,(R Z6812 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4190,(R Z7094 u64 64),(R u65 Z128 65)⟩,⟨Z1138,Z5196,Z1138,Z1138⟩,⟨Z1996,Z5656,Z1996,Z1996⟩,⟨(R u124 Z2973 124),Z6280,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4422,(R Z7331 u64 64),(R u72 Z380 72)⟩,⟨Z1360,Z5320,Z1360,Z1360⟩,⟨Z2242,Z5760,Z2242,Z2242⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6486 u88 88),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4614,(R (R Z7545 u64 64) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z5417,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),Z5976,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,(R Z6666 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z959,Z5104,(R Z7746 u104 104),Z959⟩,⟨Z1789,Z5557,Z1789,Z1789⟩,⟨Z2754,(R Z6124 u88 88),Z2754,Z2754⟩,⟨Z3816,(R Z6850 u116 116),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R Z6859 u104 104),(R u1 Z6 1)⟩,⟨Z969,Z5109,(R Z7753 u64 64),Z969⟩,⟨(R Z1812 u103 103),(R Z5568 u56 56),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2762,(R Z6138 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z150 12),Z4207,(R Z7111 u88 88),(R u12 Z150 12)⟩,⟨(R Z1144 u88 88),Z5203,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2035,Z5666,Z2035,Z2035⟩,⟨(R u124 Z2983 124),Z6350,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z406,Z4435,(R Z7340 u88 88),Z406⟩,⟨Z1375,Z5328,Z1375,Z1375⟩,⟨(R u12 Z2251 12),Z5772,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3259,(R Z6538 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4623 u103 103),(R Z7555 u116 116),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5427 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z5990,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,Z6678,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,Z6946,(R u65 Z30 65)⟩,⟨Z993,Z5129,(R Z7784 u116 116),Z993⟩,⟨Z1829,Z5596,Z1829,Z1829⟩,⟨Z2781,Z6180,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z4270,(R Z7152 u116 116),(R u65 Z232 65)⟩,⟨Z1191,Z5247,Z1191,Z1191⟩,⟨(R u46 Z2149 46),Z5693,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z3021 u60 60),Z6386,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z495,Z4496,Z7379,Z495⟩,⟨(R u28 Z1415 28),(R Z5348 u56 56),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2318 109),Z5801,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3304,(R Z6570 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u80 Z807 80),Z4675,(R Z7605 u104 104),(R u80 Z807 80)⟩,⟨(R u93 Z1593 93),Z5459,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z6022,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3619,Z6734,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4148,(R Z7009 u104 104),(R u65 Z63 65)⟩,⟨(R u28 Z1009 28),Z5151,(R Z7818 u116 116),(R u28 Z1009 28)⟩,⟨(R Z1866 u104 104),Z5618,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2834 u103 103),Z6216,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z283,(R Z4300 u56 56),(R Z7207 u104 104),Z283⟩,⟨(R (R Z1226 u8 8) u56 56),Z5272,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2185 u110 110),Z5720,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3044,Z6424,Z3044,Z3044⟩⟩,⟨⟨Z531,Z4547,(R Z7502 u88 88),Z531⟩,⟨(R u93 Z1490 93),Z5371,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z5831 u103 103),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3351,(R Z6604 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z883,Z5063,(R Z7656 u88 88),Z883⟩,⟨Z1723,(R Z5499 u56 56),Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6062,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3689,Z6772,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4171,Z7082,(R u1 Z101 1)⟩,⟨Z1095,(R Z5174 u56 56),Z1095,Z1095⟩,⟨Z1957,(R Z5639 u56 56),Z1957,Z1957⟩,⟨(R u113 Z2933 113),Z6258,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z322 u8 8),Z4374,(R (R Z7282 u64 64) u116 116),(R Z322 u8 8)⟩,⟨Z1341,(R Z5303 u56 56),Z1341,Z1341⟩,⟨Z2229,Z5742,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6462 u88 88) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z569 12),Z4583,Z7534,(R u12 Z569 12)⟩,⟨(R u29 Z1508 29),(R (R Z5393 u56 56) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2482 u104 104) u110 110),(R Z5864 u56 56),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3464,Z6638,Z3464,Z3464⟩⟩,⟨⟨Z929,Z5091,(R Z7680 u88 88),Z929⟩,⟨Z1758,Z5533,Z1758,Z1758⟩,⟨(R (R Z2654 u56 56) u60 60),Z6096,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3765,(R Z6822 u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z6864,(R u1 Z18 1)⟩,⟨Z979,Z5116,Z7761,Z979⟩,⟨(R Z1817 u103 103),Z5575,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2769,(R Z6148 u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z173 72),Z4227,(R (R Z7117 u64 64) u88 88),(R u72 Z173 72)⟩,⟨Z1151,Z5217,Z1151,Z1151⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5672 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u124 Z2987 124),Z6362,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4451,(R Z7354 u104 104),(R u65 Z441 65)⟩,⟨Z1401,Z5334,Z1401,Z1401⟩,⟨(R Z2263 u60 60),Z5781,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3291 124),(R Z6546 u116 116),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4635 u56 56) u103 103),(R Z7569 u88 88),(R Z722 u110 110)⟩,⟨(R u29 Z1565 29),(R Z5435 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R Z5998 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3546,(R Z6686 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z4123,Z6952,Z35⟩,⟨(R u28 Z997 28),Z5138,(R Z7793 u64 64),(R u28 Z997 28)⟩,⟨Z1833,Z5601,Z1833,Z1833⟩,⟨Z2787,(R Z6188 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z255,Z4277,(R (R Z7162 u64 64) u116 116),Z255⟩,⟨(R Z1196 u88 88),Z5252,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z5700,Z2156,Z2156⟩,⟨(R u124 Z3029 124),Z6396,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z505,Z4516,(R (R Z7387 u64 64) u116 116),Z505⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5354,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2322 109),Z5809,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3308 124),(R Z6578 u116 116),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4691,(R Z7621 u116 116),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1606,(R Z5465 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z6030,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,Z6750,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4152,(R Z7021 u64 64),(R u65 Z67 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5158,Z7825,(R (R Z1038 u88 88) u116 116)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5623,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2838 u103 103),Z6224,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u72 Z287 72),Z4316,Z7248,(R u72 Z287 72)⟩,⟨(R u29 Z1267 29),(R Z5281 u56 56),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2197,(R Z5725 u103 103),Z2197,Z2197⟩,⟨(R u124 Z3081 124),Z6432,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z555,Z4555,(R (R Z7506 u88 88) u116 116),Z555⟩,⟨(R u93 Z1494 93),Z5376,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),(R Z5839 u56 56),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3359,(R Z6612 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z906,Z5071,(R (R (R Z7661 u88 88) u104 104) u116 116),Z906⟩,⟨Z1734,Z5512,Z1734,Z1734⟩,⟨(R u113 Z2612 113),(R Z6070 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3708,(R Z6794 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4176 u56 56),(R Z7087 u104 104),(R u65 Z115 65)⟩,⟨Z1111,Z5181,Z1111,Z1111⟩,⟨(R (R Z1972 u104 104) u110 110),Z5646,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2952,Z6266,Z2952,Z2952⟩⟩,⟨⟨(R u72 Z329 72),(R Z4392 u103 103),Z7310,(R u72 Z329 72)⟩,⟨Z1353,Z5312,Z1353,Z1353⟩,⟨Z2235,(R Z5748 u56 56),Z2235,Z2235⟩,⟨Z3202,(R (R Z6470 u88 88) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4592 u103 103),(R Z7538 u64 64),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1528 93),(R Z5404 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2495 49),Z5956,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3489,(R Z6652 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z933,Z5095,Z7734,Z933⟩,⟨Z1762,Z5542,Z1762,Z1762⟩,⟨(R u113 Z2714 113),Z6106,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3794,(R Z6840 u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z6872 u116 116),(R u65 Z22 65)⟩,⟨Z984,Z5120,(R Z7772 u104 104),Z984⟩,⟨Z1821,(R Z5582 u56 56),Z1821,Z1821⟩,⟨Z2773,Z6156,Z2773,Z2773⟩⟩,⟨⟨Z183,(R Z4240 u56 56),(R Z7137 u104 104),Z183⟩,⟨Z1158,(R Z5231 u56 56),Z1158,Z1158⟩,⟨(R u109 Z2110 109),(R Z5676 u56 56),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,(R Z6370 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z459,Z4462,Z7363,Z459⟩,⟨Z1406,Z5340,Z1406,Z1406⟩,⟨Z2273,(R Z5789 u103 103),Z2273,Z2273⟩,⟨(R u124 Z3295 124),Z6554,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4651,(R Z7576 u88 88),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1569 29),(R Z5439 u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2522,(R Z6006 u116 116),Z2522,Z2522⟩,⟨Z3575,(R Z6700 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R (R Z6974 u88 88) u104 104),(R u1 Z39 1)⟩,⟨Z1001,Z5142,(R Z7799 u104 104),Z1001⟩,⟨Z1837,Z5608,Z1837,Z1837⟩,⟨(R Z2810 u56 56),Z6200,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4284 u103 103),(R Z7176 u88 88),(R Z269 u8 8)⟩,⟨Z1200,Z5257,Z1200,Z1200⟩,⟨Z2170,(R Z5709 u103 103),Z2170,Z2170⟩,⟨(R u124 Z3033 124),(R Z6404 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4527,Z7492,(R Z509 u76 76)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5358,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2326 109),Z5816,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,Z6586,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4704,(R Z7643 u88 88),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5474,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2558 113),Z6038,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3644,(R Z6756 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4158 u103 103),Z7049,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),Z5164,Z7846,(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),(R (R Z5628 u56 56) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),Z6238,(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z291,Z4334,(R Z7257 u104 104),Z291⟩,⟨(R u93 Z1292 93),(R Z5287 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2211 u41 41) u47 47),(R Z5730 u103 103),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R u124 (R (R Z3100 u92 92) u116 116) 124),Z6440,(R u124 (R (R Z3100 u92 92) u116 116) 124),(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4563,(R (R Z7511 u64 64) u88 88),(R Z559 u76 76)⟩,⟨(R u93 Z1498 93),Z5381,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),(R Z5848 u56 56),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,(R Z6620 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z921,Z5079,(R (R Z7667 u88 88) u116 116),Z921⟩,⟨Z1749,Z5521,Z1749,Z1749⟩,⟨(R u113 Z2616 113),(R Z6078 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3729,(R Z6805 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4186,Z7091,(R u65 Z125 65)⟩,⟨Z1119,(R Z5188 u56 56),Z1119,Z1119⟩,⟨Z1983,Z5653,Z1983,Z1983⟩,⟨(R Z2969 u60 60),Z6274,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z340,(R Z4406 u56 56),(R Z7314 u116 116),Z340⟩,⟨(R Z1357 u92 92),Z5317,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2239,Z5754,Z2239,Z2239⟩,⟨(R Z3208 u110 110),(R Z6480 u88 88),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4603,(R Z7542 u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1532 93),Z5411,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),Z5966,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R Z6660 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z953,Z5100,(R Z7740 u64 64),Z953⟩,⟨Z1786,Z5552,Z1786,Z1786⟩,⟨Z2734,Z6118,Z2734,Z2734⟩,⟨Z3800,(R Z6847 u64 64),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R Z6900 u64 64),(R u65 Z26 65)⟩,⟨Z989,Z5125,(R Z7776 u116 116),Z989⟩,⟨Z1825,(R Z5590 u103 103),Z1825,Z1825⟩,⟨Z2777,(R Z6168 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z195 1),Z4256,(R Z7144 u64 64),(R u1 Z195 1)⟩,⟨Z1172,Z5241,Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R (R Z5683 u56 56) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3011,(R Z6378 u116 116),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z475 12),Z4467,(R (R Z7371 u104 104) u116 116),(R u12 Z475 12)⟩,⟨(R Z1410 u92 92),(R Z5344 u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u124 Z2280 124),Z5796,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3299,Z6562,Z3299,Z3299⟩⟩,⟨⟨(R u80 Z757 80),(R Z4660 u56 56),Z7590,(R u80 Z757 80)⟩,⟨(R u93 Z1583 93),Z5445,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z6014,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,(R Z6712 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4142,Z6994,(R u1 Z43 1)⟩,⟨Z1005,Z5147,(R (R Z7804 u104 104) u116 116),Z1005⟩,⟨Z1848,(R Z5613 u56 56),Z1848,Z1848⟩,⟨Z2820,Z6208,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z276 72),Z4294,(R Z7182 u116 116),(R u72 Z276 72)⟩,⟨Z1212,Z5266,Z1212,Z1212⟩,⟨Z2178,Z5716,Z2178,Z2178⟩,⟨Z3038,Z6416,Z3038,Z3038⟩⟩,⟨⟨(R u12 Z513 12),(R Z4538 u56 56),Z7496,(R u12 Z513 12)⟩,⟨(R u93 Z1486 93),Z5364,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u46 (R u45 Z2332 45) 46),(R (R Z5824 u56 56) u103 103),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3328,Z6596,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4719 u56 56),(R (R Z7652 u88 88) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5490 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z6050,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3651,(R Z6763 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4166,Z7059,(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R (R Z5168 u56 56) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,(R Z5634 u56 56),Z1940,Z1940⟩,⟨Z2893,(R Z6246 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z300,Z4351,(R (R Z7266 u104 104) u116 116),Z300⟩,⟨(R u28 Z1321 28),Z5296,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2222,Z5737,Z2222,Z2222⟩,⟨(R u124 (R (R Z3104 u92 92) u116 116) 124),(R Z6454 u88 88),(R u124 (R (R Z3104 u92 92) u116 116) 124),(R u124 (R (R Z3104 u92 92) u116 116) 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4572,(R Z7525 u116 116),(R Z563 u76 76)⟩,⟨(R u29 Z1503 29),Z5388,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z5855,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3452,(R (R Z6628 u64 64) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z925,Z5083,(R (R Z7672 u64 64) u88 88),Z925⟩,⟨Z1753,Z5527,Z1753,Z1753⟩,⟨(R (R Z2650 u56 56) u60 60),Z6086,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3761,(R Z6817 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4192,(R Z7095 u88 88),(R u65 Z129 65)⟩,⟨Z1139,Z5197,Z1139,Z1139⟩,⟨(R (R Z1999 u37 37) u47 47),Z5658,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨(R u124 Z2975 124),Z6284,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4426,(R Z7334 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u28 Z1368 28),Z5321,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2244,(R Z5762 u103 103),Z2244,Z2244⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6488 u88 88),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4615,(R Z7546 u116 116),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z5418,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),Z5978,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,(R Z6668 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z960,Z5105,(R (R Z7747 u64 64) u104 104),Z960⟩,⟨Z1791,Z5558,Z1791,Z1791⟩,⟨(R Z2755 u56 56),Z6130,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3817,(R Z6855 u64 64),Z3817,Z3817⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38904 ok38904)
