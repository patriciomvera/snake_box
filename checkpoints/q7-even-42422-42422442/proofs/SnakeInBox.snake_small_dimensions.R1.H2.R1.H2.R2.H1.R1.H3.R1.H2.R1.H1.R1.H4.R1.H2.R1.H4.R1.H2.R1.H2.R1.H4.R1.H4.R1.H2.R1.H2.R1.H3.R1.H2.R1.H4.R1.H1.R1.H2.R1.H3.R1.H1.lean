import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s35747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 138005084799080) (lf 57349)) (node (lf 12953297041) (lf 963870381587324982) (lf 12953297041) (lf 12953297041)) (node (lf 117111478853765) (lf 7895981169550786134046) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 1144019866924728384) (lf 6912794663) (lf 6912794663))) (node (node (lf 13356032135) (lf 3178841) (lf 9076861025044543668262) (lf 13356032135)) (node (lf 24741897609229) (lf 963856091828633628) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 7084333445201925619756) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960209) (lf 1130484879457419272) (lf 16040960209) (lf 16040960209))) (node (node (lf 7527046286980976582788) (lf 3359103) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93089501971846011145191444) (lf 1008911879311720512) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990909030104334484) (lf 7822230230848925761582) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 1130493676355878932) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836371475) (lf 1135014318951071772) (lf 47830836371475) (lf 47830836371475)) (node (lf 9224227824150015983770) (lf 8264925057125391384604) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1135017069340753972) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 1130538757541249062) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3359035) (lf 7674584199774221926408) (lf 1335431)) (node (lf 55528894341157) (lf 112163608428611) (lf 55528894341157) (lf 55528894341157)) (node (lf 118210990497927) (lf 900818892124225566) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960523) (lf 116561655005262) (lf 7449960523) (lf 7449960523))) (node (node (lf 110510650499205) (lf 3514795) (lf 9076870070726705397868) (lf 110510650499205)) (node (lf 1062952877763625100) (lf 1144001176435408926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322785372643846045710) (lf 9371756731943835041836) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16577880243) (lf 85221278810120) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206245908618) (lf 107214061830190) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1098981675319459988) (lf 116557896908878) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12618104419557713788950) (lf 864786791201767470) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1040507) (lf 137998776074262) (lf 1040507) (lf 1040507))) (node (node (lf 14429642887) (lf 918821190502998046) (lf 14429642887) (lf 14429642887)) (node (lf 12685058205) (lf 7822239228152575868956) (lf 12685058205) (lf 12685058205)) (node (lf 876611) (lf 9371954894725486215220) (lf 876611) (lf 876611)) (node (lf 3178761) (lf 1130512371275055172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 78582687194285503361908741) (lf 3162439) (lf 1153030365653811212) (lf 78582687194285503361908741)) (node (lf 10847144912193109418018) (lf 954875276826345539) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663051) (lf 864777995108745246) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 1144026463994495052) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 3178861) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 109962840899630) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008921229187940496) (lf 918844286689706028) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104664576213) (lf 738675560435449868) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422740499) (lf 13087408206) (lf 3422740499) (lf 3422740499)) (node (lf 855784546461073558) (lf 6420178592157042720796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558312546783019034) (lf 8265060175009817395246) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 9445872513899808129212) (lf 747687708499165220) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 253979) (lf 918841537910636588) (lf 253979) (lf 253979)) (node (lf 12953575607) (lf 963880281889751068) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 7822338321638029361206) (lf 1925283) (lf 1925283)) (node (lf 3162391) (lf 1130533262130511942) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3539279) (lf 9076861016248450646038) (lf 1543626759)) (node (lf 1343624) (lf 1144031961552699459) (lf 1343624) (lf 1343624)) (node (lf 59928820162629) (lf 9298077834343338311710) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438324271) (lf 1144052852273938510) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112710479093899) (lf 3211639) (lf 112710479093899) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 1135006071808557108) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369429) (lf 1135001672419491884) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826975162455) (lf 698140415144149006) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14295408787) (lf 783712101566103580) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558540946620442) (lf 900814493943431196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 819754093462863924) (lf 15101305045) (lf 15101305045)) (node (lf 141304359002305) (lf 1130538757407031332) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 34636696838159) (lf 954858784151855150) (lf 34636696838159) (lf 34636696838159)) (node (lf 680003) (lf 9298113862040845713436) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 109964048318528) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 140751448268880) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548871) (lf 3195187) (lf 17180876904) (lf 548871)) (node (lf 1843393) (lf 109964250579008) (lf 1843393) (lf 1843393)) (node (lf 8412670172896167502018) (lf 6641611579735509680158) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 9371900858127027437632) (lf 16040911015) (lf 16040911015))) (node (node (lf 145136138895364) (lf 3342681) (lf 936856480538820676) (lf 145136138895364)) (node (lf 7315234853) (lf 774706006990356510) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898132620) (lf 7822203208151649861676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17181819116) (lf 1130493675550572552) (lf 17181819116) (lf 17181819116))) (node (node (lf 25840603750407) (lf 3473791) (lf 25840603750407) (lf 25840603750407)) (node (lf 99517816152213) (lf 13422952526) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 9371756733043346669614) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 137998642118676) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47832447049751) (lf 774706001822973982) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 7084360458003596869660) (lf 4362575901) (lf 4362575901)) (node (lf 23623114832) (lf 9298077846437966217268) (lf 23623114832) (lf 23623114832)) (node (lf 3260675) (lf 138001997414456) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 639588118806249484) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 116561655005251) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 8264952079822667284510) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 139651399532622) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187977) (lf 3228003) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 864785696119324716) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 7822239236948668891180) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 1071941932593037320) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731956877) (lf 107214598701110) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 139647641436238) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 9298023799943902789678) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089211) (lf 936833944711200790) (lf 2089211) (lf 2089211))) (node (node (lf 118209782145171) (lf 1008893184392585246) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091037) (lf 9371765730346996776988) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 864791189248278582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 138001863475268) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 1153051256375050252) (lf 13221568645)) (node (lf 11745419399) (lf 116553870327875) (lf 11745419399) (lf 11745419399)) (node (lf 7181295691) (lf 9298023791147809767454) (lf 7181295691) (lf 7181295691)) (node (lf 15906676941) (lf 9371900864724097204300) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 963865987433283630) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5704933395) (lf 1008916279237279788) (lf 5704933395) (lf 5704933395)) (node (lf 16980549845) (lf 882790748511567884) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161207443) (lf 117660831580246) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 900806797361922076) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 1135002771931119662) (lf 2056413) (lf 2056413)) (node (lf 1720444884832141374) (lf 891802896575283236) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1269907) (lf 1008900880973979692) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 918820091125661724) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 954863182198456374) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 1130538759688732742) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764917767) (lf 3293521) (lf 7674728330355460833316) (lf 4764917767)) (node (lf 7181017131) (lf 1144052852273938499) (lf 7181017131) (lf 7181017131)) (node (lf 12249124497688531386436) (lf 1134993975838097438) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13503516619794991923246) (lf 9371954912317672259668) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112709673787525) (lf 3309943) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282388627) (lf 918834389206007862) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 9371900847131911159852) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798732086116386390070) (lf 882790748645785614) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12147990677) (lf 864776894657355804) (lf 12147990677) (lf 12147990677)) (node (lf 1548443) (lf 7895981168451274506268) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 900825490670485556) (lf 16980353237) (lf 16980353237)) (node (lf 17249067233) (lf 882796796832153638) (lf 17249067233) (lf 17249067233))) (node (node (lf 10551816850382935736334) (lf 1135014320159031342) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1728707) (lf 9371909845535072895004) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1135017070146060352) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 129752774836312) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 1130537662727225452) (lf 548883)) (node (lf 352291) (lf 954868679756505152) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 7527055295275178770462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 197919140266084) (lf 9298167925027583557696) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 17716813828) (lf 3473755) (lf 9076861042636729712710) (lf 17716813828)) (node (lf 103915460010125) (lf 864777999537930270) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139599) (lf 9371729710346070769708) (lf 44535523139599) (lf 44535523139599)) (node (lf 17181802704) (lf 1130511267736879112) (lf 17181802704) (lf 17181802704))) (node (node (lf 9961593105863866925062) (lf 107212853870620) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702859460773) (lf 138551888052348) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254343) (lf 819750794927980590) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249001717) (lf 1130533258775068692) (lf 17249001717) (lf 17249001717))) (node (node (lf 10256777044239291965446) (lf 810734798842003486) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107765) (lf 7822230220953321111580) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 1135006070466002996) (lf 843877) (lf 843877)) (node (lf 3391749) (lf 129752774836280) (lf 3391749) (lf 3391749)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 1153011673955860492) (lf 2483101701)) (node (lf 12148056197) (lf 123158725681248) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614601) (lf 7527091324072197799966) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478765) (lf 1008923977697722454) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1138699) (lf 3506533) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 954857688666898476) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432137) (lf 900825490133614636) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 1107970729612066824) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14026940559) (lf 13422952483) (lf 14026940559) (lf 14026940559)) (node (lf 65424633159703) (lf 1144030863249358932) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 954873083842953262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711436586065756268) (lf 137998776467478) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592287) (lf 7822284264148849655836) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 9371810780636921724982) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 140750642700356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 738671709728833556) (lf 11074183301)) (node (lf 100617059360903) (lf 138546787237955) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 954873082769211422) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 9371954907919625748556) (lf 15906480301) (lf 15906480301))) (node (node (lf 24740957888517) (lf 3309935) (lf 24740957888517) (lf 24740957888517)) (node (lf 20401471532) (lf 819754097892048948) (lf 20401471532) (lf 20401471532)) (node (lf 14295916691) (lf 7822338316140471222316) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 85221547114508) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004465171) (lf 138548129792067) (lf 29139004465171) (lf 29139004465171)) (node (lf 171528109367350) (lf 7895918118056491204636) (lf 171528109367350) (lf 171528109367350)) (node (lf 2056415) (lf 9371900848231422787630) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 90170356203556) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1279055281468424212) (lf 810743593928343587) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 17114325151) (lf 9298077833243826683932) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 7896161326730020814902) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 138002668781648) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 936838888352776228) (lf 10134560903)) (node (lf 15772000427) (lf 783712106733486108) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 9371900839435329765406) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 9372081014206750490710) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 1008906381753581622) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 9298167914032467279916) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783987) (lf 85221681463310) (lf 17114783987) (lf 17114783987))) (node (node (lf 14295670933) (lf 109964250284060) (lf 14295670933) (lf 14295670933)) (node (lf 1564827) (lf 6641611578635998052380) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 7896071253637961613364) (lf 16980353181) (lf 16980353181)) (node (lf 17249050849) (lf 936839992360697894) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302685) (lf 954862082686615587) (lf 1302685) (lf 1302685)) (node (lf 11953940565911115702338) (lf 6420241643651337650206) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7986815079) (lf 7896125303430559924288) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 138005084799064) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1108016360619688046) (lf 1204357)) (node (lf 1400995) (lf 1135012667535679552) (lf 1400995) (lf 1400995)) (node (lf 12027664488512300269574) (lf 8264925058224903012382) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 24160051302) (lf 954875284611039308) (lf 24160051302) (lf 24160051302))) (node (node (lf 13490004103) (lf 3375457) (lf 17180721240) (lf 13490004103)) (node (lf 1062952877763674276) (lf 954849992085504030) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 43435743043599) (lf 810742496161595436) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 1130517864806744072) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911367) (lf 94567664214060) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319574692) (lf 963882480107700300) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003799) (lf 9297978763947629002798) (lf 65426781003799) (lf 65426781003799)) (node (lf 2015476) (lf 140747421474836) (lf 2015476) (lf 2015476))) (node (node (lf 10671546503) (lf 878307491057238046) (lf 10671546503) (lf 10671546503)) (node (lf 12953559221) (lf 7084369465202851627036) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 9371900851529957670964) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 138005219033144) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 140746884055052) (lf 4630618117)) (node (lf 125906229502117) (lf 139651399532611) (lf 125906229502117) (lf 125906229502117)) (node (lf 936859236700815496) (lf 9297978755151535980574) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429720636300764741676) (lf 1144037464077221984) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 1144008873016803372) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206729) (lf 7896071249239915102252) (lf 15101206729) (lf 15101206729)) (node (lf 13724904574675183108148) (lf 140754333794312) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936828446616682632) (lf 112159850332227) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730988573316399126) (lf 1135030261064368224) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 1144024268192858158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527037) (lf 1130534358420930582) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1220745) (lf 109962706837548) (lf 1220745) (lf 1220745)) (node (lf 8523341879) (lf 9371810766343270563868) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 963880283634581558) (lf 1892547) (lf 1892547)) (node (lf 3244303) (lf 138001997561926) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3539277) (lf 7674584207470803320854) (lf 1006706695)) (node (lf 11141415048) (lf 1135023662652096579) (lf 11141415048) (lf 11141415048)) (node (lf 44535388921925) (lf 1144024267119116318) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 1135024762163740750) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86321394720907) (lf 3195253) (lf 86321394720907) (lf 86321394720907)) (node (lf 3557187603) (lf 98965710815284) (lf 3557187603) (lf 3557187603)) (node (lf 8929188018558074372242) (lf 9371864818334892130348) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 1062934733606715404) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801187861) (lf 711654507528044572) (lf 46732801187861) (lf 46732801187861)) (node (lf 1007677) (lf 6420241642551826022428) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 9298167915131978907694) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 1130533259848810532) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832345229) (lf 918829992434565166) (lf 14832345229) (lf 14832345229)) (node (lf 140750441922748) (lf 1008892084881047580) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 9298167919530025418806) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 1071971068778758224) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 1107975676206186532) (lf 11208351879)) (node (lf 1417261) (lf 109961632940060) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 9371954882630858309662) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 1130480481410842632) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638464533) (lf 918839886764146752) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 7084360467899201519662) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783959) (lf 1130534357884059662) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136283269) (lf 963856087936163868) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056371) (lf 7527055294175667142684) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 918844287226576948) (lf 17114587351) (lf 17114587351)) (node (lf 141304224555201) (lf 1062940781927301158) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1843359) (lf 1135006070465912884) (lf 1843359) (lf 1843359)) (node (lf 117111747322053) (lf 900814494077648926) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927751) (lf 954868679756595264) (lf 7449927751) (lf 7449927751)) (node (lf 3162411) (lf 138004547862632) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 135250333057128) (lf 286725)) (node (lf 15101075613) (lf 1008906378532118582) (lf 15101075613) (lf 15101075613)) (node (lf 125907571875973) (lf 8264916051025648255006) (lf 125907571875973) (lf 125907571875973)) (node (lf 108203214782563847118569510) (lf 7896161332227578953792) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7305658333200028598407) (lf 3227993) (lf 17180590136) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 1008892088102420508) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898132676) (lf 900815594528817196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936145) (lf 698140414741495816) (lf 17248936145) (lf 17248936145))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1135012668878323776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 7896017207143898185774) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421719) (lf 137998641856532) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832446984211) (lf 1144000075715338268) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548349) (lf 9297942725255005323292) (lf 1548349) (lf 1548349)) (node (lf 193520556769360) (lf 1144024268595511348) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195139) (lf 140748629434406) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3391803) (lf 9076861008551869251592) (lf 1597575)) (node (lf 10773132750418740527108) (lf 112163609403468) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023044231) (lf 7527082316872943042590) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960491) (lf 117661166649422) (lf 7449960491) (lf 7449960491))) (node (node (lf 1122437) (lf 3539297) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 783720902826508332) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 7084369473998944649260) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16309182643) (lf 137997836943368) (lf 16309182643) (lf 16309182643))) (node (node (lf 783713206245908614) (lf 98965710725172) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1499191) (lf 117657408553038) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 7822284274044454305838) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007731) (lf 1130511268676403222) (lf 1007731) (lf 1007731))) (node (node (lf 14429905047) (lf 86866653634590) (lf 14429905047) (lf 14429905047)) (node (lf 16980091061) (lf 7896026204447548293148) (lf 16980091061) (lf 16980091061)) (node (lf 876579) (lf 9372080995515052818484) (lf 876579) (lf 876579)) (node (lf 3211529) (lf 936856485035114564) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 140746884317196) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 1135019264605519939) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302231115) (lf 7822284265248361283614) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 7896161338824648720460) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624254603) (lf 3195245) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 918829991159496750) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 109962706141228) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 747682759690207244) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570224147) (lf 116557896908867) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974220161190) (lf 6641539521041959993372) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 9298077843139431333934) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 137999715598372) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221195) (lf 94568939372588) (lf 221195) (lf 221195)) (node (lf 12953575599) (lf 1008916278163537948) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 8265060179407863906358) (lf 1990851) (lf 1990851)) (node (lf 3211543) (lf 1130534361642156102) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617368583) (lf 3178833) (lf 7674593222366639472676) (lf 2617368583)) (node (lf 1400875) (lf 1135030259721961539) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9371864810638310735902) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 8265105231896812109908) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835723) (lf 3228023) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 1144013271063314484) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158293) (lf 1144008871808450604) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975162423) (lf 1130485979371716622) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 99516339626131) (lf 878297595318222876) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 7527046286976412385308) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 7822239241346715402292) (lf 15101305037) (lf 15101305037)) (node (lf 2105599) (lf 140748495478820) (lf 2105599) (lf 2105599))) (node (node (lf 1288046537603203086) (lf 1008901980485607470) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1614019) (lf 9371900838335818137628) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 954873085050912832) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 140751448006736) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3277107) (lf 17181925480) (lf 155659)) (node (lf 1008911880251736208) (lf 918839882200670272) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 7822338331541218279556) (lf 6715398556030482104350) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 8265105220901695832128) (lf 16577781959) (lf 16577781959))) (node (node (lf 145136138895364) (lf 3359067) (lf 140750642413636) (lf 145136138895364)) (node (lf 7315234829) (lf 783713206245113886) (lf 7315234829) (lf 7315234829)) (node (lf 8707854107422429315212) (lf 7895990184446622285868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15973843152) (lf 747682759421771784) (lf 15973843152) (lf 15973843152))) (node (node (lf 43432789794823) (lf 3506559) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702322573477) (lf 116561655496788) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587207) (lf 7084369475098456277038) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310323383) (lf 85222084116500) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10256632915856606773254) (lf 878296495940796446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389140541) (lf 900818891990007836) (lf 8389140541) (lf 8389140541)) (node (lf 15101321425) (lf 954862082686828596) (lf 15101321425) (lf 15101321425)) (node (lf 3293443) (lf 16845045816) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3375425) (lf 8707502790911056789516) (lf 1089541)) (node (lf 12148121765) (lf 116561655914580) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575395639430) (lf 9297969747952281223198) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 1008922878186094676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490069641) (lf 3260771) (lf 13490069641) (lf 13490069641)) (node (lf 3154436111) (lf 109962706681900) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412365) (lf 8264961094718503436332) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727329415221) (lf 1130534357481406472) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114908697059469) (lf 105562780467235) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508519) (lf 963886878154211412) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 9371810776238875213870) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056435) (lf 1130517865746268182) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488007) (lf 1134993975838007326) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564735) (lf 900825489059872796) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 7822284278442500816950) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1062957274601717828) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 6125057700878335901710) (lf 10000375941)) (node (lf 15503581351) (lf 117653516173379) (lf 15503581351) (lf 15503581351)) (node (lf 5302214667) (lf 9371810767442782191646) (lf 5302214667) (lf 5302214667)) (node (lf 15906676909) (lf 8265105227498765598796) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 1008901983707070510) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438002440724053245970) (lf 1135017068803883052) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549813) (lf 891797947766325260) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161436819) (lf 123154966773827) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 7526983236581629083676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 7896161322331974303790) (lf 1810587) (lf 1810587)) (node (lf 1720444884832075838) (lf 1130512369127571492) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1269899) (lf 1008913530458210348) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 7822338307344378200092) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 963870381587415094) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 140750776918086) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 7674737337554715590692) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 1144052856904466556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12248998395249496195084) (lf 1144001175227056158) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13503584176538449985582) (lf 9372081013107238862932) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112710479126669) (lf 3342711) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308953267) (lf 100065222443062) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 8265105209906579554348) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386258998) (lf 891797947900542990) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14295474325) (lf 864776894858919964) (lf 14295474325) (lf 14295474325)) (node (lf 2056381) (lf 8264916049926136627228) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 7527136372163099492404) (lf 14832803997) (lf 14832803997)) (node (lf 17249067201) (lf 1130511269750145062) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671546511) (lf 864790088998453300) (lf 10671546511) (lf 10671546511)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1144024269400817728) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 138004547862616) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 1108015261108060268) (lf 77978150488493595035746308)) (node (lf 417827) (lf 963875879145463872) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 783713201815928862) (lf 1630279) (lf 1630279)) (node (lf 197919140266084) (lf 9371954901322555981888) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 9731907719) (lf 3490139) (lf 1153052359779008582) (lf 9731907719)) (node (lf 130304812884133) (lf 109961767157790) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806791) (lf 7084360466799689891884) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986913395) (lf 891797947497889800) (lf 7986913395) (lf 7986913395))) (node (node (lf 96216999387275) (lf 86871082819614) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859460757) (lf 139651399680126) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106488855) (lf 7822239238048180518958) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181884660) (lf 1071941933398343700) (lf 17181884660) (lf 17181884660))) (node (node (lf 10671546515) (lf 819741998096760862) (lf 10671546515) (lf 10671546515)) (node (lf 4094009373) (lf 8264952078723155656732) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 1144013269854961716) (lf 827459) (lf 827459)) (node (lf 3416479) (lf 138004547862584) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 7305658327697637818380) (lf 4630585349)) (node (lf 15369412773) (lf 138551887888419) (lf 15369412773) (lf 15369412773)) (node (lf 114912455598217) (lf 819741998834958366) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792429645) (lf 1135024767264325718) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1006739467) (lf 3539301) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810447) (lf 963864887921655852) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724066449) (lf 7527136367765052981292) (lf 114912724066449) (lf 114912724066449)) (node (lf 64328208916533) (lf 1130538755527983112) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 9731940489) (lf 13423108240) (lf 9731940489) (lf 9731940489)) (node (lf 93694038668630720082395158) (lf 1008923973939626070) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 963880283097710638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020088513050675347516) (lf 1062934734277804054) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1237141) (lf 878297596391964716) (lf 1237141) (lf 1237141)) (node (lf 8523358271) (lf 7896071240443822080028) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 918844287360794678) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 140754334285892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 7674728321559367811092) (lf 13221666949)) (node (lf 127005875364007) (lf 139646433083459) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246155) (lf 963880282023968798) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 9372081008709192351820) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42333143932933) (lf 3342703) (lf 42333143932933) (lf 42333143932933)) (node (lf 20401618988) (lf 864790094165835828) (lf 20401618988) (lf 20401618988)) (node (lf 16309215443) (lf 7896125292435443646508) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461525) (lf 137998105247756) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190509587) (lf 138551552508028) (lf 46731190509587) (lf 46731190509587)) (node (lf 171528109367348) (lf 8264852999531353325596) (lf 171528109367348) (lf 171528109367348)) (node (lf 1826971) (lf 8265105211006091182126) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106302) (lf 137999715991588) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1279055281468424204) (lf 864786790262095907) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 9371810785588483047582) (lf 9371864809538799108124) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852630117) (lf 9298113876334496874550) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 1062963871671484496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 936838889426518052) (lf 11208302727)) (node (lf 11745452171) (lf 810733704497758236) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 8265105202209998159902) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 9372081019704308629600) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552835717) (lf 3375485) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579221) (lf 1135007171320184886) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308434414017740820) (lf 9371954890327439704108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880279) (lf 137998239596558) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 918820090991370268) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056383) (lf 6715398554930970476572) (lf 2056383) (lf 2056383)) (node (lf 9298167940976408625308) (lf 8265006135112823734324) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249050817) (lf 137999850078246) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953313437) (lf 954862082686738484) (lf 12953313437) (lf 12953313437)) (node (lf 11953868503918561476612) (lf 6641602572536254922782) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274567) (lf 8265060184905422045248) (lf 7047274567) (lf 7047274567)) (node (lf 3260711) (lf 17180876888) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3178809) (lf 140753863925876) (lf 1597573)) (node (lf 1466531) (lf 1135014321366990912) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 9297942726354516951070) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 24160051300) (lf 1008918480139583564) (lf 24160051300) (lf 24160051300))) (node (node (lf 13490004103) (lf 3408225) (lf 1108015258624950360) (lf 13490004103)) (node (lf 1062944631225090188) (lf 963857191340261406) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556239) (lf 7822230229749414133804) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662547) (lf 85221278679048) (lf 16443662547) (lf 16443662547))) (node (node (lf 6420178585566483398790) (lf 107213927612460) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1098981675319574676) (lf 1008918476381487180) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426780905495) (lf 9371765740242601426990) (lf 65426780905495) (lf 65426780905495)) (node (lf 2097398) (lf 140754333892628) (lf 2097398) (lf 2097398))) (node (node (lf 12282224791) (lf 109961766527006) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 900819991501651996) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 8265105214304626065460) (lf 843843) (lf 843843)) (node (lf 3514795) (lf 17180876856) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 8707745985290935238668) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 139651400097918) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514207752328) (lf 9371765731446508404766) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980484331) (lf 1144052857240010876) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033287691) (lf 3260777) (lf 5033287691) (lf 5033287691)) (node (lf 131403384971431) (lf 810743600102408238) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085524113) (lf 8265006130714777223212) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549875) (lf 698136016963354636) (lf 16980549875) (lf 16980549875))) (node (node (lf 1204243) (lf 112163273441356) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 1144037460319125600) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 918829986730311726) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445872513900345131228) (lf 1130537656955863062) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10067542152) (lf 109962706051116) (lf 10067542152) (lf 10067542152)) (node (lf 4228243487) (lf 918844285615964188) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 1008916279908368438) (lf 1892515) (lf 1892515)) (node (lf 3326223) (lf 108862053875782) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 738672808166719510) (lf 1543577607)) (node (lf 1360036) (lf 1144030862041055299) (lf 1360036) (lf 1360036)) (node (lf 59928820162635) (lf 918821190637289502) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298226494919463764140) (lf 1144031961552699470) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95117487743115) (lf 3228021) (lf 95117487743115) (lf 95117487743115)) (node (lf 7717953587) (lf 954862086713409588) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 954857684640317484) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1071941932861472780) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 878288799225069596) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516123) (lf 6641602571436743295004) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 9371954891426951331886) (lf 2056395) (lf 2056395)) (node (lf 17249067261) (lf 1071946881670430756) (lf 17249067261) (lf 17249067261))) (node (node (lf 121506572181645) (lf 918841538044854318) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 1134992876326469660) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 9371954895824997842998) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 1098992668690514000) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 140748494929956) (lf 13355835527)) (node (lf 3020251173) (lf 918820095554846748) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323533) (lf 9372080983420424912926) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 698136016694919176) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 105562780581952) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 900818893197967406) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783927) (lf 140747891392526) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230220957683957892) (lf 1008892084880957468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 783712102304301084) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 109963243012148) (lf 14967038111) (lf 14967038111)) (node (lf 2105569) (lf 1071947981182058534) (lf 2105569) (lf 2105569))) (node (node (lf 1286289) (lf 1144013269854871604) (lf 1286289) (lf 1286289)) (node (lf 125907840344261) (lf 7527046288075924013086) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 963875879145553984) (lf 7449927719) (lf 7449927719)) (node (lf 3195179) (lf 130852286480488) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 138005219033192) (lf 548869)) (node (lf 1581201) (lf 1135007169977540662) (lf 1581201) (lf 1581201)) (node (lf 125908377247941) (lf 9297933719155262193694) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 8265096213702441074752) (lf 16577847527) (lf 16577847527))) (node (node (lf 1122313) (lf 3277145) (lf 1108015258624950328) (lf 1122313)) (node (lf 59926403964941) (lf 1134992877669023772) (lf 59926403964941) (lf 59926403964941)) (node (lf 8117504253868195217548) (lf 7527055302971760164908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248919761) (lf 1130485978969063432) (lf 17248919761) (lf 17248919761))) (node (node (lf 25840603750411) (lf 3408255) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 1144019868133081152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 8264952088618760306734) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310421687) (lf 1130511268542185492) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30238650327047) (lf 1144021518205829148) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362575925) (lf 9371729701549977747484) (lf 4362575925) (lf 4362575925)) (node (lf 193520556769360) (lf 7822338320538517733428) (lf 193520556769360) (lf 193520556769360)) (node (lf 3219847) (lf 140754334040102) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3506491) (lf 5534662810227242549260) (lf 1204363)) (node (lf 10773348927599370608674) (lf 13423108174) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 963880284776317062) (lf 810734799580200990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 123158724870222) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004101) (lf 3162467) (lf 13490004101) (lf 13490004101)) (node (lf 3154468903) (lf 810742500590780460) (lf 3154468903) (lf 3154468903)) (node (lf 12322920481182758518798) (lf 900819992575393836) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9224480056519836713138) (lf 1062934733338279944) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206178758790) (lf 107214464483380) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796951) (lf 123154966773838) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 7896071250339426730030) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007723) (lf 891795194289283094) (lf 1007723) (lf 1007723))) (node (node (lf 100615985488019) (lf 954849988058832926) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992669) (lf 8264961085922410414108) (lf 12684992669) (lf 12684992669)) (node (lf 942147) (lf 900825490804703286) (lf 942147) (lf 942147)) (node (lf 3227913) (lf 138001863344196) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 140746884448268) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 1144026463994478659) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7181279307) (lf 7896071241543333707806) (lf 7181279307) (lf 7181279307)) (node (lf 130307900154029) (lf 8265096220299510841420) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624270987) (lf 3244397) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 95667175931950) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 954873083708735532) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 85221546852364) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10134659219) (lf 116561319952468) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 6715326497336932417564) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 9371864819434403758126) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 882795697320525860) (lf 2089087) (lf 2089087))) (node (node (lf 1286299) (lf 107213927071788) (lf 1286299) (lf 1286299)) (node (lf 17114341567) (lf 1135017067730141212) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 9298077847537477845046) (lf 1990819) (lf 1990819)) (node (lf 3277079) (lf 1130537660177088582) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764852231) (lf 3211601) (lf 936838887815708708) (lf 4764852231)) (node (lf 3154485291) (lf 1144037459110920259) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 954849988058923038) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 9371909876321398472788) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (node (lf 12148170899) (lf 864791193677463606) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 8265096202707324796972) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975031351) (lf 738675560569667598) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136283283) (lf 819740898585133084) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 774704903049543708) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 8264961099116549947444) (lf 16980386013) (lf 16980386013)) (node (lf 17249067233) (lf 140754334023716) (lf 17249067233) (lf 17249067233))) (node (node (lf 1288063580369010710) (lf 1135002771930857507) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1630403) (lf 8265105201110486532124) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 963880284305670208) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 10402725976) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 1071986464089030764) (lf 548875)) (node (lf 303139) (lf 105558351306816) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 7084333437505344225310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 9298122889031309770816) (lf 16577781927) (lf 16577781927))) (node (node (lf 145136138895364) (lf 3391835) (lf 9076861041537218084932) (lf 145136138895364)) (node (lf 59926403915789) (lf 810734804009386014) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 8264925065921484406828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140753462198480) (lf 137997836550152) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 43433863667727) (lf 3539327) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573461) (lf 117661167124566) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254355) (lf 900819992709611566) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310192311) (lf 137998642249748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256777044239291965458) (lf 783713199668355102) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4094074925) (lf 7527082315773431414812) (lf 4094074925) (lf 4094074925)) (node (lf 17248821457) (lf 963869282075787316) (lf 17248821457) (lf 17248821457)) (node (lf 3326211) (lf 10402725944) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3408193) (lf 7305577262904345001996) (lf 872488965)) (node (lf 11611185285) (lf 117661167280214) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614661) (lf 9371756724247253647390) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1135023667752697940) (lf 1941613) (lf 1941613))) (node (node (lf 13490069641) (lf 3309923) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 918828891647868972) (lf 7449468967) (lf 7449468967)) (node (lf 184723389923404) (lf 9297978762848117375020) (lf 184723389923404) (lf 184723389923404)) (node (lf 68727329300565) (lf 1098963530357309448) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9731956873) (lf 105562780491840) (lf 9731956873) (lf 9731956873)) (node (lf 65424767508503) (lf 1008922874427998292) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 918844286823923758) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 137998776336406) (lf 2056427) (lf 2056427))) (node (node (lf 118209782210711) (lf 1135014319085289502) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 7527136358968959959068) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 8265006136212335362102) (lf 1925349) (lf 1925349)) (node (lf 3358987) (lf 1071964473856475204) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 9076861011850404134926) (lf 11074117765)) (node (lf 12282290311) (lf 123151745400899) (lf 12282290311) (lf 12282290311)) (node (lf 99740291179273090748661770) (lf 918844285750181918) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484301) (lf 9298122895628379537484) (lf 16980484301) (lf 16980484301))) (node (node (lf 24740957888523) (lf 3260783) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 1135002773273673774) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 1144024268058640428) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 1130512367516958732) (lf 16443547861) (lf 16443547861))) (node (node (lf 7748434236364146507923) (lf 123158389719136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 711654508266242076) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 8265096203806836424750) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529086) (lf 90170356072484) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1286173) (lf 1135014320024813612) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 7896125283639350624284) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 1008906378532208694) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 140754334302278) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79187223900077411688054791) (lf 3293523) (lf 891802892078989348) (lf 79187223900077411688054791)) (node (lf 11745468587) (lf 711654512695427100) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386380) (lf 7896161313535881281566) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13503584176538181550126) (lf 9298167937122211463254) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308920467) (lf 954863186225037366) (lf 16308920467) (lf 16308920467)) (node (lf 12544308436063486623812) (lf 9298122878036193493036) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13798700558169410289718) (lf 936833944174329870) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12147925125) (lf 878307490923020316) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 9297933718055750565916) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 864790089736650804) (lf 16980353229) (lf 16980353229)) (node (lf 141304358772929) (lf 891803996086911014) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 14966579343) (lf 109963242799139) (lf 14966579343) (lf 14966579343)) (node (lf 55531042086981) (lf 9371954881531346681884) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 918839882334961728) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 130852286480472) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 140753327317100) (lf 1106053)) (node (lf 1351843) (lf 1008911876090257472) (lf 1351843) (lf 1351843)) (node (lf 56630151012359) (lf 7822203200455068467230) (lf 56630151012359) (lf 56630151012359)) (node (lf 197919140266084) (lf 9372081002112122585152) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 110510650499207) (lf 3539291) (lf 114356189331536) (lf 110510650499207)) (node (lf 130303739076749) (lf 918821195066474526) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 900818893063749676) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852679219) (lf 1130512367248523272) (lf 7852679219) (lf 7852679219))) (node (node (lf 96216999387271) (lf 107212988088350) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 112159850348620) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 7896026214343152943150) (lf 65426915254295) (lf 65426915254295)) (node (lf 17181884660) (lf 1130537656821645332) (lf 17181884660) (lf 17181884660))) (node (node (lf 12282159251) (lf 878301993499017246) (lf 12282159251) (lf 12282159251)) (node (lf 8389107757) (lf 9297969746852769595420) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 8265096207105371308084) (lf 827427) (lf 827427)) (node (lf 3424517) (lf 138004682096696) (lf 3424517) (lf 3424517)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8707610877302113878028) (lf 1409392645)) (node (lf 15369281669) (lf 138551887888451) (lf 15369281669) (lf 15369281669)) (node (lf 114362699792580) (lf 7822239229252087496734) (lf 114362699792580) (lf 114362699792580)) (node (lf 68726792429613) (lf 1144031966519083094) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2885787659) (lf 3539303) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 1008900884195442732) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206733) (lf 864785691690139692) (lf 15101206733) (lf 15101206733)) (node (lf 13724936101522781798484) (lf 140747891343368) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14026940557) (lf 13422952515) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 1135024763506229334) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 1008916279371497518) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711436586065756220) (lf 1130533258909286422) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10134659209) (lf 864785690750451747) (lf 10134659209) (lf 10134659209)) (node (lf 4228309039) (lf 8265006121918684200988) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 109963377229878) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 936857584546742342) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 9076861015148939018260) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 963886874261880899) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053954476615417994) (lf 1008916278297755678) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 1135023662652096590) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 109963243552820) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8265060173910305767468) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 85221547245580) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29139004465157) (lf 139647641436227) (lf 29139004465157) (lf 29139004465157)) (node (lf 516157) (lf 9297870667660967264284) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 9298122879135705120814) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 1062939682415673380) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478020865789331144716) (lf 109962840096803) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 954848888547295260) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 9371900852629469298742) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 1062963869524000848) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 9002947946860493013028) (lf 13355786375)) (node (lf 15772016811) (lf 819740903752515612) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 9298122870339612098590) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911023) (lf 129752774959212) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864371) (lf 1144014370574942262) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 9372080991117006307372) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 1062934733740933134) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 85767142006812) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466539) (lf 7084333436405832597532) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 9298023803242437673012) (lf 15101321431) (lf 15101321431)) (node (lf 17249050849) (lf 91269867831334) (lf 17249050849) (lf 17249050849))) (node (node (lf 1302673) (lf 963869282075697204) (lf 1302673) (lf 1302673)) (node (lf 11953940561512599404548) (lf 6715389548831227346974) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 9298077853035035983936) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 17181925464) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 140753998143606) (lf 1138823)) (node (lf 1351717) (lf 1144019866924638272) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 9371729702649489375262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 1135019269706186828) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731907717) (lf 3473761) (lf 140753326932056) (lf 9731907717)) (node (lf 1062952877763674252) (lf 1008893187614048286) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 8264952087519248678956) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 74775045799944) (lf 16443662515) (lf 16443662515))) (node (node (lf 711647915559436422) (lf 95668451541038) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1098977826827436180) (lf 1135019265948090444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12618104419557713788998) (lf 900825490267832366) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2097396) (lf 1130493676490096662) (lf 2097396) (lf 2097396))) (node (node (lf 14429708439) (lf 109964250300446) (lf 14429708439) (lf 14429708439)) (node (lf 16980123837) (lf 7527091322972686172188) (lf 16980123837) (lf 16980123837)) (node (lf 843811) (lf 9298122882434240004148) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 17181925432) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 1153029266142167052) (lf 4630683653)) (node (lf 1368103) (lf 112161125417036) (lf 1368103) (lf 1368103)) (node (lf 114362699792520) (lf 900825489194090526) (lf 114362699792520) (lf 114362699792520)) (node (lf 15906726093) (lf 1008918473160114252) (lf 15906726093) (lf 15906726093))) (node (node (lf 5033517067) (lf 3309929) (lf 5033517067) (lf 5033517067)) (node (lf 105015105872015) (lf 819750799357165614) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027399313) (lf 9298023798844391161900) (lf 14027399313) (lf 14027399313)) (node (lf 16443662549) (lf 698139315498287116) (lf 16443662549) (lf 16443662549))) (node (node (lf 1543675923) (lf 9664315427) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 1144052853481914492) (lf 105015642742935) (lf 105015642742935)) (node (lf 189121973370964) (lf 7822338317239982850094) (lf 189121973370964) (lf 189121973370964)) (node (lf 9445872513900345131196) (lf 1130538756467507222) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269787) (lf 109964250415148) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 109961632399388) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 1135017069474971702) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 138001997692998) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 9076536757075279380502) (lf 2617319431)) (node (lf 11141415048) (lf 1008923970718318659) (lf 11141415048) (lf 11141415048)) (node (lf 44535388921869) (lf 7822338308443889827870) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 1135030259721961550) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 3342709) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691405331) (lf 963869285968166964) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369477) (lf 963864884029276204) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826975260759) (lf 140747891376140) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10537312403) (lf 878296495806578716) (lf 10537312403) (lf 10537312403)) (node (lf 1007679) (lf 6715389547731715719196) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 9372080992216517935150) (lf 1663131) (lf 1663131)) (node (lf 17249067261) (lf 1130534359360454692) (lf 17249067261) (lf 17249067261))) (node (node (lf 8117414155484147122316) (lf 95668451000366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 1144000075715428380) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 9372080996614564446262) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 1107999867945271376) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 9076861023945032040484) (lf 11208417415)) (node (lf 3020251149) (lf 85771571281948) (lf 3020251149) (lf 3020251149)) (node (lf 130306960629957) (lf 6641611587432091074604) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 1130481580922486792) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7527046286980976582794) (lf 3506557) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325255864341) (lf 954868683783176256) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 7527082325669036064814) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 698140415546802196) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 7822203199355556839452) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 963880283500363828) (lf 17114587295) (lf 17114587295)) (node (lf 2105537) (lf 1130537658029604902) (lf 2105537) (lf 2105537))) (node (node (lf 1581213) (lf 109964250497078) (lf 1581213) (lf 1581213)) (node (lf 112713432342661) (lf 774706002561171486) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 1008911876090347584) (lf 7986798663) (lf 7986798663)) (node (lf 3244331) (lf 138004682096744) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155655) (lf 3309873) (lf 17181139048) (lf 155655)) (node (lf 1843345) (lf 1144021519950659638) (lf 1843345) (lf 1843345)) (node (lf 117111747289221) (lf 9371720695450234617886) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 9298113881832055013440) (lf 16040911047) (lf 16040911047))) (node (node (lf 145136138895364) (lf 3293529) (lf 1153030369411907652) (lf 145136138895364)) (node (lf 3020201997) (lf 1144000076923781148) (lf 3020201997) (lf 3020201997)) (node (lf 8707800064226900869260) (lf 783720898397323308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140753462198480) (lf 738675560167014408) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 43432789794827) (lf 3441023) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025196665124454420) (lf 112163608985676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269653250196) (lf 9297969756748374245422) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805995245751) (lf 1130512368053829652) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836371463) (lf 774708756708950046) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575917) (lf 6715425576528734748700) (lf 4362575917) (lf 4362575917)) (node (lf 23623114840) (lf 8265060178308352278580) (lf 23623114840) (lf 23623114840)) (node (lf 3227907) (lf 138001863180344) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3522875) (lf 7305550241306580729868) (lf 1597579)) (node (lf 10773348923200854310916) (lf 13423370318) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035937878814244998) (lf 7822230222052832739358) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 138551887888462) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 3195235) (lf 13490004101) (lf 13490004101)) (node (lf 3154468879) (lf 819749699845537836) (lf 3154468879) (lf 3154468879)) (node (lf 12322920480632667160590) (lf 819749695416352812) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2007157) (lf 1130533257969762312) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 100065222352950) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508531) (lf 138548129792078) (lf 65424767508531) (lf 65424767508531)) (node (lf 118211661586583) (lf 8265006131814288850990) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 1130512368188047382) (lf 2072827) (lf 2072827))) (node (node (lf 118208171532435) (lf 963857187447791646) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 9297978754052024352796) (lf 16980091053) (lf 16980091053)) (node (lf 548899) (lf 7527136373262611120182) (lf 548899) (lf 548899)) (node (lf 3260681) (lf 107762542248004) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 9076861010750892507148) (lf 11074084997)) (node (lf 12282355879) (lf 116553870327843) (lf 12282355879) (lf 12282355879)) (node (lf 5167996939) (lf 8265006123018195828766) (lf 5167996939) (lf 5167996939)) (node (lf 16980484325) (lf 9298113888429124780108) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 3309933) (lf 13624500363) (lf 13624500363)) (node (lf 1071952929991475342) (lf 954858788178526254) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7718215763) (lf 963880282963492908) (lf 7718215763) (lf 7718215763)) (node (lf 16980549861) (lf 76974068793356) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 117657408553027) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 7084261378811794538524) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 954858784151945262) (lf 1810635) (lf 1810635)) (node (lf 1720444884832141422) (lf 1130511269615927332) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1302683) (lf 954857684640038947) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 1144024266984898588) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 9371864823832450269238) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293463) (lf 1107994368239648838) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617434119) (lf 3244369) (lf 140748494667812) (lf 2617434119)) (node (lf 3020251147) (lf 1144052852273938467) (lf 3020251147) (lf 3020251147)) (node (lf 59928551661581) (lf 1008893184392675358) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 9298167936022699835476) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95117487743109) (lf 3277175) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308936883) (lf 109963377770550) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 9298113870836938735660) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798732086116386390102) (lf 747682759824424974) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 10537312389) (lf 10537312389)) (node (lf 1548459) (lf 7822194192156302082076) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 9297978767246163886132) (lf 14832804045) (lf 14832804045)) (node (lf 17249067201) (lf 137999849816102) (lf 17249067201) (lf 17249067201))) (node (node (lf 1288063580369010702) (lf 1135002771931029550) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1663171) (lf 9298122869240100470812) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1008916280579457088) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 16845176920) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 1099008061853302892) (lf 286739)) (node (lf 319523) (lf 954868679756480547) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 900815593589293086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 9371909865326282195008) (lf 15503777959) (lf 15503777959))) (node (node (lf 17716813830) (lf 3440987) (lf 936857580050448454) (lf 17716813830)) (node (lf 90673421238057828838834188) (lf 819742003264143390) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806795) (lf 9297942734051098345516) (lf 61028331806795) (lf 61028331806795)) (node (lf 17181819088) (lf 882790748243132424) (lf 17181819088) (lf 17181819088))) (node (node (lf 9961448981879698046982) (lf 85771571191836) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915996881045) (lf 123158725263456) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587159) (lf 7527091332868290822190) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372058511608756486326) (lf 1062934734143586324) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10256777044238822162438) (lf 783713201077731358) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074909) (lf 810733700068573212) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564942032) (lf 1008905279020580916) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 16845176888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 8707601870102859120652) (lf 1409359877)) (node (lf 15369347237) (lf 117661167542358) (lf 15369347237) (lf 15369347237)) (node (lf 110514274869385) (lf 900819991635869726) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 1144030867007455316) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1646729) (lf 3342691) (lf 1646729) (lf 1646729)) (node (lf 7449468943) (lf 94567664304172) (lf 7449468943) (lf 7449468943)) (node (lf 123709085556937) (lf 9371765739143089799212) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329300533) (lf 1130537656016338952) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 114908697059465) (lf 107215269789760) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258007) (lf 1135023663994601556) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 109962840358958) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2072701) (lf 85222218334230) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145159) (lf 1144001175226966046) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592303) (lf 864776895597117468) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 9298023804341949300790) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 140750642962500) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 7674584206371291693076) (lf 13221601413)) (node (lf 15503646887) (lf 138546787237923) (lf 15503646887) (lf 15503646887)) (node (lf 15772262603) (lf 109961766617118) (lf 15772262603) (lf 15772262603)) (node (lf 16980484269) (lf 9298167931624653324364) (lf 16980484269) (lf 16980484269))) (node (node (lf 42333143932939) (lf 3285391) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362461229) (lf 1144009972528431150) (lf 4362461229) (lf 4362461229)) (node (lf 16309199059) (lf 918828887218683948) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 936833944040112140) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 138548129792035) (lf 1220629) (lf 1220629)) (node (lf 171527639580724) (lf 7822131141761518780444) (lf 171527639580724) (lf 171527639580724)) (node (lf 1827019) (lf 9298113871936450363438) (lf 1827019) (lf 1827019)) (node (lf 141304358953199) (lf 137999715860516) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 33537050976269) (lf 1144008871808360492) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325167) (lf 8265060165114212745244) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 1144014369366589494) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 114359612014672) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 9076689887159191650340) (lf 9597689991)) (node (lf 11611234443) (lf 774704907478728732) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 9298113863140357341214) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718443) (lf 9371954913417183887446) (lf 17114718443) (lf 17114718443))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 963870385479794742) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544182333624451366932) (lf 9371909854331165917228) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13798732086115580952630) (lf 85221681332238) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14295408773) (lf 109961632309276) (lf 14295408773) (lf 14295408773)) (node (lf 1564843) (lf 9371720694350722990108) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 7822284277342989189172) (lf 14832738461) (lf 14832738461)) (node (lf 2105597) (lf 1130512369261789222) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140077751713934) (lf 109964250480692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412128261) (lf 9372080982320913285148) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 7822338327135587500096) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 134148673929304) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 140754334613612) (lf 1138821)) (node (lf 1368227) (lf 1135012667535654947) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 7895990176750040891422) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 197919140266084) (lf 112163608445004) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1122439) (lf 3318163) (lf 140751447720016) (lf 1122439)) (node (lf 846771849111306380) (lf 86871082909726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806735) (lf 7527082324569524437036) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986896979) (lf 936833943771676680) (lf 7986896979) (lf 7986896979))) (node (node (lf 96217938911371) (lf 94568939913260) (lf 96217938911371) (lf 96217938911371)) (node (lf 846776247694688404) (lf 954875280852942924) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 47834326425623) (lf 8264961095818015064110) (lf 47834326425623) (lf 47834326425623)) (node (lf 17181884660) (lf 1130538756333289492) (lf 17181884660) (lf 17181884660))) (node (node (lf 14429642899) (lf 864777994370547742) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 9371756723147742019612) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 9298113875234985246772) (lf 876647) (lf 876647)) (node (lf 3449251) (lf 138005084799032) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 1153012773467504652) (lf 2483134469)) (node (lf 99517413499013) (lf 138551888470140) (lf 99517413499013) (lf 99517413499013)) (node (lf 936859236700815496) (lf 8264961087021922041886) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792233005) (lf 1135030264822464608) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5033271307) (lf 3178857) (lf 5033271307) (lf 5033271307)) (node (lf 61026049777679) (lf 1135001673762045996) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432081) (lf 7822284272944942678060) (lf 14027432081) (lf 14027432081)) (node (lf 13724936101522781798452) (lf 140746616168456) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14026940553) (lf 13423370384) (lf 14026940553) (lf 14026940553)) (node (lf 93696104730989123407855638) (lf 1144031962760986710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 1135017068938100782) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1711436586065690684) (lf 1071941933532561430) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1237129) (lf 878307491996762156) (lf 1237129) (lf 1237129)) (node (lf 4228309023) (lf 9298023790048298139676) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 954873084379824182) (lf 1990887) (lf 1990887)) (node (lf 3162383) (lf 1130517868967493702) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3490125) (lf 7305649325995941199894) (lf 1105927)) (node (lf 11208532105) (lf 1008922871206674499) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 1135017067864358942) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1008923970718318670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9887797121270128132100) (lf 3178869) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 918833289694380084) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 9298077842039919706156) (lf 16309182611) (lf 16309182611)) (node (lf 139104664330421) (lf 137998105378828) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46731190509573) (lf 139651064135806) (lf 46731190509573) (lf 46731190509573)) (node (lf 499739) (lf 9371657643955939688476) (lf 499739) (lf 499739)) (node (lf 2056403) (lf 9371909855430677545006) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 1062939680268189732) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10537312397) (lf 109964250431534) (lf 10537312397) (lf 10537312397)) (node (lf 1441187619047702584) (lf 963856087936253980) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 9298122883533751631926) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 1071971070926241872) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 9076734923155465437220) (lf 10134610055)) (node (lf 15771984011) (lf 864776900026302492) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323589) (lf 9298167906335885885470) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 698134917183275016) (lf 17114718383) (lf 17114718383))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412501) (lf 109964048859200) (lf 64324987412501) (lf 64324987412501)) (node (lf 117112149942421) (lf 6715425586424339398702) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 1071941932995690510) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136348821) (lf 954848888547205148) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466523) (lf 900815593455075356) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 9371810779537410097204) (lf 17114603743) (lf 17114603743)) (node (lf 17249050817) (lf 137999850209318) (lf 17249050817) (lf 17249050817))) (node (node (lf 1581215) (lf 1008905279020490804) (lf 1581215) (lf 1581215)) (node (lf 11953940565910645915652) (lf 7084324430306089467934) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986864231) (lf 9371864829330008408128) (lf 7986864231) (lf 7986864231)) (node (lf 3326247) (lf 129752774836328) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 1152998479547695112) (lf 1204359)) (node (lf 29140078338053) (lf 112163608428579) (lf 29140078338053) (lf 29140078338053)) (node (lf 127008023060679) (lf 6715425577628246376478) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 1144026468960944204) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731907717) (lf 3490145) (lf 1108015258624950376) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 1134993977180651550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551622) (lf 9297969755648862617644) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16577880275) (lf 137997836812296) (lf 16577880275) (lf 16577880275))) (node (node (lf 783705509597364358) (lf 95667175841838) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 1144026465202847820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617969311018801217558) (lf 7527136368864564609070) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1024123) (lf 1130494776001740822) (lf 1024123) (lf 1024123))) (node (node (lf 12282159239) (lf 918821190502735902) (lf 12282159239) (lf 12282159239)) (node (lf 12685058221) (lf 819740899323330588) (lf 12685058221) (lf 12685058221)) (node (lf 942187) (lf 9298167918430513791028) (lf 942187) (lf 942187)) (node (lf 3408135) (lf 891820488761327684) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 8707754992490189996044) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 112163272900684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362699776136) (lf 7527136360068471586846) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726061) (lf 1135019264605536332) (lf 15906726061) (lf 15906726061))) (node (node (lf 80396297311661228071944203) (lf 3342697) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131404458746023) (lf 864786795630952494) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206673) (lf 9371810775139363586092) (lf 15101206673) (lf 15101206673)) (node (lf 16443662517) (lf 698140415009931276) (lf 16443662517) (lf 16443662517))) (node (node (lf 3422724115) (lf 9664315459) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 6346391615862070296604) (lf 135801968320663) (lf 135801968320663)) (node (lf 189122443157588) (lf 7896125293534955274286) (lf 189122443157588) (lf 189122443157588)) (node (lf 9445872513900345000124) (lf 140754333909014) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 237595) (lf 918828892922937388) (lf 237595) (lf 237595)) (node (lf 8523341855) (lf 954873082634993692) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 1144024268729729078) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 1062958374113345606) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 140747555405846) (lf 4764803079)) (node (lf 1360008) (lf 1135024762163740739) (lf 1360008) (lf 1360008)) (node (lf 42336231399437) (lf 8265060166213724373022) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324303) (lf 1144037459110920270) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95118293049483) (lf 3162487) (lf 95118293049483) (lf 95118293049483)) (node (lf 7717969971) (lf 1008905282241953844) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610195) (lf 1008900880974069804) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826975260727) (lf 140746884603916) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12147925139) (lf 783715955829489692) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 7084324429206577840156) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 900819993112264756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002337) (lf 1130537657895387172) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1302559) (lf 107214061289518) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 8265096193911231774748) (lf 614467) (lf 614467)) (node (lf 107598678076773038304034852) (lf 918844288031883328) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490079) (lf 140751447654427) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3539287) (lf 140748629147686) (lf 13355901063)) (node (lf 7315234859) (lf 954848892573876252) (lf 7315234859) (lf 7315234859)) (node (lf 121509793800333) (lf 6715398563727063498796) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936173) (lf 698139315229851656) (lf 17248936173) (lf 17248936173))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 963875883037933632) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 810743595673223214) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 738675560972320788) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650327059) (lf 1134992876326379548) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056347) (lf 7895990175650529263644) (lf 2056347) (lf 2056347)) (node (lf 1144037465621446814) (lf 1008916279774150708) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162371) (lf 1107976778201088038) (lf 3162371) (lf 3162371))) (node (node (lf 1843357) (lf 954863182198366262) (lf 1843357) (lf 1843357)) (node (lf 125908377215173) (lf 7822194193255813709854) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 1135012667535769664) (lf 7986798631) (lf 7986798631)) (node (lf 3457325) (lf 134150821412968) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p35747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475a8ffc7010a6947f61f1840ea3f7106c421c1110f72210a8fcc5550a9e14ba3e0c8ef0f8147de19686eca3eb0ca4122447f87c6013c23f51d7a3b2475c048c20f012147ce30e8638a3e3077c08e45b98b7216ec01451d7a3ae211a23fc481081911ce23f84730abd47be292855ea3db1bc42e351eb80be47628f4c82911d5229e47888a70b51237e47788dea2ff1e8c04451738dd60222048c5ff22fd023e0478001012120e63e687d88ddf09d41c046eba2e620e22ccc6ef0b321baa8f3c03322d1479610786010489478e08f81f50249477647b889b0b091fb61078329048a47743f651e18556090a8efc2a30249477647787a1011d476e42391d7048547661ee85fd0a2210728ebc8970fe947562e586168b7b181438785bd0cf9474e8e78616a3a3185c20d91cfa2c222da8e6c2ad048545a61ed85d909ca0fda29bc3e5085e45a229ac5350a9a14da8e5c081221547262668532a38f1a642f385c6a38b139c1fb50bd87c642f2198c3312375470e2fe851b083947068d1805f237f22f404687a9912e1ea21a4c60b00ea10a21a3c34706da0d228dec043024e46528abc20d22ad46ee10791b2a3731fc43dcc8e50f7146de1078243236b45dc04651b38bea019c12247c5841e04f41948245031e1fcc213c8cf0f890c8603d842682f308c40bc831d86420d9418e51b183821c841df8749215e07928d7c19d0af614ca8d6c16b0ad6140a8d5d1a91aea0e5464951a987160e141c38c9ea34f15242a183cb0ea9469637d84f88fff23543ff51a38be6185a8d0c5eb0475467e27b855ea33b0f8c2f5823b02c605dc01480e10821466e1e38340a3331714014428d905222fa113c20d006e0a34113519782ee0c6a8cac0c101f5464e10b82558c1a09528c8c3e30ac2158c208518f921a209e1b08835104d463619b8907920e20664768818a317030407c51898396071407c5187899e1a9246cc8f111b10476060811ca30b08641378028a307106c8b5808ea303017c8b6517f865609128bec60108370f7420d517b87ba01ac20e5179842e18242e3517782461e828bac2ab15891f9604587e522e723c43d1480591ca20128b8c615048645be09188b690d3225c434516d87ba106c045916b908223bc3d0512b803e44aa7cbcf9705f23c52439c8ed10e545a6024840e91eb171c395869f0abd1e4e47a879322cf226c2c3516587120f5a1fac3db07e9458e1ee8416a2c323bc420515f8a961574242515d841a089a399c71f0e6545663959158a2b70f6c2e783f4a2b31a6c2af515785f2174401d8228a2ab173c30b5153841e019c1948243069e1fb4477881aa2a31b5c39f514f888611aa8a6c19d0af607ba080c57d07a21d5a07ec0fd002e04028a5c56707f212128a4c7290af21c343aa514783820eec08681e6a28b12c434851438da61b042e35141872a18dc39b476d913e228441847418e520f142bb876d0eaa18141ce85650e8218943c2513d8aee44f289fc7270ad21b243a1513d8e521db41e287568a4314843cbc7970fb507460df858709d2074289dc56d0e811e16393873f0e821a642f085c68f07004c3c28782885701fc21551398e521bc43aa854d0d4944de2c4874b226b240444c442b87ca14b4305842aa2670f3c3ac51318bde1862897c5d1044d13e61e5875289eb13d427c855ea25b1604105512b804a0472894c2eb0701449e2b38488a24b1b4438c512385c60d0a890c7eb1039447e1f281a308551d663948758903f233c40f511d87c6085402a80289df3446c30b47bd91e21ef2464c8ef11913bde77c8ef70abd446e3f588b8a23317ac02a840c907b225c41e47eb91e21f923c7c78f0fd503260e580c8910b233c4425117818a047288ac3e50849444e1f28426a223183c162510b87ca442a34ec30b0bd21a7436c510f845a00a2883c02503611f5e88387d6a173197416447dd8f321f72398c71f0e61217e85c885ea21b1ca412a86090c1a1d62885c60f084d442610b8254a20f240c44c416f82c205bc01451058ace1402881c3e5085544061f2860f085543fe10b860f04a9231641d87b391ca1eca42dc90310b51efe46787be90272394462479d8f3a204a87ec7270e8143ee4788838a1f3226443bc90310ed43de3e6889a8f331e6442f50f591321622879d0b5113521f6450887c8f2f1e5c43d50eba1d6312c0fe8b56a1d707dc87550f1907a225c3f450ef8736436a876c81111da1f3a875c1f117711d4e3948752a1d320e447888b8a1cf071c0e5811ca1cb204447688f8a1c709b416250e18f3623f286fc0cb0c5a436a1a5c90111e50b361a583750599437610c821b0701436e136829ca1b31c9c1d386590e851cd638f8734a1af430c1eb47f9905a1f3647b87cc8f031e043fc826aa1ab08ac1cf8296a1a720b4407c8f7101d43461f383e90abd433e49b8933005143362628520a197053c3538502a1930b8c863c26d073e0e02862c1bf03a1430e85a882ca1832c240868a92a17f0ebc1d68d0ca17b179c20750bb8fc6048e47787ec8243048400e812290671e7441948a58f0222942d450b991aa242285bc4cd0a0542d647b88f4a16720ac858c9030fad42be48587df91421f7a480c903120142b6065829ca1570e7c14c47d39202240c415479b8f361f4a854c1bf07120742853c1c107620792852c44f0905428e315837b0abd) (ReplayFast.packedGroup 6 0x47328e1c6bb0b8d219601c846310c9413e2c3882311352196256886510c643ec8b0904e9087019488c82af108546e61718316a3670bac83b51a184ea171a8cec67f0b1d453e8b0914ea30f0abc334505789fa104241dc83b20ad186e30d88e4918b175405980390516035c46283f4a2fb139c1f94845910a21128b7c6072205454642587ca916b018c45a48f791ee23b28a7c8b722a945363128894848b173c122507982ca05322e6c5cd0c2d239601c88e48bb317641fb47878f0e0442459c2ab116541762898b0c8a37146c83c505ba0b6144482e51498a261f128a0c0c301f11ee668681891a651e1e3dc8786a27b159c837c5010aaa1212433c4e7161520ee289851520dd186e433883a8c33186c2c88618a27713f485e512f80ea4452886c57d03dd43a60ee820aa14711440644f4b9e923d2c2af42cd878e0b32839c46307e9413e1fa85910835240e874915491ef45bc8aa48f1a2aa173c01e88b921f60fda477c5f3083523b6031922491cf09f4179879e91cb118c8ad48d58e3a1a6438d48cf909241ca45fc5e30819036606c8028916b44cc30082ab109122ce08891b9048521264249075048522c63df8012915f08548ce48ad8bea413a455c5f923b522a610b910c91431cb4851489f87c622fa44bc05d23c122561f191c691270f748e14891841a44ba446c71f2281222e39391508e831d0489e48358956453a0f3c1c103cd08961068224844708341114229841a08a20e9c1bf03a507560df81d487e30f6c1f843f387b60fca0f4c1c103d107960e081e483c707040f1423f841e08fa20ec3dd0839090e10782428483083c120474d8e421d323a4c7210e911d1e390874688330f7420c47378e3e1cda3a5c7210e951f8641a87e08fab20d43ea48259142209242bc8a1113d20a645088568f1b20a43c647bb90521eea3d5c8290f55202644b88088f5b225c3d6478b912e1e2a443c897110d211e44b88468f8f225c3e347b5912e1ed242ac8d510a901064768040902323b4408482391ee208a3cfc8f70f3d1e2647b878890a723dc429484b9206212a05fc903017d205648188148f2b233c3ca486f919e239a3fec8e50ff909ae472826a90cf239443342e191e20b823c8c8f10f211ec647887b0901723bc40547fb91de1fea3bfc8ef0efd180e45a86028bbf22cc2ef486d9162177a2d4c8af0b5121ae45685a890a322ac2d4484f915216a22a0c8950a81213644885409097222c2a0482591261502411c88d0a81132e43784ca901721ac265480990da132a226c85108991ff6426844c8ff7212c22647ad909e11321b0c82506c11e7e411836085c32024170479590160b82135c7fd04d51e463fd826a817f1eb405f406d8f3e01b2020c79500811e263c8804080271e2400947878f0e004a3bfc77f00251e2e3c580128f1b1e3400951338c0201ac24a841aa233019490150ff80d64792190c3e50641436610a91a0a0ef1cac8c342278bae089a839c06b22f941c60e3914ca0d71c9c89d414d83920532352c72b0d491d4639487508eab1ca43aa47578e521d5a22ac3e708a907760e281dc8477085411d440b87c6102a208c3e3082118ae396862a8e7f1c9c39f473d8e4e1cf239dc7270e7510a61f2842885df086c17744d987d213620f7c1c703dd1d0e3938742a0d30e5c39a440d87c61032204c3e3081141961e5914882031ca40805063810243fa82cc3e32231412e2b690d8a0430194035904a917f11e4206441786ea0dbc1a1440f8be60f748e98416854340840db82a08327064c01443498c1a1a6438742458bea083c9188244861b0c341c042a1a042103c0399059069201a4835860f2476444a14dc29b06ce0a82444c42f22251fde2a083612266224a212c07507ca1424212440fa0b2418c0338349a0e2416420783e5204241cc832923f20c6083c2fa832923661fdc4148889117e455430b90690b9210bc29b84db0a7a142428a834920ed48fe91d902122e2103a91ec075222548ee0579020a47300f48e2523780ea48d63039112a2e301d4885447f8bc611fa864c3c7219144ce4508824a0eb20a43fb440fa04206e4207504f841e0ab48b848418af244ca207d06b20e641c482785f307ba408491a90590a26107442088ef110214f426d84e909ce41d483485e707c60124057840ea46b06dc8105233807a455487491c4a3d31bb43e4d1e90f9148c68b78616a45f10fc889522d913621c647b8870a38b0f6c2e791c4a457077c10551cd87ba47328cfc4fb233d0fde1ed83f6a43b083c12251f5841e17d48fa51db841e480c15b91da84ab01f410b833f04a9408690e9020a45320a43d5808ea43b023c83987ab105222fc90e85910c35489e2e691a2a39b144c20e488f841e473243dc54110f623b444752258bea4782911c07b220548862e7921f8bde18528eec4ef23ba21c290ec61920e5486e0409100a43343a48d152178be21852146c7ab051a185290ac84111de1e8404751ef8a5247ba909c7f70b5220a445747c580ce1f12908c5670a05002e00581108b3f19a42cf86ec918723c446147b791de1eda8f9c28b0baa119c8f9520f824a483615182d0a41700940924821920620841b05209827a139c01e815aa3c3083c8f05207805e0232902c8290f91480e2fc849d0835480608691808a0f1c041a345058a0a151428351d780d6)) (q (ReplayFast.packedGroup 6 0x3b6c76c85cb06d20dec14e81c906e2072c76182c5055a4ca41448ec1042a00a41f28ecb00d622b2994c1c9039626cc4d88028a64f0a24760516d808e45b473b488b8ad20e8c44553258492092c881532381aa074a990c24704bd4c7e0b881baa63b097410a8029046a171a98dc1bb00a20982324c63d0c92171a92dc4ab01aa074c92d92b2a633178c2f084fea62f435c39b52b98ede4ae298ac57b0e0206b429953138ede0ea42b892ed21fa1aec36a482f903220ba988c72d261f18a42af530d8432085c161530b89620ff421f50a5896219342b684cd07f24bec27f90a522854c2639081bf10454c1e18a92e4a60b09cc164530387c60f9c24146d58c8e18ec2e346c38d861b542e353018c9a122a97fd0f70b0d4bf687b8588a5f7107c21a51fd8bce42848fe92f981e2077297bc5550a9e14ca97ac1e725e71f5c2c352f1848e0b1a977c62708a94bb61d4873ea5d715c495c52e981520982973c16906394a161b3836304924a12972c5e904754b8e37c871aa5c3092412c52df849a0962165c6f90af21d52163c2cb06de0b1a96ec64d09054b6e262884aa5b3091c1a352d78ed24b5633b92cca5a705ac28052d1848e4b3e20b82c4a59b0f3c3ab481582560b22406c81510191de62b28778a59713540a652c9873a43f2963c3bf0e9549e60a79278a58b0e4c92f86b10faa23fc95d47798ef243f2961c27b0601051e3508146a173040c85c52c18df61d5295fc7210e3e38ea95ec5e90bca1d0a95dc6370e654ae61d490fc86bf0d7c13d8302a1cb1ac487252b78ec64ad633b91a4a567110c23647718ee24ac6365873ea55f09448cd52ad8c9618fc2e352ab8d4e41a2954c3b30e914a9e1c886b10e694a9611582e5062d4a0e1d39282a543039c95052a384560c5a950c0db00514a7e171831aa53b153c244445988b213b294dc82511f94a6636d817d068d4a5e28192958aaa1222234c82908d1241e4838748a527110c234529182e2140a872c39121ca1cd2947c8190fb54a0e2b29282a51b179c206528b8cee0f3c162807905914a26480874aa50f13440a65285822a0b0a43ac7d510e94a0e3ba9272a50304340f4527f872e18b439b527d82d20c6a93dc22b063149e6353831aa4ef01e40145275812e0982939c64f21f949c632880ed053949be3ee84a2a31f1c8437282d7231d49b61df8749215e079a42fc44310bd49ae065862d053949a6333874aa1cb4394182485f8e96217c251526786ea0a62932c8251215463e8c7874ca4c70f0c16452618dca1d2292fc38d01aa05640ea525d83aa496e42a87d090fb21f44854829905223f292cc503117f13fc02988bea4af05f436d8344a4ab091c161516b80ba1804046916b083941f62ee907ca4a700fc33590f122d1076e025817b038a076c2af52518c02090a0a3c14705dd416e03c905aa49f07ac905c077241606c2926c0310fca48ea925d13b0fd149260608129023d491e03d9234a40f00bc90386eb2389176627585d8a48b00cc8e0524380ba083c01987830896128c3cc884c851b0a348e8524180fe14ca8e7c02f0489088e17c8222a13f17ac8e7413b8276427a91fc52b220504ee901813aa477174483e52258bd601542085209811e480e3d488bd0c3147d640282d0a3e317cc01885d1224147962e885ef1df241f28e8c02d20470164045413b8276023c81151cf80aa47f28dfc08d0f461fac83e517188ae0fd244fc42d113d45b630a9149917a44ee3d4808ea25f173c890d1bf0c29446e2f7849323a14286029913a913f013c44f488f87ee0fd4262846d10aa21322fdc5fb111d19b628491028cd70bec85045978cd6165c33651018bba0fd2842c5fb005a4212850c5db045141ce2ee9072a13705c418d5091889e18aa846c2e30689421615b91b6a10317e402f802d092645b283ec037050e4572830c0670652487282ac03f0452446c8d1504d85c60f1c1a250478a8614ca47bc39f21b5212607684868f8b065c0a6413b815204ea309c03f0bba091417c883f0f1e08a21a9c28723b5091627383f6827706dc09d418b85f2455c89083528277427c0c5909100ea04ec2f691132136062c848842f211a186445c90fb0c2504ee0c5909100ea04ec3e28509048a440484042458a12091489747c5a0c2212484081b920aa1f148424849815e062c8b890908317418409d904d00c2426c28988492102427c12b85f320fa10742e8818a9093144c03082ab0c02212420e4613a4724522212c4951645062e8e791a282771094823908520c204ec0c5881d0fd6427c47b907c831741f40c58323213e41f403785d104b6416c85085ef0c2622e43f588f7a2ae45220c5c34f05f2452209dc0c100de095c8429081213e019c2fa91f506521fcc0918427116e4554846911d027647c40c54425a0c2426c0578425019641f414d8287155510960dc9055210a095c840909f0bea23dc3e284252121476e2ee915d21e20fda122c42f0489474e01e83db027a22c490451498372415247bc601036e06e4842906122924152122d08d2136413403185f5210a0914919832920aa06d483048178bea23da246c817066d121e24385470919233e300806b055a124c467517d807a45f28e6c6510d15416e16086092211146e82d85130a35240e48188e489af1c3c26b86a10299458e09e818a908b21148b151c780d2) (ReplayFast.packedGroup 6 0x200c16882a31386408c77549b38b9615740e485530a9615640e590fb0fd6089c7a5911d1e263e7a461c55d0a96181c889842d0916230c251828b1dd2119c25e8aac91870b4c46148c5a2ee4742461cfa70b67480c8e8458d8516117c015858d08ca262c7e78055054248ec3f387e9100a1ea416882a31386408c776458d8b1a15742a584890516021408d845f06d20dec14e8aad0b6604e2409c05d0bea17022d9c28b010a330421f80550396071c66085b3024a0b044d945b39e923eec925923a8b1b15742a584890516021422f836906f60a74209858d087a33022c6c05f08ca262c7e7805523e20a82169c4671189046e1bd811b0546117c1b4829d05a600ac2c688131cee01240238ec91f5e3b042ea85b290270a2c168880311861fac8f98227100f201c02a80491d0d201e74780471e8916362ae854b1db63aa4145804909163eb4233916c85a7046c151858d05a516ce8ae91f50fcd163608d845f00a20a8c0e581c9223a023c3d187a521f62014168828b1d923af42ea91cf1da10b4e7d782d12276201a08dc5b3248a046c743845f225e3ebc0e581c7011e1e9440291b7024a3b9208dc5d7243e491422f85b3225e18747d781cb038e089c3f38813100a18e48db846505a63a5c08d8e7a85a7487c22f85b3225e18747d785d7044e1f9c409863908ca20148db87e905a20b4c156930d0f52072c0e3858d024a3bb22c6c1cb038e04941ea845f005607140e3931d0416163477d531d897a021c02f910b1dd54c360e581c71dce3dc408dc1310235487e22f85b3225e3ebc76085d7005645743f588b9243e3b52922c0a308bd477e0e581c7266546de15782d0a2db0274556512f9eb6175c76d802b044e1fa43d4883d225e0124754855d0aa6152c2ac81cb038e408c0928ef6a25f3b6c0158fad1e27119c1fa45b388be0da41bd829d0aba07240e2854b0ab2072c88e8051091616cc7d68edb1e26119c1458b630462325c0ac850119a116ce22f80470396072488e802b0b6644bc74781cb039244747d385ef22924752897c4670baa1fbe8f988c7107a0fd22d9c1cb0392447476485d51daa17bc8b6445f86d20dec14e855d0392152c0e5845f0b66085410e911d0052122c3f7912f051649149958ed4a25f0f942a5855d09160dec0e283711db240347d58fbf225e0b147bc82ad13b603544b1512f8bf200e412b8ea51fee017c89747ef86d20dec14e85b30396072410a80290a96157488e848b08be0dc44df87ef1db240347d5846312363f4c8db932902620b228dbc2af02623bd23f7c36906f60a742a5855d039607242d9911d09160854014821d08be0dc492282c50fdd16ce22f836906f60a740e48371039616cc7d789bf236e0b24162821700520f8c8ef898b0262246a8efcfaf038a257476c8f5501a64cc28dbcfaf0392072c99491b70fde40347aa82ad006e3de410b933100511fbe99481cb038e04940e481cb147e085c01483e30fdd46de99481cb038e3b6c15781251d753ebe7d793271db116ce22f836906f60a742ae81c906e2152c0e5848b07c600a410b82c5138628fc9948faf0b663b627d7c28705163d5251fca3f055e0aac7bd4a3f8aba154c2a585591dce0ab477b49c38396071c09247e39ed20aac77445b39d863aec76082ab05124ca222fc45f06d20dec14e8faf0aba07242a581cb0b660a241458ec1042a4474014848b07ca3b2c3f1898b1d9e28fc24a8ebb1446439c05684388fc70a2c1f28ecb039607241448ec1223a3b242a5855d09163b0c1bd83710fc60b0c75d89c3055618dc4ed47e380d618043f18e7713d300cc2e049c39d860dec1b483710a960b0c75d82ab0d0643f44f445c18396071c09282a3236d16ce1b4837b053a3ebc22f85b30a96157424585c121ce26fc098898a93830ec41eb49bf8392072c4df89c10051262e4c5846508c23b224c5cecf08ce3e8a4c3c12d21cd17061bd81c906e2072c0e382c326521fbc01489c3130e17044df47ef838e27144e0898b0b83043477484671d7516ce1b4837b053a3ebc0e481cb07c600a42e0836906f60a740e581c907c600a42d98faf0aba152c2068489039607241f18029038e261c4e1911d06e209743f1930d26521a0c0868efa8fc704bc87344a38262439a22fc36906f60a747d781c903963b647bc845f005208542dd8f550fc63eac8ef8fbf09461fbc2e2c7eb24763fda2e0c5c10b7617140e481cb122e02b498e51dfa22626ce217825c8fc70da41bd829d1ef208547aa8ed9050e16ec83e87e30246245c2518fbf222602b412e44a38396071c300806b0945117e1b4837b053a3ebc76c865d08be3fda251d1e10486477c77a445f9ef20f947df806b0c020f8c7d580391cea0dec0de81c506e2173c99b883d108e0fdc1fa88e50836107422f84c510462174251810305560b0c4b180d513654cde30088bd0c294cce097811a9f5f07240e5821700520f8c1f28faf1db23eac7df803926663d5412b8ea51fee4cd602f85f3225d4cce1f18fab00720a1c998cff712360f947df8891137a1fa405687a91d4a4cbe02f808a9f5f152c2ae83e309160f9492282890bae27047d78ec91d9600fc76a85f3265b3be44484faf87c6119c2328fa307c61a0c7d7524587ca0f8c922828b1382119c2328fa3123612f44de52459d923b2c76085d504ae39dc9228ed4a657))) (q (q (ReplayFast.packedGroup 6 0x2774562809f00510a361b8837b0f4a0b0c2ae886506d2248414b83530446152c4dc84851dd2118c5128a3d050e028666080a1051928f67a090211dca180424a80b3055647ea512c1c9039600a44df8eed147926e60e481cb009200a405789b9144a3bb614384951dc93ba67a28ee91ed20a1c24a82ab190d287e5838a7901aa2aaa432c7a510c9261e1438f4490cb0dec2ae854b07c612141a9837110c924861a982230aba0dec0e483710a96072c10a911d008e121401483f30f4a21961618921130e287c7738f69092a01944324a1f8c020aac77489031de1261e4ed89df08c6125477449219d863aec459c4950556277a3d2c98704450fce1f282231d963e7c231893b025a0f947b6837b06e20b0c77582ab13b50d4e11181c903960fcc7da83e506a61bae10a804700510d4e1a98f711d9e088c1bd836906e20a5c1508287025a0b0c77682ab013e4ca21f9cf7104460d4c1f98ecf010e180403581cb038e049477680b3116612747eb85d78cfe3f821f9c37b06e204b41614353a1ce3dc4767822306f607241b4837103960b0c77682ab124224740148047052e0a841438aa284470d4c2eb822307e5139e2738eca8b830a1c7b144e789263b6a251c49309590fce2ae81c9038a152c0e58ed51d423f3c7dd802d07ba017c25184e7050e3d4410a911d090a10e47d38bbb143e288c066802900a23c2c8bf90fb0f06054c1f944e79daa3a847e78fbb0946017c016855d039207142a581cb09ce3d4410a911d090a10e47d38bbb1982288c0148051046e3c2c6bc815901121bac1f944e78946017c01681cb038e420404591bf1ff61e8c2c887b122763bc42e0812505823dd2251c05f005a07240e581c708c63e9c88e8f51050e022c8df87a50b2220148c08495241e3bc2111c5d709463a842738ed50396072488e8f51050e0f9410b802900a63c2c015808f0f461fac1118f8c89cf175c1a98ea109463e9c0e581c907ca085c014802b1daa3f3c2738f5100a23c2c231808f0f4643ec8be8fe49e2719fc8034e878d761a92273d07d21e241ca251c3530bae07240e58ed51d423f3c7ba84a31f4e447412e44a380ba00b4231808b0f461e8487d812307ea164444b82431d0e3bc21a9c5d720463b547fd8ea1005a44bc1a984a31eea01748da85fa89470f940e481cb042e00a402980511f4e3d4483e87e90f5247442518ef086a7175c750912f20460d4c7898ed51de23fec273910b1ee9139e02c908486a73c2c2a58559085a140476a842d1f4e3f9427383531ea2071404787a30f4a43ec402917d22da035425e8a7ea2db072c0e483e5042a00a47fd920d13863bc4157822d19110d4e0168352a25f175c811837b06e23eec89785d720463fec76a81cb038e210c0928ef09ef73b0c7bd8f6d10863b9a897c4a30591444625990e6a17742ec12150238d02021a80cc051260d3ebe4a4853b12893dfe06a8aa29e270dec1b881cb038e049488883209d0f0a8c4e145d7a412175a516c2cf1555175e2eb8e9a908702cc24e88428baf021c0e481cb0bae482473b8e8f223a3a1c8f2898b9d5219fc75a48f191e218243028f7e91e340643068f7a9027017c20e45d78b9e07240e285d70c2e48cc45c88bd21f61fac3d4808f1cee39fc01c907d07ee45a474384db1d5a0144403c31502f5175e2eb88b90c31175e2fa85f30392072c87d87eb2472186445e87a9011e39dc7498e8b1cfe41f410b8e8700a20f9401445c58c4a45e22e1c3e307ca10ea2dcc513145d16360e481cb145a28bc0144477846e0a5a22fc1c90396170c8cc42d388ee1032113c1c9039616e208dc5b50cb5021e22f802b0236021c7d582271d4a011c0228faf1eaa3c3c7f484e723b50a362318aac844f046c22f80871f563b6401582271eaa01447878ff7051a1634169900c8b1b270c16088131ef10b4e2f788f109ce3fa2146c11b08be021c7d5802b1db2089c7aa80511fee3c3c77a8059240e3fa2113cff720fa1fa43d491d10116479477a805d201a270c1608f78810f01540248f551d4a089c047405b80b6021a113ced90b8a1e8a08dc45f06d20dec14e855d0a96046c146858d0516089c024848b0bae0284789880705a6262c55642d388620b4a789c28b08ce2ab22ebc58d0516175c233912e8baf0124403923505a73e7c7d385d71e25089e22f811b051a163416992351d26408c23388070bae089c3f588b923463a82811c28d08be0da41bd829d0b1a408c169828b005644bc40382270fce1ecc89d84a31cf544ee05980d6a25f15742a583eb09163302169c45f051a1634811855d0a9644bc1f5846709160b4a897c8071d1e175c2168ea11d263c4e2f98ef9044d0b4e22f828d06d20dec14e858d20460a2c2518e7b05a63c4a811c28b06d20dec14e855d0a96122474b846519823c4c1f5843e9e2707145b1836906ee201c747821d00a639fc2008cd102b20c5c64b458d805639dc0248047008a3b247d78ec11d7a3b5444887e9107a4714768428d88be00ac1468ed50b963c4c925858c9e2700ac0e481cb223a01447648ebd1da24714461d229107d16367d7915d1d810a3608d845f00560da41bd829d0b1a230c02f828d13663bc44e182c11eea18042e049b380be172c2f99120851b017c015828d05a63e9c02a8f510fca089a146c5cb0be60a32461c02b11860a2c7dd89b30f46) (ReplayFast.packedGroup 6 0x175c3d1827921f603fc0258f0f239e3fa22fcc37b06d207140e58043053203fa2ebc5dd007e1f948ae45c1a176457221cc09502763b64254837b06d20a6409481278aba07142a581cb01fa03dc0278482812b04ec76c84a90aba07242a581cb042a013421c8f79012a44740148fab09060f948c48fbf00d618042e0812713d23a922e0c13b1db2072c02681c9012a085401483e51f7e10e47bc837b06e23bd416188b2812b02542eb8f32812b17047df84391ef20dec1b8817d0bf23bd424a82c3012a45d22fcc06f1d4a10e47bc85c11f7e180402b813b1db2071c04787a10246090c15181290241175e2e08fbf08723de403b88b51de902561bd83710206125415580830586025469745c180fe01d475280571e6610e47bc8ff70bea1fb47c844398872015c03c807301023bd47528fbf092a3fdc2f99182887304ec76c804d042a12a40e481cb223a00a41f28fbf0b823bd424a8a2704ae10e22e0c13b1db2072c02684a90a9615740e4911d090604a48c4413b819604ec77a85d71fee1704752802d00ba022c3d190fb0bf204ec77a84a90aba152c06584890392072c4728fab223a416403d843c8bf317047528f551fee17e47bc805d249917e609d8ef5019601e404345d79ef201e404f45c182763bd4065806f010d117e0e481cb0dd504ee065813b1d4a117c24a8fbf00ea021a22fc45f1ef2040c254855d0a96032c244837b06d207141b8829d05860aac5bd8d3b01aa321a22fc13b1d4a032c03980868277040c254855d0a96032c244837b06d20714042813b013e0a7409c808108be3efa2ddc015010d04ee05980591ef204ec799802d23a21e84155810e82773de402c91d10f4216ec091921d064604ea2ddc5f51fed04ee3d0916100b207240e391331f7e01fc0d8852d027602447c8410f841e1edc0918243047e043c2cd817f0efd117e24a845e8b1b01ec4e144e780f20492251c3970e6d118e85983d688bf29f455780d5162910960498138825b027c0968e7b00f2097a1f9c8b102b5088e24b8ac4825b027c0968e930102097a096ce9b0826040c04f85530ab204b4745807d1d0614c428982231d2e04e42124223813e04b4745807d1d06144c2a98559082614c473b837b06d2071c11182af1d521a0414e8ea5051630040868cdc8447027c0968e8b00fa3a0c2a98559082614c411183f30a2639dc1bd8369053a3a941458ab3097a331a1f9c37b02060dc4169c6810591088e04f807d1d06144c2a98559082614c456484bd1a6504b604f860100ae47843fa8123108e22dc8ec8eb11d42489c75687111d69029e37c852e8143144c8b5409f844602bc0438223013e02841b4837b025a0a5c1168227045e085422f80a70c8a171c1f28257045607142a9837106ee15640e381b7037244141a08531145625c44ce89ef13fa16340ac81891df904b6111809f025a011c0e481cb026e433a096c12d0446027c04380a1014e07242ac81cb026e433c555804507e60a1c8828eff10ce3d32096c0870446027c0508ec11da23b240dc8ec50c263af2053c223014604b40e581c9014e00a40438223013e0b4c340868508c6095c2e081371235118e1bd81c506e20b148ef8a3f12c64ca406a89da85a7072c0e480a70052021c111809f06f60da414b825706f60dc434082c523be28fc4eb412d83960724053802907ca021c111809f1d96028476486811db617e476a85cf0c2a22dc8b08ed1238e06dc75f40a7810e088c04f837b06d207141b88215042e0a5c3408685058a477c51f932912be276406a8edc8143178c024843305a5027e050809f0bae021a050c223025a085c48e81c90396028412b80a707ca26e2053c0a71f4e3d442318039050e17741a9d15d21e20fd2053c55d0aa6152c2ac80a711ca240c41f85f30f1e48ec7a540a79f3e3d142f9923b0ba23be2050c223025a085c48e8ec904ae3b547628ec1014600fc2e781c9038a072c01483e51d9617cc30a88b921f61fac1fb822922ae136c178817b1d79027e111812d042e24740e481c504ae027c7608ed51db63b24762803f0ba2488445c90fb0fd60fdc114915709b60bc475e804502f5027e111812d042e247412b84e7014e027c1f984a306a5027e2ae8223025a152c10b891d090a0da41bd8257052e139c05380870b76027c0508aae814f085c0e481cb07ca183c01480a72225139e7678fa31fae3f3c150907d0bde173c77c40a189ce186c23180a08c373e7c2498fac8b7707240e58029137e16c42df865b138a1a3c25587751395128e14384631ea23d6c30d84a287e7261c764428d83461c041a2412d851a439c146812d04450d4e2ae85530a96156476582871e950a36146836906f6248414b83530446021c3d283f30b7600dc14389b124761f9c3f487b3107a245c47287e2922f178c024891d122e02b4206845722763bac0248227111126c677882ab1ee916ee7a082ab1dc90fce3d2837106f60b0c146836912420a5c11181c507e616ec4d8895f050e03547a489d91112457a1f9c353051a088c2ae81c90a96072c48e848507e626e60518028923b07240e583e3009200a23d2c37106f60b0c14682231d963b0c75d82ab0f4921963ad873e8f4b0f940e481cb0f4a089c0149113015a24723d2c09f014e2b02146c35304460dec0e48371039621943d282c3051a3b0c75d84950556)) (q (ReplayFast.packedGroup 6 0x17602b8fa7006600ac0e281cb1f76017c02e8f51052a013407f80f708ae11ec0458fcf0f4643ec1fa81290b223bc424a918080bb017c02b8fa700ba012c78585dd00be00cc04587a321f609147f2405d80ae3e9c2ee8033038a072c04585d70f4609e487d917101fd015e01581c9038a072c1f1804f090211fc07f918904f20a547a8803100ba3dd410b861b00523eec02b807900fa022c7788f2f0f461e843f5916122ba446444985db1ff6400c478813080bb00c4042805d01161e8c3d087eb024645742c8889704863bc4151812b0b1a10f204ac5e3113d00b68a492208043027c0108079010d008604a80211f763b2c2d98eea8043025404f8057026617cc09d807d030600b404591810f421ea48b088bd00423b848e38eee8043027c03e802b092a12740108f290d023cda010c5f300ae00ac0108893238e06f40e786811fd9073e11e88f10be600ac7d18fd71fba189444a85cd1fb506f62f99154830717cc75f808f0f4245848e38ed08277027c02b802b027600b475d8ec3115622d476d86811d9d04ee04f8057005615742a9854b0ab2022c3d0812302763b9c2fd8ef70cfe3bea09dc09f00ae022c3d081230be6460424a802b11da3dec3408f70826700ac7788ed510863c4c7fd4131a29a3ffa050c6810055025604f8081010f021412f400b8016063a038c1330126027a02cc0150086027a022c47b231100ae01580591fa6021c75284311f7e3fdc0388fab012a3d542ee9219005601647e980871d4a10c47df8ff71fd201c47d580951eaa177401f81c9038a0fdc12284db1e1e01140bd82f120a9021e0158085010e01c421d408780e23eac04a8f55007e021c04680a11e1e02547aa80711f56177401f837f0aba07240e285530ab21e8c87d87eb07ee08a426d82f102f6076c2dd410f83c21fda043c0a11e1e0f9402b805d1ef2186c0258086814302547aa8fe900e23eac2ee803f1186091204ac095002a013404340959fee00ac04a80af1d4902560388fab0b9e08540e481c5039600cc04a8fbf07ca00a47f48057240e3c3c04687a321f60fdc8f384db100e403a04ac5f300e23eac2e780950142089c8e840a1819601c402f85f31f5600cc1ed80591cea06f477a808b2302027c3d187a10f5201dc03c812322c222f47998f79102648848dd85170306490a04ac05f00e23eac019802b00b23f4c0e281cb038e3b6404a8ef5025603e4888845700f20fd40908f79106e0a8c21c409580e23eac02c8e75037a017c019808b23021e8c3d0849921f64584447881280e301647e980711db204d409d407180b23f4c01584331d4a3fa404a8f0f00e23d540e581c9223a00b42168fbf00be0f747fb85f31cea06f40e281c7011a1e8c3d0812322c2204c8e3841b0a163ccc03b807d1dea3de40598499041e43fc121878305ba0ad4158810d056e29b40e787f6812b01c47aa805500b23f4c01584331d4a00b42168fbf00be3fdc0e481c5011a1ea445e9227201e13f4403407180b23f4c01584331d4a00b47fb85d1085a47047df402b805601647e9837b06d2071c0388ea5014201e4040807d1dea3efc7998095026a0a7476c802d23a202cc3d187a122c209240878c0f17f20b3c1028c3c821f0f7402b824d0492043c3c1859d24022752087c17f030234340868418812b00ac05080811f7e0f7403e8f3300f23bd40388ea5012a3eac02b80591fa6071c09d8ed9005a47440598a9312621e8c126878302fe2b9a050c0711d4a02547d5802b00b23f4c0878ef5026201ec09d8ed9005a0282087cf7900e23a940e380951f5600ac02b80591fa6043c799807f1f7e180415b813b1db200b48e8918115261e8408684398246090a15bc0591fa604d476c88c5112d043e7bc80711d4a00ac02b80591fa60adc09a8ed9055600b48e880b3021e1e8215bc0711d4a02547d5802b00ae01647e981c702763b6401691d101661e84860810e80e300ac02c8fd30aa6156403a8071026e3efc7998fe90a62417204ac02b012a02047df82b70be63fda15bc02b012a01cc752803300ae022c113c7a9117a45547fb4095805602547528033044e02867bc8ea51f7e02847f442279ef2025475280330056015c02c8fd306f60dc403d807f1dea0b0c79982ab01162b043d08135021e02cc76c40a180ae18040508f3300ee3bd48da8896812b3de4015837b0aa60dc42ac806f00ea01c477a82c31f7e3ccc7f485310556144c699402b810e01647e981351fee01647e9813b1f56173c04a8fbf246a4034113802b056e0fd422b8126856f01647e9813b1f5643ec45c9220844f3fdc02c8fd3012a3efc91a900d0bde0f9409d8fab0b9e07240e281cb044e03dc30d8029064209e47bc82151dea3d5403182b7007e170209dc04f08f2462204ac0591fa6049c23c8fab08ae104c7fb837b06d207142a9855903960254752804301ee3fa40db82991e6614c42dc845e812b173c019809507e9049e1bd8369038a072c07c80fd009a0a6204ac03300be45ca02cc4a900b204ec76c809506f60da414c8133024d016621c8ef51d4a016404a8f550062022c3d18f910fd619ac80785f91f7e12548c085fd20261c4480a45f9812a04ec76c85f9009e0f8c12c861b8392072c10b8081005117e604a8f551f56177401f84a90a96157424184391dea04ec76c81c5039617e475280590116) (q (ReplayFast.packedGroup 6 0x4b1a7d1c6fb05b93e7e2748734915f192c4574f9181de0a5a7c6c701035a0d124ebc56b13ad3dee23287369ec70b8c11c90c90e563d8a454c567252d15f62be83d111513de61c587349eeb1b2c7b8c76f0fc93db63b7871c9ed319748e64f6385c643241e3872d11893d6e31e90909eab1b440b8831c9ea318143874f4d84560a6a7a2c76f1e893d263ad86fb234e1cfa7a2c64f04893d06367823306393cde328829a8263040433781309d3707c463b49d984620c72454c8a91d362762158c24705613cce326906a9e5f26fc4864f298342108429a4f138bae3c3e85781e49e17175c92b81e49dff15142aa848a9dfb07ac0dd4efb879a41c2096c1b7025a082a10dc21b1cfd3bde33b81009dc30ecc7704ef5a58e42e40f34ef18e6e43843fb4eefa16a1f343fb8737019618b447b4eed8a864a72775d0b50f9a0e7c2e087f70e6e0dd49354ee982d21c2a773c72d04e20e0211cc39f04721b3c18c4ee58cba1a2a770c8f311fe06662c689be832706640c9470b81ea1c2a76ec6cf0e393b6e11c86cf06393b663b191a49dab08ac12d4ed38d4e3b4626691ac9d9f0eec0f34ecb83920b948634ec1872e3b048624ec98d9e1c62747c1191d1d3b1611b816d063905ce0b992f89d87087418b4ec1a1c241a275fc10302593af625891cc9d7708dc8c5416382c605cc0144eb58a860772758c56713b93ab61fc84869d530e848cb4ea5a44a0982750c17d037522a612a88a900f204b274dd05b115201f40f749df87f6277a74bc37506ce0dec73a4e9386ea0d9c18c4e8f822e00a2745c2e70d493a0e17386bf2271210637c88409cff0b940144e7b873e431c86e82e70b8d24862b383f9124213fa385c56f03b91c1638587049cef440c21e4e75a1ba46841c04d3b8ec61a3a51fc2e7070128f61f183e508690c7e0c481e8853f0a7c18f4a2584720a6a4fec04f082127a634f85c693bf10fc21a8075220527761fc848293b708dc14d49d98afa0f443ac49d782ee077233dc67b0b8d1c1638285c693ab091c4e5c0af04bd2716138909093870eb486b49bf90660f5a4dcc14f13631a9c282498b874a03d414e49878cee1a224b1c18903c9257e1fc891c92431554241491d82e2141248bc8ab0d1123c6171819b068923961fc8504918b171c45a825306850a7e1ba829e916b1bd437f85c6916705a41d081dc916302bc1158260915f0e7c11c88ad84da0a62455c6710cea171a44fc721226d225e1c5931691270e4c92d435f871a0d7a2eec5dd20a9223e02988ae8dd71b44375459d8bce16722aec56b0ab9219e04b92de90871334969483f89564aca41ec56d2601202e1d0927c90130f8440444cb87c2202a0e1c3e1099502fe0e180be8f2b084c3ca42e184260b823c0c2110f0109ae108826a8f2308443c847fd87be1ff2226c3df08991eb61ef87ac8ff70f7c3fd481787264c8a403c3b924c109161d182448fef0e5c0e947f1807e44023f6c06b24a117662b892b8807b00f42ec47e98c0e48fa3f3c395257501a603488928257179409540718bce01c230dc3e50c351de61ce87788fcb15c497647e380aa43623d2c3bf216224043c7c5d703ca1b6c0be85328e4b0f3c33d824b21c51c8e1eb87f9264505d60ba81dc8dd70b8c8cb467f91e642c448085f983ce176e15792c68baf0efc3a445c1872e1f3485a90c524f241a22ddc247233516e637a86ff0c9116ce2bb83cb0ea9158e2b184b50b1d1676204856f23f91636858890103ca0cb43a4455d82ee1b4428145598ab2171c39582e7218d1566125867521c5148633b850b8ec6040223dced31da2157a23cc52103c90fce059803507e5117e2c38439a26a1d22219c53b21990d4e1e3925485bb15f41e8875485a7110c2a042b78a86153415ac6d125210ac60cd83c906810916365873c844f0dd41b2822b0531078616282c9018249da0edc39f0456499c93d41cf86de0d8c328829c837b1be438b41838cb241aa09dc3cf0cee1d4a099c6f723d904c61e8857d02021d5433991ec825b0f44886412b809a0a5411d412988e211f42af41258bc21712050c033266902563918725114901c6029905680af07240e5805680bb0fe421f4059a462090a022c6c90e7d00ae03b812480430164010805d1d2e011473d812d00563a840388e93087a125403285f308fe106c8a78e8e80e3008402c805d1d42011473d812d005607140e583e500e2186c74582ab102e23b474787f10902201407f827905a101c6750812d002a013c747843f102e442c745405d805601141bd837105a601c410b805d004201640228e7b1d3604b40158ea101423aa415785ef02523a4c1f2861b012a012c74792331cfd04a60e481cb082612744ef8d2f0052013c21d4071804201640228e7b00563a2c03180711d2622ac3408ea880e33a2c09680950d023a3c7548ea10b9e22b202ec059004204b4015801500b901160108059025a00ac0388015025204ac022412980420164038807b1d2601e4745802b1d2e233c4c540718042016409681c7023a008402c8129025901660388059012e027a043c5dd0261016602c8087005504c601f835281f301ac455408b807e17748ae4087838a072c07b865101f1017609a8044804300840434057842a01340144021a412008402b8fa700ba0f9430d804b009a3c2c7a885dd011e3f943d190fb239d) (ReplayFast.packedGroup 6 0x13620b1c3a104360c6c18c821502c54d6e2b78482a6b34d4c4e052f3987e2fdc40b8b4681d303a4014507985ca41e23e2c2e50f89046e2d5811a83c74bcc0f15357957a258c564507786da41da9aac7cd102d10262f1840893fb178c4fe535387120e1c1c58b6ca6a306249a747d78fae07929a7d2f303c94d3654a80d514d90a7e1cf804f00a60a7a9a5d34115214d26172815f02994d1e0ce8530a68b2b0c1678aac9cff437473f8380a687215c2c4407780ee01bc0dd534195120b3c545533f87624cf62c487d703cd0cd61d68334a677118c0f3533987624bd299bc38707162ada99acc81072a34a277ac901216209b41e38ef4a62f02a498b5333a3024cc641c896282f7007c00a817aa2bf1af48af51e18ad24782995c3b3076231e28dfc1bf02b246fc8c04539898614e2928c3970f9a42d43fb873701964942994c34b0e6d4c9e16b9276a647067c1288346a63b05ac0ee5317849e097a421c56b1085105e123841706a54c362f2823aa45348a46cf53078ad614024f4d0d113d2157a980c5e70db14be632a86c70e794b362bc92cca5db08c40518258a5bf1a8417752c385ae0cde1db8336a58306fc0e08b52a57715a427f52b9832a4702959c6d1213546360c4918c8e170e9438541758ad60e940778174a55f1a9c876529d8af647228d0c3c723414a5e1ce83c11ffd4a4616b90eca4270e740224305870a0c12107c20f24260902450d31111414a3e1c58736a4f71bcc93d527d8de61bf4956527b8dfa1922152c2a5066523d630588f4a4f31f6493bc265071a1e7a4c5c651131549ae1c88732a3e706e40ee4f13820647ca2ddc3c7048e0efc2dd8f130685060e1d38182905f0b5c1d6917d105e0cd2933c22f04b543b61c790ed230149860628454a4b7009400f811ea4af1be48e4525587360f62928c62d05351c3638691c8a49b1a8c26a82eea3370f0c1cd919aa4970bac1a15245848e0f1c7dd430385ae0c0a921c247078e438a87fc3b321fd48ee907874a83231cac1768380831b42c44808ef4800f0644003818ca4731b2482551dba18a41a40a791daa4631b6c29a5229869a3762913d0690db6462a910d18121c24a9a90fc0150821483e1cb920ea43b08b490cc0a304c1483e482890d137f45cc4df520d842a085c12d52078e021c6a022c569008943b60ac90eca4071df41ec520185d20d128fec8f30f960e3c86282f720d147ee326873aa29f02bc0dd4285850a208241ec3e307ce453c41e51f18ada47c28ddc25b2376097a8f9c17d0db6197416651f18ca6470e363873aa0d715b4835873f0c82194c8e151ed87820f628f2c6c90e394786364873aa0af0f2482b51df878e091c8ef87df1216175c96386db0cba4b3a8efc3bf225e0794081817d239f473c1a951db8d4e42da8e8d14719bd473e1ba85ba9f471d8c7d151c5869a376a8b9c39722e5470617485baa37f1f2c3e7882110224b0a8ddc04725c946de123841725b207ac1a9518d87721b948c688068f1b05440aa878ca36b1af483b51a1a162240478583751de9466e13690df120a1f6477a51998db61c6a756c4b11d59465e88085552295462e3538716a313011c0dd5067a18a419c17f9068a3071b3438e5181871e056486250e582b243928bfc7cd105a45f61d683d6a1bf0e5c3e690b521bd3bd61df8ef492c70edc4b150df8fee437c39b51778db64aa28bac7cd218945ce3e690b5218a45c617e9068866f062419b928f03c945b640887daa2d70f0c1ec50eda1da0c128afc6cd0b8d3f761cb8fdd0fed42063ae8ef68cf7420441546798cf219ea8aac6cb0e39453e013801b01ed45361dc858d0f9544de1df81e4a2670efc2c6512f877e079a88ec4970e95444613980e121450a0e1418732a21b197408182c6a2171334880c3f9220943fe797874a8433086410b82c4a1e34a3c199407985920b1403c811ca1cf092c16350d98cba1d1a867c2e30d9e1afc46246ef8e5a1bba866c4cd0ace0fe427f41ab92023fdc39083b7038242c448081e7065e040c4108263059106960d581a500510ac617182b0865f0ee42eb832f03c928fe3958a3e8097012c026831c90cb0e8c3658864a1931b2c3ad87e482e715bc1d08172a18f13542af4f8d87923e32754c6d11d5105de368856b02ed3c2e1df90b112023c2a861c3cb2581430618b85e9063505de0bb90b6a1771f7c1b050b9850a1e7a859c90b0e9942162b6864d0e85420648085d693b305b44ec507d8df60d12839d0c320d141762b38482a0af15ec0d681eea0ab1e6c4854fad878a3eb27eec7d51fb9408e33987529eb719bc7ad502184564b9a80ac0df24ea00a2809c7f907ad11e62628478a01f01bc03982c2a01b067c957430b86ea0c2c14c50078822489402782969f230e7c11b8f90a0070f0c7ffc77707b1010e1cf823700853c4e36d817d1e253fee3bb864f0d113fde32e92c69fdb0e5c8624e8b89a61bcc35f8e8a9fd3082c774c39f1dd13c3e1df8f0f258d3f960dd83150e313f8648287489f770efc7dd4eef872e3bba7dfc0cb1f7d3bc61cb8ef09fbb23fc3994fdb91e6240440344d989b2157a7ebc3bf100e0624787430986120e027e9c6a70e313f3e0a781ba9f7f1e6c3fb4eeb872e3baa021c043052d3eee13682c321c6040c32e8fa703cd3ed61e18fad8ed60f627d5c26104b601cc8c94fa7a15e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ff202cc03d0246095c39683730e520de430c88b921f606dc1a080590bea23b4032872b0aa21ca42ab8f211dc63cb403780f91e7a04bc793853100d61c3c2fd86051e7104be396855b06fe15442a4821507ca182c47a81d50bca17a47918f351e7602147958431064103e679685510aae1b6c19591d70a66090479382ad22de3ce2032c06720c20cc412185fb1f2a3e64151820e80b3095c0db803d22c23c7c03280591ede471c7b94065836e095c78f8f6706f20dcc1a0803d0c3222ec44288df0aa2155c032860b1f023dcc2998515065a02bc6dc406581f20f94396872b042a07542e38f6b0bd23df40328f81065a1a4c37685151ee50196395872900ca1c3a07cc3e50e5a1cac39482150bda17c40ea85c71f023dac2f4870f1efa01962848f7309ca14f201ec8b7106e095c30c8f8f1eee01947de803d23ae3f9a01ec257116e18647bb883700ca3ef4300806b200a0d0c12187f5108e1fbc28480f90c0a075401e8fa881f33ddc300806b04861fd442387ef06fa0dcc1628ffd01f2233c7798fd1025e04840f58f310a263f9a01ec8370e560dcc39483790e1e0d048058711200200f40da8f0c8687401412b8f770e5a1ca415182ad1ffa083e302867c83ab1cb4395821507c617ac2e340858ba6139423083f080cb095c7bb872d06fa156c1bf855106e615242ab821507ca01947d48085200a23d42e485e50bd208bc7f384ff1ff24004272916907e200e422b84611dae3f448de843105863bcc1558d30810b095c0328fa907b60f947bb8f8f0e5a1cac1b9872906f2085436d85ff06560d0c04285c70b9217942f48ff920021a4c0ea8ffd041e11b6151867c841f3ddc19585ff00ea09043f9886f0cda1bb20eac2ad0c3a083a042cf7706560df41b98607058a3ff415680af1a1901961f28f771f1e1cb41be855b0e560dfc2a883730a920de410a85eb085e23d42e390050686181c19582c51ffa0ab46864063a3aa173480840598be617d47b7402f896a12fc34180fd208a00bc25f84b501fa0164341901e80b312fc25a80fd0d021a0c25c923703aa01640318085207e40d481d85f30b9e0192042c0fd0b96410481b85f300cb185445b81230fda0a8c8bd4063a0b2096a02cc1d5097248dc340868300b1007600e845480b312fc25a80fd097212a403185d100ca17d402c8615205622e414487eb010901962e8903520660a242f98ef90109018e25a84b900c640d4815902f00b241642e7903a80c7172c0329033204e0166031805880cb172c2f980650c2a22dc8b081b72052471c81240658b96019481b8059855601620eac4b9246e12fc25a80fd0d021a0c12b9041206217cc07e84a90ba2185445c87eb010a0a24824408599822d84661822522ba022c221838f00764974235402fa07a12fc25a8681097212a42368779010a03f45558b09160e29e4221839304ba4164050846b207621644d987d5005e07523bcc4b5097e1a0c07e904488db40f404284bf096a03f43408683097212a4499893715562c245838a79088611b431b8b110aca43f43bc873b06c60d9c1d18af715aa0b3c560825d0ce219d416190192286491c8168159161511b623688590faa205a81ec4bf096a03f434184b92396410425c84b5097e1a0c34080fd208a02141309059209226cc019903ca7831df48b5441b88c2175420d800107e901662fa8058a1670ef48a386670fbe42ca3b8c3a30aca1dc29dfc82d10624ef63e690b510ae4eee0e89068a2f707e4090487b90f6148a3f7c60122f5119e23380390fdd4ee629d8586a76f1f347f64f2f9e5e4aa29b7d36f25514ed62aa854709fd4ece2b384fea763158485b53af8efa1c7241ccfed107207929d6c38b0b12226444d8901216a4aa439a93ab8db63f4a84dc2e321354ea63b992c8a6e31b2c9b853a78c9a4e829d2c39d0eee3cca909c77324254e8e1e78752a7431dbc8f0539f871e43129cec3bf03d14cbe1de845ea5a715ac969403180624cba83cc38920f14be61d392f8863f0edc18f5269877a49a2375c3a10dd51fa603f87e886f70dec010862d06d20a723c7c3bf0f1d043e0e0810e83c308640f0518f8772463a98dc0a326352f365e6853b17954e6e1dc8d0aa0270e248094191839206429ccc88d0cff0ebc33f536ba6d6161a9afc3e5042e4d7a9cbd0a1062d4e561ca8734a7270e4c0e95391834647fa9c7cee111194e364468b5ea0f30e4c83c538b9c6614ec7165389945e14ec5155387803a005407f5013a026074a3e2c15f0f894386870888ca15b17043fb8375215945961d89164a70b22345545357a6ae2a2a9c1cd0b1a563f5c6925381803a005407b47d78fae16229bfc60f0b8d4df66a7853b1aa94dee703853b1c194de66518fd719711036027840ca6ef0efc44f49fd890227f2205c2770c550a7e14f840a885316ac21453758aaa151c2815373872643129b8c3a30e854da69b4936fa686242a9b6c4390b114dae9448898a6d34aa49ae4ebb873e0a6475d829ca6cf15c43a153658766227a83cc3971979275e1d089d68e47134483c430b87261c8a11bc39f046e3b141858316a6c70e240e9509fa13e121a025c04b23294d860be85348f8b13543e2535f8c1e1922150c2890541241e9a28af88673241c19c535d95722b3c1678b04853f015414f430b873e0c2a26cc56d0905086e172837905ce) (ReplayFast.packedGroup 6 0x1c2a3d9c5690f431ddc32792c88f1f19dc16447798d961f92336c3e307d24c1a30ac3a903b918261cc929e8c0321cc47c8f788bff1b2c1d1831a8bf70b8c1e5907c826b04d451845f58e4e07142b890d08bdf1fe486245cf92e2288c06a89bc8b9b0ecc22f41238246106c10281fd0b230194488458d82fa48c2156c399078a0f62091c2ad0b1a048c04283e307d228c403284eb12e24b4c2c88a2b0b97226c85a92a689ff161c2e68588855b0ab4032812312e10ab60f881fb122a13ac27f83e90aba172c0fd8faf055917360379388855b0ec49a781890559172e0fd894889ff021427f4591a712161a156c59105c6048c2758065010a0fa451889710aba202c9c486a705591646032859089d701941f2939109d616464b381fb125113ae05380650b2213ac4c281fb12ad1646032808512fa13fe0fd894c89d713ac27f834d0b1b048c4f744ff87160f941f4917d105642c448092a90db646bc29a817d214e2454097899c89d70e2c03284eb1ef21a9c27f917d10562404954853f8db61c6227fc38b00ca13ac39b862d1ef21a9c1d683e707c6048c4b892e703e208ac4ce89bd0b1a18dc44c8a230b1212a49ad44eb87ca4e4405388f311fe20cc27584ff0a7e160e0918a3a8a7f0eb448083e90b1a4aa436d91af12b607ec48a44ff920242c41f29391014e259c50392a903e21b6c4ca853502fa429a275d17d07ae0ecc503446d824628da234c6d11239119e89a858288c328f4504443183e2266220dca0907ca0f8c21a84bd125d0fde3ea82d287eb0f9c1f192dc86a315942bb875f0b1d02161a8808487e328dc1bfc06512e10d461f283e3097210d21a1c6d90e390d0646983318f760442194c6c906510cae1cc8fac86530f8c1f492ba814f15e405342ad8b0e43cc7bc4243876e1f5a120c39f213508fe171839f254508568708816841f0844109879e83ab0e649e0414588d2128a09ac12f129901960918064825f04bc1f283e3026e10d2097c3e507c612f421b40a787ca0fa4053412387ca0f8c057843a811b0ecc1eb406f895228f2035c3970f9a42d47bd87f680cf15ec9a34065926e021451880670b1202141f1889911361f3485a80651fda41a40a786a70a0a28ac046806f2111019e0428a3107ca0fa42548123120a1f6444d8a270956161c511806b00ce150c29781f50df226743c78a3a824712a41cb83e30f9a42d43fb84a301963dec3168487144502363e690b51fda13ac8344085840e24da03ec6a7029e3b02037c1cd07c6422c03790b10efa2674504820b214e04dc750406f83ea24da035c3e707c64c0c242862d00d3032c778406787ce0f8c1f493890ace13fc82e9105090a1a9c316816b01963f744b84065a16a1f341f190691fda1a9c0a784e90a0a28aa031c03f07ed017e8e38f20807b0e5c86b84a28073388c7148db51fae313a019c1b91e0d00b60dc8f0c801b235c46d88a50f66003406b4003807a017c0198fbd00723edc0018063005a3f0a031c6831f9900ce0328003042a01f42f4803d241200cc8008fe7118645a201ec03d00d2000a01ec00300be019410a85eb007900e6001805f00ca085401c85e9007b01f49048fbc8073019401e80390c1e0754254860f010248ba01cc0670c5a00e4001805f00c63ef2033c0390006017c032821500d6019c2f5807d00de3f12033c06b0072000c03385e500c74524031406780d600e4001805f00ca1cb4393821500fa3f147d085cd0066240c45c8ecd21f6456c22b80671f8101f6396872b07ca4dfa035c05f00ca1cb439582151f7a3fe41f2860f00f900e6001805f0e5a1cac10a85ed03aa00e40358fbd1ff20f9403ec5e50b8d01ae9048002807300e4034d2091f5100e62c8803308c2230c1fa400380be019401e872d0e5608547518e9507ca183c0ea85c70b9217942f4822f046a3a9c7468eaf0c3222ec442881f117243ec74883db0102183c74f808509ca45a474c83f1000600e422b8e7900d63aac2f7806880d71a0c75c40699d321ca432e861d114e1a4c034910906460d441ea853f026a4da2034c37d06e60b2440a919480bf019401e872d0e5615442ab841300be3a8c2f98e9f0c3222dc8b091c71d0a01a474883e30bd607548bc824b049e1834755852f2232493c73e4069807a017c0328ea30be63a7c9198e8100a201a474c8619116e45848e38e8500fa085475c86851d4e3a7c75185f30c3222dc8b091c71d0a48cc74081451d32104c1f5843b0b9e0dac1b987270e521a0c755911908ce39f473c80c1005228dc51d92030ef628249d68a3080d3019401e805f1d46173c2f991a3120622e445b8e7921f645840358eab011a106c03485e51d4d0236304872d0e52125433e82c11cf901a62f9872d0e4e23bc20d80011d4e01a48ad406b807a017c75185cf234622dc8b088b921f617cc4818e790e5a1c9c249911b08360004753806b22b501a614a812280bf4854904806500be075430690050e5a1cac1f185eb22f23ff4127824b0bda204c88c80690a123bcc9278f3080bf017c9048fa9006602343d091610f4643ec7f391e723d6400480287112015048e22b865a81f31cac394860d067e1c3a037d1490b9901ae22b85e500cf0a5432d4065807a097a02cc3e511e900f612b8059007a048c7c78f7700ca06dc79840658e5a1ca40339061065217ec2f6823f08da)) (q (ReplayFast.packedGroup 6 0x136c36c85e1007f0a247f54033805a03a41b983e50ba200cc7c38fa10be6468c45c88b7117a1fac8b087a922ae471c0188f051e4606d4748403380663e242f985d10142468c9198e8d116e3c0c0da916100bd00ce2e892530066048c0508fc507ea00fc2e8872b0e4e43ec3f58063011608a426d82f10db217841448fc08247174439585510e4e155c74a8eaf0bba468c17888b921f61fac03187f10116136c36c85e10e223a9c2978eb30c6e14447194033824600ca1fac8b9242e1c447e440338c2600ca091c61324a6174439587270bba468c17888b921f6018c26d81b91e2a1c4436c85e102450f96001855b0aa215242ab8f471e9617cc00180a124663a240dc8f0086e7472c07241239e223c5c2f88122867f0d2c2eb42ff869a45f2106cf8b05f63fc209acfc505f63e22097cc9b172203546c240fb800603ec7a18f5f05fa3c0207dcf9705f60bfc78140c19c762f1c6c192211c5d02c662b8b4918424884628407380063d8417c8f16805b000c1b5837901f6483412d8073005a04d418b801b00063d4c1be836b06f2155c0db80a901463cc40a6802901623b5c14b8287154902c60588fe71e1a000c7a9820d01823bcc03091d31f5204bc23f8ff905122a9209ac1b901f500b607d80031ea63e3c17c802c825f000c1be836b052e11fc05341238baa00fc144932c81d303a407dc00304c103a60748f852396006c10b80031eca3e741b5837307b21cb41be872b0aa2155c7e680fb024614bc306833f0b8e1c742f085e72016405c14c8fb305121774652834d1961048e07d80f90e3503ee7e68ff51f3a000c7b2836b0aa20de42ab8f3f0a62144c0dc8f1b062e0be46be40e9847a0396001825a81b3006c14e82990182443a04fc37506ce0c5a042c01b01ba03a2037c01b01ca036202bc01b00ae027a033d18117fd009e0b492a28037021409a801b004d019693490af228d009e03280271132021409a806f0b1101960138899010a04d420d806512e219b42c484ff095213ac3eb80fb146d01960138899010a04d40328589146e24dc1fa87d6804f0f9420d80850b06240495486db216220f4853817d0a6a019c0138875024604bc2bf89530bea082a43ac3e50836021409a858312024aa436d90b1107a429c0be85350766079c0e0874b0e4228bc28a8519209e126c51348498d964b9a41ec067024626b420d858308db240495483e78db60ca63b7871a80cf07c403383e702460ca44c043e780ca11b4194806783ea07e409a80671f5e07c40fa891103ea019c4a2894903ea07e41f3813508360ecc22f858711322404403889b0f9a1b6c8c089290fea24923fcc2e110410f9e1f381348837009c20d476d8b0e1db42c8458da1622404853858d25511e4e38092d88b9f4ce4157936a8b230e24046420187824232013c205004e07f42c840278402009c7fd45bf897a1a3a100c20503fa08042548209026a244403289531222246c41e8461127516c63be871a8863063487a43f1878a1d4a100ca3d086224dc9d2820107e110c601385bf0b621a3c34587770cb50f8e3c98736814f0df42e74027804e021409a40278cba0f8c0138431014e4d9449740a7804e0f8c32e80a68863009c1f1865d040a07d49b293771331009e01384310faf289c2558a22886304bc013893b095625021f1c3e3025e0f9e00d895687c7006c51d412d89521622053c1f7040a029a08fc65d26c9009e08f87d7004e07f400d865d12ae227c1d983bf0861047e08f80fb0d0621d208fc01b025a009c32e811f113e0ecc1df896d03ee256a08fc12d00ca227c08f83bf03ee1fe2013c3e707c612a407d802726b6121c2c8884911a612a451e897091a71644065801b0cba07d446945918b22254a013c02711ae194431684a901f6006c32e88db0fae255c4a988ed120a42d439b8395123523b632e92c71229236e4c2898112ba256c1ca81f3a6524b1a013c8d709520f941f181f3004e10d44b841f3895203ec316865111ae24440f988ed12a6236c39b48ed91ae24440f9801b11e624044ab865d0e960ecc49748db87160e544db48d7895203ec03284a907ca0f8c21a8a3691a707343fc812d258e019448289cd0f9a4e4a013c3e707c6009a467c103102b032c09c45cf80060a622e1c3a32561118697e881686ff0e4c14581d2825b29ac0328984823f286c9b28a6a81d7000c1be836b0531029e44f83bf1229009e2b780ea80471d6c0c1401b8036029c3b1837f08c20f542c08023004e148408f81f1025a170c0918a37065221d42e7401b88c21d8c1bf83d50b02082c091881512a60ea4799801a8b9f173c4b8437f86fe0ca409781fb12e207ec09780a706fe0fd423085cf87124e245138a2b144612ac2c2889b0f9a074c8c085cf1e8a27ba1bfc12f146e04bc0fd837e9187161444ec85511391e3e1e7878e910b1db41eb487587ea060c41e483789561622230c837040a20dc23084bd14110f461e882ca88c320dc10284608ff31fe44ad4859a162258a423c67725e120de497812312a6207e1ce8fac902b170c49b47f980ca26b23fac3c911e119b60b5866c8fe7193c2ec43e98c9a1762033c3e507d2019a39ec3a70c9e1cf23f7c3a724e50fd625b80fb8ada0fd200dc01b004e15c41d485d90c9e03ec8f947eda30221d427847d787ce0f8c2b784b701d703ac24247bb82d6) (q (ReplayFast.packedGroup 6 0x22b24a4c56d0e850cf634786250d21046608c8117005206948e0404784be011c12d433b867a0cec1c04945827a01843bf478780c202cc3c3494185d24b2a49dc6f505d60d1249bc6c90ede1c4a499c3a926cd24be196818e92532d549538b4e924b0724039837a923b0ecc91d470d8af21c3248dc50f1045245e3b18ed90df619bc339847b0e2d1b0e3ad86c309ff1b2427f4765878e0dd4175861686fb0e141be472d8ace1cb2382c77b0e09156e2b4855a8e1b068c38646798eba19e236bc5690dad069e2bd81a68c930e6c8b545f1879e19222abc0190be10b7e1b782de88eb1d942ab40c388ea030a417c645138910261c991be87eb0e5c8ed437981de0de2112c8af04490df61a6882e86ef0f1c1fa423782da08da14fc409053d086e1bb821a85bf0df416f41318ec604c248ac5790bde1d52488c2eb0d49240e3648ed091eb1d6c02248f18d923dc2477c3a911db1d7479948db878a1d9c16548d784da262a442c8850b0d16de3af85b691a703b479b48c5879e0e02409c8131381176e2ed912e91730b5c8c64479831214ec23c48b58db61ae2455c34d05ae0c12452c75d0c9e4baa44ac5770ead224629d934e8eb31a9c3ac4889898a16ca43ac31900fa0c5a422c03d0516404a140c1bf105620b441087cd05024e4a41ec8330b21158e2bb8562907715dc96b4813905642c448087d68ff70d343f8c38b13861cd22b1c7690ac51fb683983d68fd70e243c247d7a25e4434963478587ae404c4158831019642c442b81e70b12040c25481388eb3053c9d846158ae2185233dc67b0b211d06480882105521d2a396c4b113b91c2685a87cd072245cc833470589721a3a381c2d721c9146e28d883b20d9141e0d185068daf1b2485b46d58af2495a361c6f70de203949d046b9869a4b0a33cc63b0cf21d5c2a1854f21fa0d9c315467986c60dbc87e85470c5513e611484f88cdb0d34948466b814608b412c46498cee1d6230fc2472245185e164820d0585184e54b84ab15290866164821906e5118e23181e488d311a482c8f548beb1c7c41145f38b721f2a22cc4591095069e26a81a70a6517c6012801f003517be3848703006d161629d84c50b0a48b42784341868219a22eac3890bde16422e8c7cd216a476a2e4c14f276d171e2bc87508b8b1f3485a8fed21961cd22dcd0b1228d16de2bb85650eaa15643ab45b382b21fb22c1c0a5013200a22a5c73f0a86152c3aa90dd0265156e36b90b682df16d417185b70b5605ba2acc60521fa189401d45578df616ca2a8c6250c0e00da2a4d15909ea1b62289c141064a0b843e1818e8a23187c05d845b092212b43fd886289ff01149d0836506c644e43a9867301c913ae37d871a87e7241448587cd0fbe079c0b1cfed07e61fda027c04f13fa10442f387428187189c06184548037006c0b1447f803639fa23dc01b22bd069600d81a48327006c0c9441d803649ea20dc01b24f9103e00d906a87eb006c86743e5803619e21bcc01b20290dce00d8e8e86d7006c73d4339803639d216fc01b1d2d04c600d81308513006c7b1422980361c120f0c01b03c1089600d85588267006c0994217803616e2106c01b0b89049600d8124836b006c956416f8036231209ac01b1155048e00d891681f7006c45a40f9803605ba074c01b2625039600d86d4814f006c85240a180361922045c01b0d8501ce00d92a080c7006c8c2405f8036450a01fc01b0e8100ee00d8784806f006c2e34029803600a2019c5790df21d42006c00d0d7100c603a8888805b174477c9156800303948e5801b006e00cc0728217005a000c396855b0e5615442a4855700023d2c2f9803100760bc401f860d0b8e22542e480fb234622dc8b091c710263c740da8e88807f006c2ab855b000615442a48f4b0062085c396872b0e4e1ca42978e350e32179c8bc85c70db23d7412584db1a6614f433388448077039401b80010aae156c00185510a923d2c018803306d60de401d86db0a5e35f49cb87188077006c07280370002155c2ad80030aa215247a58031005a17cc1ee8033042e08f4396872b06d61c9c39483791ec218342e388950b92178c18c91a31eb227b46c08d831afa22dc298870102fa09546af88ad0772325419c863105be2292018c0030a1214442898f6101f23c72000c01b005a0394019821700061cb4395836b0aa21ca41bc85570ba200c42f390a10b8e0c5c2f6860d0c2e14bc45c87eb0002360c6be8229049e00ec6af86e51e2d000600d802d0ba20394395872d042e00cc01885e70b8e17b430b88b722c222e43f587272142155c2a8860d0a5e1a9c01b8729007e017c8ec8511000238d4719840f1122092c9ca8d3311e62404934405f9f120be4783403f80e63e62018c01b01ca00cc10b872d0e5600c42f185c70c1a1c62018c02d0ba2039401b80311f263f0480885f323460bec45c88b70fd6458438c8229238e000479a841d0a1203e2018c02d0ba200dc01f813501f617cc8d188b7117a45843d491c7006206cc790403185f600c479d81b51d5d00fe001837906d60c6414480a7192900de019802d0006156c2a885490aae3d3c7c585d106e63ee48d188b90fd6455c78490a11fe208343358225006e11ec23f803e8067039401680331f4a472c0018f4f0ba21cac3938fb90bba468c178820d117243ec3f580630116) (ReplayFast.packedGroup 6 0x201c3a4896112ca1b6c28a819b059a094c12891031e49043e44d889907c20f7c4118db90e3e260c361897e809f043c48c8e99125e230c0278eab03f624d420f80e8809f013c49788c31d560ecc39081fb03e2244c0e08a37135a05f448291770a69013e50388c3021e24bc518804f1d560ea42b881c50af226dc303841f0eba18ec07287e50076134c8ac853301863a3a303c9b70af21d7431d86470fca17bc2e386070aa2444c34d9240809f0ea4476804f07b60f743ae90869d1f06cc30a40f181c203c40144a3194d224fe52c853b14be1f763ee89e6925f043c4788918913b20dc44e8834923307ec4a8410f925e230c0fd81fd021e2464496871f038226b43ec83df07c2212c4798f7912aa1a9c7688947122e258c493491983e23a3a087c1f103f6043c489871f07c20f7c0e0884b113224e441b893e821f07c40fe81fb12263a9c38f81c1135a1f641ef83e1109623cc41585a500121424496894307160ec48538a31251e4a9c0f389230a26043c774827f12313ac633781329d5f004400483e107be07041d8884b146e20ac0c7832d07ad3a7e530853b14b526662588998923f0f841ef81c124ca247a497c1f1118624bc74f81c11d1d3a7e38f83e107be208c4828e8f123f0efc48f492f925e1c7c1f083df134e07041df884b1046226448287d90b121d2c74f912e9d5707ec753c9470a76250a751c9a70a76269274aca130a762842497c50903f607f40f8871f002200241f083df122624b40e083bf146e3a541c58a2f104623ac4829205125e4aa2517c3e107be07044118a2e9d3f125c52544ef87b60f842774e9983fa07ec4964e978ede03a437e871a9d2b07041f083df146217d441649e794be236c50c486194be1f7637c857907ba0f7c3b192d500660b7452889e710c219744d5810d094e1f740f34e9183f6252a747c1fb12253a3637c8e898ec60b72740c3dd07be127a4c7c6f90af217c43b182dd131d39fe33980329cf70f741ef84a09187230c1a8897b1cfe3a044c18e7b12fe0d5c742c75b1fe53a0639083569cff230c4878e7d83ea2562461c35103f6252c73f81fb1cfa0f6c1ef89391d023a1446186149d0b0f6c1f0814f02d647744a14e81895624fa73fc1fb07d239f673e81f1122539f649989511cf707041ef83e11cf31c7c827493386a2252a214c8ed135d0d5e1f083df0382413a029c3e107be161c029889906b20d5c425405387c20f7c442835b06ba413a027c3a90ae2013c30a805300e210442f1893280eb01d421485369187032c461846a9ceb0f841ee851d21f2161a6dcc3e107be1c844254d7d837e1c841f083df1046209448288fd244e1d226afd2c71723125c8974a6ba2a23fb23acd0b50f9a3fb43ac9068947715d48e445bb85c616ea515c0f90052101c2804a098d1a265635d8134923f28dc44ac5150bad0d461a88207126921861d783b1131d217639083e107be499440347758e02264a1a8c20706a11d7e1718f8c80d30fe44ca86a712424ed43168069229516de0a780cb232d0d461a881f9122512ee42a846e895f1a9c39b862d12410d4650483dd07be1dd41a8875f095212bc25d8939127e218448f83cf112a16dc32e83a9074e127c487891926aa21723bac775040e25523baca090eea28ac51d84af097624e251ec6db126d28ee1038a090aca163c2a78a2b0e4207041f083df12723ccc32683a907463ac44878923128645448c04a2b94121c840e083e107be081c94189191456454440b4a3783820f841ef85410fc20792518c38b1381287689b81e507622872517c3b10b4a166c48287d9105a175c0f291f713812826504820712a128265048a2b840e07fc4874a09941207041f083df0e3e15043ea8fed029e0ec43f081e5144f05f48a74a23815606ea50dc45101f128261048207125921fe1f083dd0312147c43f87e112c5281e0fd895490c304341ee83df0952128443087e1228d27be1d186cb1e9127b63058030845f08bc13049e986e607ba4eecb1d09562c9a4e6c26d06ca0ba414c90db009a00a24e2c3c7048e0b141ba85ba938739a47398bed24423682494c929168526f685889010bb526de3ae92ea936708ac7d549ad87be0f84411499d878e4b424ccc3f90ace05ac969906f09a203842c1843e932b159c7609069029e23f47df906e931712c421f49858cce227a1f8c76707e1046690681188d8748343614925a41a249248ad20d1229245e906891689f3483427c4583a41a160a27fd20d09fd154690685508bdf48342f74559a41a15622dbd20d0b6d05be906816e81b3483406c406fa41a01ba042d20d0109260690689e888f7483423d4059a41a01620d2d20d0349064e9068192883b483420e441ba41a106a207d20d081d0dde906837687cb48341f24379a41a0de21b9d20d06e504c69068130851348341444229a41a08a2112d20d044904ce9068132842f483410b41b5a41a06d209ad20d0269048e906812281f7483407d40f9a41a03e2074d20d01d1039690680e4814f483405340a1a41a0282045d20d011501ce906807280bf483402f403fa41a00fa01dd20d007500de906803680534834014497d8c5a3b924b8c17112db1cb42aa910092cf15b48fd495d8aea440a4add2511135154e1b885530ead255e32e928892a72404858895303c922561e7889492a74a642eb494d845e)))) (q (q (ReplayFast.packedGroup 6 0x212a3aac7171d3e022a35bc1b91d6e482480445e38d9215a4027875b11ea47841b18383218a053c28285030bc615343aa87570c4a04ca35ac76f23c9154636484db0e5e16941ed8009000a164c1ee875b11ea47847d88fcb20360d941b185e30d6a44e446e85510f561d4c04489ed1d6d0046045871706ae1dd400884db01160d5c2c3889910ee1cbc38b85a507c2166c2c983dd10fe147437488e111b21ad43648fee8023013c045835706b2161c44d87cd218a21c444c88770e5e1c5c2d283e10b360f743e4887f0a3a1ba447087bd11b200448c08e8514b500462d283db002200141f0859302b61adc27647c98e2e1dd67428a608e2f1f240fb88650e2e0f841ef808b009e4c244828721037e413c36d85d70e923a8c1dc877490cb16c43e4485d8db616c238bc7c90116013c1f083df2612226c2c484a90e4206fc41288fd125e1f549098717218a074c0a780cb10ba41a439b8f7b0d4e18b49ba8865224e07dc4d04865809e1f24909885d077e1df46be485d90ca1f2238bc7c92426013c1f083df261224141aa838f072e1d244fc86db0da21df438b400d85fa0dfc00647c990ba249c3e4892312251f2604583e107be013c984890525521c840df904f0712247c75787c9145d248e49183e107be013c9848905076620b41c492a90e4206fc1eb892f0faa4d8c4c9834d064e264441392e904fa08ac4c449278116013c1f083df2612226c2c487d9120a265c963912f092e2832491c08b009e0f841ef93090e4206fc827882511fa1f6448292a90db6248c0be81a3214e3a8c49b89ab1fa641a2491c3e107be013c984890507661d2c49787d52152053c95486db068e06ec0558927239614d449149278116013c1f083df2612226c2c487d9092e44bc4cd4923809e022c1f083df0e4206fc82789a3123e292a42ec1f510ba0f240cd892d009e0f841ef93090e4206fc41288fd125e1f54416890507120ecc95483d721521b6c846892323020bf44a18f79126e254242ec04f037e24bc3ea81f5125a249c49a90a910ba053c4a3819d229d12ee02783db07be18b432784ba929715a402f873a92670814489492f809e06fc1f083df0e42150248cc04f07be0f840df884b0f962464027888b0dae27ac0a7939e923328448c086a513d5219610289508fa31bec861854d0fa2469c8d286730cde03948e180368fa30bac74346a59d16091436580e50dfa1c5a2a5c72710ca09141d186cb0a8a150c323863b0a9604cc1b686a50ea219cc07245b382661d52277c04f230205643e7887309dd11be045804f07c2296c530853b0fa2273c2378a450ada19342e185b30e751f4602783e10e7a3d142d9c6a70b6627ea237c04f07b60f7c06a88170fa21f3c42a887308de13bc3168159048a27ea25dc9cf01aa12ec40b487b8da21c7225dc4bb0fa11f9649b86470c7617e637e86f3006d069613981a481170d44045887b1351022e1a887e5142a022c532804f037e0f7c1f08721104a242c95486db0a821f84425882b0b2217e450e912f13c60cb40818417140517e602783510fca28540458a6507661c840df83e107be20942a0890b0fc217e23f2c20512651d9e02781bf07c20f7c535408b86a2022c50a82051295043e353929e81170d4449789a90762246452b876714c6013c3ad808b140627bc4fb8a4d23021f2c85881e5228e1f944f1408b821e0d443b38a630eb6022c52e892f1352246452b804f266627dc3658716821f0d440458a5d125e26a41f083dd0db61bec0878a02925f0d4443d491986a21d9c3618a62921f0e240c4846281170d443b38a630eba1be42bc83510eaa171c1e283cf142a278c487866f0115243e1a8876714c60b3c39e89c881170d444878a57009e1be42bc8755078a28548328a030b8e1d9c53186a70cda27dc339808a921f0d4437c85790eaa0dc41b185c70ece298c39484cd0ad21cfc87e855f0da61b042a891f8918719bc33c47438caa1d0a43dc1f512951d9e1a8894b03ea1d9a426c19d0da91d9e1a889a9149a0d443b38a15009e0e5c38f81bf07c20f7c42588230f9620ac47987d926c63fb48a380cb13c63de44e0873705fa18b41bf89f711ee27223f2c3cf06a20b2c52e8189256a280a3b3c04f0e3e06fc1a883e107be236c3b38a5d0fca26a441187d9149a258c8a38a03256a278a3f2c35111b629743b3810105ba197436d8a4d009e1c7c0df83e107ba0f7c42687e50f3205f475f84a68fcb013c38f81bf07c20f741ef887a8f2f028c95c80970051013e02783511d2225ea303c4b3232d1806368895e821f06244b187970a45013e0278975009e043c255897312de243c055860712f20f6c1f08205131625ac1fc89770fca068c380920703761c643b7814f0d4e25fc30084f28fcb013c087896f095625cc48780ab13160fec254843d0c0e25e43f286a701561c6412f841d0de6418c09a868a8fcb013c4b2810f095625cc4b7890f015608144b5860712f20d6c4c1869b0ede25fc1c58f791dc239f234dc71b083a4512303c04f118614ec4bb850b87f2262a1adc76325c5043e2c4889910b63a0432e804f021e25e41ad89830ec600ca1adc5891132216c73d81031202013c1f083df0e4249a4425896103823bec4ac410f8b12226442d8e810cba39ec0818901009e230c1ee85090a7625dc087835b03822564285898324d2) (ReplayFast.packedGroup 6 0x2bbc065820d03aa2bfa106c3bf202645349b14203874a08ac456826d1f2243540b4831d062e0db417282e70bc23eec10681e0840307e454d408b86c63c2a03ac2031665014e3ec89050bae44dc36d817d0401013e3be91ec80231d743f740098ace0214203906e800b1c5c027808b037e0f841ef800514a600240088a690e3e212c44c883706a22912008c009000a1c5c9d393a109762912004c0050e2e296c008800914d10046027808b037e0f841ef871f0ece212c82788f309d241a2004c0050e2e296c02781bf07c20f7c004876f0d4a27ec8c081590f96212c35b8f1880131dbc2374005800a3a340048011011601d41ab86db06b2014c508842914250d6604589ff08522802029c04f07120d641ab86db0012014c045917d069a0f7421489f307b62962214c53b1ce90f761ac8a5f13ea0f6e3ad854a86b30d5c36d8009009e0e5c38f808b037e0f841ee83df0ece212c411814f0f962264479887920d2074452a8523144e28a21abce89000901d67d18004801301d4361800880eb013c04581bf07c20f7c38f839706a201d442583558f96226447987f71ef616221a8c04f072e1c7c04581bf07c20f7c42587670f962264479814f0fee16248348737019612a4353862d115101d638f8005009e06fc1f083df10961d9c479814f144241a4353850507fe04c2029c83110ae20ac002804f011606fc1f083df06a2014c1aa875b07a2161c42580751d4d0d56008808b143229649dc886080a720ac02781bf07c20f7c0294351905a1f34415804f037e0f841ef85e30012014e38f884a801300140fa8950800b001438b804f011606fc1f083df135e00240298ea306a220ac425871f0aa226aa1a8c00501160024029899b1d46013c008899707121c5c4d78351132645f41a689911eaa1b44115871d12be26243ad89a1042a26aa1a8c005011600240298ea30e2e245c4d7405380a61c5c00289af009e00444cb83890ec6263c83283af13260f5c1a682cf13222624489809184564ba2029c717000a26bc027808b037e0f841ef88311066215c4d188370a82268438f89ab08521d741b182ca8013013c002808b037e0f841ef8009134e024473c89aa8013013c0028011132e1c5c04585a500120f842cd83dd0b0e014c44c889b10ee1f3428f851d21520cb48b187c711d21ba2048c08b0122161c02780050022265c44d87cd2152053c36b4091800a1c5c4d7875d000a269427789910746022c2c380050022265c38b89af09de264402783db07c2226c3e68871215213b40a786a706360db41654011800a07dc4994005811600141ab871f00222544054804f011600141ab83590b0e226c3e690c5029e0d74750934e801b02a409c40058122022c02781bf07c20f7c00683510e3e0e5c2a08825135a1f843ea88fd1136074c83487370b12032c7bd81d10c5a00142548a4114223bb43b58a4925aa451c4f04351801a0244008893f01150036006871f06a2004452f87dd01210d4600683590e3e0044045804f146a0d443ec90b10f9a22640e990c50b12032c0a784a9232e164a1a8c00d0e3e0044284835d01220f740f2896302fa145450286fb068e486c7e3400d8122004402781bf07c20f7c2a088250fc223f41a8800d0d4e41a41aa8963122e28121aac04f037e0f7c1f0882511fa0d4400686a720d215043f080910022297c1aa90a702fa1b521aac011009e06fc1ef83e1104a23f41a8800d0d4e41a44f3809086a3013c0df83df07c215043ea8011029e1d9c9cf817113f1003602783df07c206fc2a087e101220044282800d06aa0e241c78397146e28644fc817d0c1228144b18a5f099a15e48e481bb13da14c2006c505009e06fc1ef83e1104a23f4008800d0c5a128c1a88a4307f228d21a8c04f037e0f7c1f0808b104a23f431684a3135a226c0088350801b013c04583df07c206fc2a087d503a6032c9ba89ad11361624254882511fa136c0089127001a128c2c9ca4306a320dc528400d809e022c1ef83e1037e15043ea81d3135a226c2c4801108ca290c0028a0b040a24e2002c04f037e0f7c1f0808b104a23f483489ad113616242a087d503a6119486288330b4e1694002859b0b2616841d8800d07ad0246008808b0e2e013c0df83e107be29a438f83970ece150441289ad029e1f5447e889b03a641a439b858901963dec35381d10c5a12a452288a914b502262bc84cd0ad21c9c39d90fd0da60d8c1b48915261e1d5a008c76f009e06fc04883df07c215043ea88330fc2004428480890c2224641c483b107ae429c9b190a902fa032c0a781bb01560d44413827d0d6a26ea1a8c5a500120d4235ac3a704c6193c14e4611840a02221a8c2f30a25024600880890e2e0024002859b0b26024451c80ab1d6e4484804409187ba3f2c28487170b4a00242cd82cb0df241941e7901d20c61b9c7c188eb20ea02447cd40898022077c02781cd06a2082c46d871712a9004604580110d6a1ef400886b50eea077c02781cd06a20f5410580758eaa1d6c1ed8fb107ba3f2c03a8eb70012001404487a9117a166c2c98611201101d605580748eeb1dd4008808b0d6a013c0df83e107be15043f087c9214e05f47538865815206ea3e4c08b00221ad43de47758022022c35a87550eb6013c3ba83890f7b3a541028ea68eeb053c02781bf07c20f7c86287cb0d6e)) (q (ReplayFast.packedGroup 6 0x19dc1e7826d00f223da3b0c58921e622323abc7cd21591d5613586e68e671dec348472b8e5644a2002c00512891c9e002878687e700141f94163800a058a38bc0050f19025600280948027001400946e9800a1dfa373c005109d1b4e002886a8d6f001445345a9800a16a235ac00510a11a86002878a8c2300143c143dd8d2218b410b83dc809f0e6c02740f38d6249aa075c3cd038e19441cf826d115e23dc51f80eb01e604d476582188c13194475645fd8cc61d1c2fe849e8bc746ec30682470e1d178633b8ed91b9512be25787348b83437c44d45bb85c617022d3c651228916968d088988b4320a441f459b879a066c49d8253068a152e0da89cc8a47199c255885e897715c43d042a58fb21f6c3cf881905490f864d9871a87bb462c39942018956110c8a3810d0cce49ba080c39f04560b8c43a407582022ccc03a8200820301d454d81f10201080e1f1897d26d50406101876f0201080e1f08b23166e0f745598b351502080c58c88371132226c48087cd216a49a43fb84a31592032c31690ef09762bfa101cb3707ba2acc5408b35072e040403a8a9b038e1944101877d15922bfc1e680eb097616242548b0d00d22cac8e692210cea19c456e88af06d512ee44d854b11450f761ee83e18ec604021eecb23166e2cd4540821516320e5c38f8101037e01d454d820315920f341ee84a90efa2bfc1d9842912024aa43a586db0cba1a2c3168ef1007a09f441092d1064e2bba1eec3dd15010d5e09a82c882030d5c59a810103062c6425d8357166a04043f785691656193c540858911361f348c0824515b90d5e03a8a9b07c22cdc1ab8ef715910d5e1ab8aff0202148c2cd84bb1631166e080835715fe148c25485938ca21a42291c3af15020e5c2c4889b1146494441983d7045645cc56e43e1950204041ab8aff07c21624291889b11462b242a5c7cd216a20cc86f8fed20d216441cf82fd15b90f861ab8aff15020f8458c806b120a4664954452387662a041cb871f037e4d942c482a91132226c41087cd216a49441158fed20d20bdc56e446d8956199c9b243e1820219448a28b0c82030d5c57f8ab300ea2a6c0808b3507c22cdc840852287c30d5c57f8ab302022cd454083e11632205c23687ca87c30d5c57f83b31566040459a8a811e6619341d18add0b2624043a5865d0d11040603a8a9b07c22cdc080867715920d5c1678afe87c32a041ab8aff07660f74254842912ae1a3a1eec58906bf226c3e690b507c10d5e03a81f71535080e54083bd24d2199c482890b113e1f3485a8857095241a458681d106ad01d6101807507ba229410183dd250648ac101807507ba1d841af43dd966a0f7459981ff15020e5c101807510762b241dd820915fe152c3ec90b10f9a42d441587f709460f5c065862d22e63d3456e454b80ea20ec2a58ac887bb2cd41ee876300e9152e8a38b2287bb080c03a872903be0f740e283a50a962b241e7826d070209b41e786770276438c03c86a10c1a06d486d454b87ba07f457f8b23228e1f6485a8f7907bf1a9c38e43dd8b02080c03a81df04160d7e1e292548407080c1ee8b3515660d7c57f80750eba4bac323863b07be148e1678ac8897712ac59143df826604ea1eec20307ba01d43b183de88df2234207d0f3106d0f7e03a83df15922c8c1af8aff07622acc33b8387081e1cdc3168688881f23cc47e90b110ae079c2c48103092e1254163932521250f7e1af8aff059e2aca1afc1fd0407080c57f8ab300ea077c1678ac91076082a101c20315022acc03a803f16664e9458c8b2306a3205c197d0f7106d080e5408ab3166a080c57f83b100ea0b3c56486770e3e0e4c0e084292162079c0f281030f1e4bc41318aef10420c94422420395662cd403a8b230ed62a0421490b1228e2b2409d8203076e1bec5774203964642c48a38ac903ce040c3c783671f5901d659b80751592019459141ab877e1c840e090b112020cbc4104075966e01d41018add06a22acc1c681ab03fa2bfc8ef8aef069a204c12580e886a31fcc0d542039eea06aa03acb37166a01d455981ab03fa2bfc1018add072a0efc39081c123be2bbc1a682d71382204c415882d047a2084407837d27560d7a101c1ab03fa2bfc1d0839503be16ec5778ee1111a05a458c8f410ade3de40ee86a710160db41ba82e7026a01e203acb35166e080c56e8391035601d457f924515de3b841a6873510261a9c11e853f06f901d61ef80748407080c0d5ca8109762bfc1c48351166a148c56e846f1566152c58c8593216224043eb824b048e2bbc0d583630ede103a2c9c7cb23024e9c595446f86a22cd43b78351166a148c56e84bb15fe2a042378b2b0aa315a43f7446f82b246042ea87cb069a11ba291c351166a12ec0ef85228a97205c06a820d08de1f2a291c77104150d4654084bb15fe0e241df8523156609b41a88add241e1d2c32e854b21be45cc1b18591031a20aa2a5c3bf0fb220b489783d702060d3416483c715dd148e54084bb15fe0e241df8721038210a485889010fae091c5778ee1065e128c13f882089772a0425d84ed166913be1ce8ffe89db0e7480144bb87860e5c8cd8ab3085206ac237d1a115dd10a63e588f307c30dfc25143df878609b446b818d1632226441b8b2287bb07fc599435983aa082a1abc06916550d46136924521aa) (q (ReplayFast.packedGroup 6 0x3d44c1882d05fe23743b787ef0a8a4c5457348dd91ba2b9c2669314930729e456a83850f9a4d8c4c188bf128d260e56a8a790f9a46042bd81c712b212ac46e8b07099a06742b3882f0809256685a8b27164217447bd85671629144607a8581245603d44ac8ad5130622fc2c4889b11461f34419918105fe144454c498392b216042c4889b114620cc10582ff0f9a460428884cd262a2136579884d22e6164457a45118a222bb24bfca97164e488459084cd262a2bac17f934310610a6e2829059053525ee9d68ae292b329cc5368589114620cc17f8a750a231c0482b851112b122fe2668569074e1b2436b913f209622fa4bac4cd0af21be436a876312ea171a4bcd1811ad925de29989758a5e068491a4405a53a1bf420249739c1235dc8c08bb892df368c735918117dd25ae3b7818292cb444c0bd81ba92c334341a68cfa87a31d6c1e8495983d614d24abc64f274125567bc8af292a3226c45188330f9125363ec90b110561f22241c19d235e149438c84d32602120a486c90d1661251e53c8b0b23022b524a1ca7723022b4a49cc58101ea082a486ca8715c6488459e48dd94f22c2c56a88c5a4422c420e4c1c9218d100e201843a913b0e148c0834d22fd1d0e1d386c70e851c0e1a687028cab360c5e381591c5d038e32a80e3005120d68b98b2e8eab42c4314cabf228e2bea2cec72904da2312272c3a5005220fc0b381dc81eb0d6c07a4423a44a0a5a14fc62924c106be0d781a90051088e11590aa81eb1fcc07a4147819620d207ac22316260a7c11180f5084607c40a384e5162114a68d08acc89cb1394291d3910a23472c28344e5928e2b9c1c58ee116164a9c56a4199876622640cc88a2853f088c14f8b12885f18b435381da853f088c588829f05c6009a14fc0f5044605dc14f85810982108c0f8842f15262c1c573838b02d23b847bc8b0b1612139427484ab20a510be2c385cd11361b6c47b442395ee088e07a83a5044615ac0ba8177108605ac76881dd07d61a9c06580df110e0acc2888f79085e23f42118b1e8a232c7444e8b26885f3de4479890125521b6c29a840f885e06ea159cb0315a62be457d8391081e1cd2111c0f504462cf458f8b3105662b8c95388fd0847215c1dcc83716510ace11180f503e22a843e284231652043446e8ace844703d413c81f10772148c1d9890d04462c7454f8ae1070a0acc1eb834d15e6068c96c8acd00ca2c9a159c83110ae24e2111c523121a0ecc15985110e321a9c7bc88f311fa19fc858890110ae4684897874b04461622288ca95152e103c29442b38a462434288894707160ecc4a1859d1dc20cb436f86e31ef24a3c1eb90ff0ba620ac30e90b1035644bc10882b301721d522cecae915da2b44575840f254d1446288859c928f2a6454787f11519243636d87010b3a4aa448688330a222b8417f8af28a234aa448588570b1224344198905216a0ecc390838b1ef24a3c1eb8529038249b4288882509be2b6c1a68aec8a532a649538a8c8a472be432b88fd10ae20dc57d43b981ea0ee42918f290a5215142a1852502fa250c58e8a9f164e1e944a2c899106d250e499893f952a2a5c25593ac8a4705a476d86db0bf24aa41388905121642d442b852312772c7449cc837164d148e3e28169074a3de494786a70c5a3b1414e80df110e160c0dd43b981ea071454883b90512148a1dcc0f507721b6c79485290a4a05f45488af915ca2bec2558242887312ac4c243b995f22b9457d83b9087220da49acb1709562c82499d1370fb223de85a8fd31ef1195e57e8b03254e2b4a2cec45f0b9a0ee45724529874a05a43e288f68a4b15148234423960a2c7c59484ab267d051e4218175251a3b4207ac9330e1603d42b783a50f76059c0dc81b302ba19540a384230842194429292f70916167438c45258ade071429485250de620bc32b414781ea24cc38581f102ce057432a81b3037214d4041860d27221bcc3228147074a436a0a3c60d0de63ba4385814703720e940e283d31dce195e11780368c8b195c32280368cab1954014493383e224be46b8120925b01ec29a429f874a167414f430980060c22493c0c925ee114c2fc492387660ef49cd4919879a27a2321d29d0c8644fa417d311105d1016266847b0bf210149d9465580c6428a321c6550c8617e246ec26d21aa24647c888dc923f068c82649198456025c97049138e02068c96c42ff870a0bfa443c1a1110d23de0ee883f81be20fa46ec0df005123666fa8def254e35aa456c94d026922a613682968fe30d3435887f0856b13342b382b4914f19dc4204887832e00a2291cabf07762bec0868abf160a2be42918afa804f0e94013487f8db6436416348798db604ea43ac22902750fc6099867307e121ae123924a90c304d40f0485f8ede193c39e92f90d76048a33cc6770cf24b542a1813b0dee1bc442280e52385214697c8132909f3ab4396896d2702286a422c133274520fe0778028907b087c11087749053063c21380128ea7195432180368e4b1c9433b83cf0ec6261c3a986f10369178e46a871d0bc61c6a409c60d0e1d1f76124809704bd1f261c5917313811f1e770928e8f7b3ac434447a99136228c8b9883c8f430e3c0e9478d8c5a3bfa3c5c4e921891e1e8a38dfa8f071d8c38e477f910e1b4a3bdc7ad0da51dd635086d28ecf) (ReplayFast.packedGroup 6 0x279e33a868e93c71d8461c49e187d64a4a4e7c113022a00a24e6c247015a097a4e4c8f3111926ee5ae888d174d26de17f8b4481a7034c5dc4355872e0d524d9c4ab177926be2558e26935b0ef4390932693571c042d849a982561a2a175d1cb26c10a763258a24849f0d141a3837505d20bac127824d036a0a72404c8090a5d269e5ee914716ad269653e8817155d268e7bf8a70921f2a1c06a8ab88c17018c3054851876e243a29bc71f05a50c3e3ae853686130c3c18445b58eb621421f8c5b507e121ae1e3886a93430e7c952499b8efa169a352c76f0d49265e3b1887a89ff1d6c27f41558762055233cc75b0cf1264e021807493231d8c73f47d18eba1f4230fc26d06a5179e1e3861e82df0f1c0b7428187260a022a4c5e70a9117461cb85d08fdb0e243f644638762118a4c7c397277d08661e6821893130ebc1d983b11839261e1d783b3159d26161c5888493070e2444242038716080a4bfcddf095637823bac8171969034e40b8cbe819f41a434987f70946034c067862f0c661dd22fec7010bf90fbe61f8df700ca37b21f6c3ef07da1dd23dfc7bf0025112e1dd844a92f72e0c4468b5892b32dcc17f8b7092834e345db47e58fca4e8249cc4bd0d210a76039829c88cf119c9344933842a2aba498cb150c6e2aba488caf909562bea229c97d21fd102e74586cf006d0146229840a809b08ec028804d0c2912969a984a5235510ee83c81d287571f8c21d404380860e6c1d5891122d5128653e84ab14f5049e12b81ba80430084093837a87b329c40328a7c8757010c0fb88db0efa0e6c1ec83ab0942197438d841b0d2212a444f8aa1267a24ae5678aa1021a2ca2490c89b0eaf42d43ab49118efa010a46ec39b1f59012602484108eaf49fc3ab48bf907e075c965484da3022a1a093c62d024d152e17582530a9520d61ba814d00c520be38380368ebf134c3af480984aa14c20d4c83f03ae06a44a0475f8e0e244206cc06301b11d0e23d87128e1b06840dd46d78fb242c4369c7cd216a22649dd46ad84563a4c86a46aba0c6464c29a434391aa0d0a32cc5f90e35190e14e85e5052d188e0c886448c1700a441f80c88bfb17e496f8ee68b8f17cc8c04537918617bc01b86730b8d12961c8838f176d1286344841b0e350f461cb83d08897043499e44158af6067448c43d1920a4ef448542b389562c22135c3ad075e2af20e1c2711eb503d658f84ab1651029e305843c8087160407a820b033a029c3e2857b008603d42c080a704161d7c1f081c31162029a0e1c0a70386106c38881da8387029c07a85810416067429a91cb1da9010e13683cd123241c40b680431df9060e266852f00fe47220aac3b3075a30ea053c0f502aa060c5698a7715f60e3c1358afd014e226444d87cd216a4e7c0e9814f22162be40678afb15f212ac2218ad302a2053c42d890115fa06fc49585090dae2c0c159871f09461aac357884b0c5e20240e186d30e2e17f420a8b0507a23a340858a90814f20dc57c8643014e2c0a135d22123022c0c3e6889b106e25ac57c418381ea160410581830a6e09aa1e8c44309561282135c4a508960f440aa8183099a4c54135889b114620cc17f884c84d720dc2c484a904d6196458e426b8b0e20dc2669315037e0e1426d82790a121c7c3218ae9075a0b5c1a682ff1d1a483c809882b163e14f4410891d24d2220c05a862304d5129622583d102aa060c26680f50a6e4c545428a750ff60bfc3538831219a215c41b8a7a889703d42c0820b01ea29cc1e88155030614dc570864315ae12ac746897a87a303d453e8ad903060f4454b844b12ae2ca41d88385164e483c3a587490cba1b6c499817d0a4a17443ec882d03ce0bfc1578aeb138a2b12225c3b1070a1c3436a8aeb02fa0d3423143d181ea29f456c8155030613340ef8537262a25fc5938aeb0c860eb41a68b152026119444b418381ea1604105815507a203d43a1844b0d5a20bc44c889b1146216c3e6883326c642a48c082ff0196053c5768183094a12ac58b482f8d5a03d43a183d1089620dc41791810f9a20b417f876f12d6481c574482f92d62c5a356c0f50e860f442258e8d121a1ab444d88a30f9a20cc8c088350b211ab61d988370b1212a4356922123022c743e589010ea73da43a546ad965e2c5c7b4891c88973a34543844b10be25ac538848388da29ea225ca7f1d1a2a1c54286b1275a1fec25484ab14ea067453d870125ee194424143d1927203d43a1844b15c20f44571885f12d62aec2368ad6889703d453981bf15b61d0c13c871f0ea6226c3e690b526c642a47bc928f02ae1ab427188230886112422580d70f6a231c31c4753871220dc2c48ad709523a3457183b3239a19743a589050f9a42d40e88f788e872b6453e8b212442460459387cd105a0bfc57586e98e020ca232cc6510af6071c266892107f2159c41792fb08f5190e866807d221514de1d3819d0c85144635387fa894b1c041e49057035a4c548ff810325ee14942698413083e0a343a184a50ea600dc1ba865d0c55060e0ce86d70cb215b40c1904b0e861c448d78535037614dc77f415595ee03d42888a7915aa2374549815505fe148c573415587620e1413c882b105a42c43e690a703ce4d8c854918100c202cc0aa8151117e12ac06b89310dd21eba45fcb21117e256246ec51115aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12dc2c94a6583820edc38f89630fb21f343cf827d0fed123616b83b524ee123252dc3bb25010a0e16b838d105a0a0c407830294a312dc34882170e2928ae3b186770d1d289e25e843e93eb406438e42858e3e10a401e8285202527b625e843c93b7159c51542838e3e20ac4168821216a0a0a4d6c3bf03821c7c3a581f3120a09fc3cf499d8cbe198c35b4915832a480239dc963031243c200cc3c71e15005600c80150361039e07389da811302244b582050e760244044473b8112193c3b789391bce02243b7864f1272217c0fa873b1afe022442f895703f624545e78d41133a391239dcc4718be245461445ef8ada19349b845e3859e3062044c0890bb71dbc8aa403b80761834163431f94b6384a0f4c9050fb2176a044c76f07ee08140f48cbb011233520f4c76f03d20fdc1028d730112361a0f4c1f503d224dc36d93a70d8629943b789fb0fca07ec10292c10bde311c7058dad063e178c693431f871a09944d6918f0fb20abc18f45ef8112317c72586b91b8507a60fa876f03d20fde32684b70d2107a61c6876f040a0fdc0f48e051be636b416b81fb176a497c0ac87cf10224ba410e83df060d07a61fb81e90e4202244fa8dc31c8a0d3416b81fb08122f3a1fbc1e90e4208142f78e051be607ec1028bb50ede481c70583f71bf917be0448e4518be1cec18085ee8e7707ec044899d179d07a63b7820503d215b41f4864d0e761a9c4f686bb17da294470946bb8ada1dbc326873b0d763ccc1b191f1118604cc811803693db07a425b866b8ede289a0f4c76f040a299433c87d10cd638146238df31a4e36b46fe83bb021a07ec5da925f0f9642c418f81e91c1605f437c82cb132214941b6836313da43f2335c0890cd529961028e13011239424a5c64d0eba230c4a586730d0d298e089930485d30ba40b0928694c310fc52fc7e304c128264fe813893db18ec32380e50bf227b23b2c76f0ada193425b91f114121cea27cc76f078e4e84022863b0c8e1d941b380fb236a185a02fc75d118613e402f4a5d810a295252dc0651bf902b605684b30271296613e882094af09f40d54a55890e12242038451005120a60a9882894a720540e9404d875215c495e804c84df219c1378a4c922b0224327876f0aa224e42da873d0d4e294c48a81f518a9245652a8a570a4638ac3369181122a345a52bc721037e38ac8c087cb21623894221914725b6354a52acd5b1cd2171c72f4a538c9e1dbc49c81fb178529466ed866d1cd124562f98dcc89ff0db41ba82e70c2d0226044876f01524ba412f824b0e3a23542f480e502450cde13981928077230c09d92d50a8600ea180c0a92641022604484ff122a1dbc18091551a090c0668b8c8d03f62e041c382d7069a0cdc3f28d4d24be05643e7881106010cde68b834d05ae356c6a986e5066e294a48ac5ef048a34122f7c2f10ede289c25e8d3489ff02241678cf309fe2942122c76f048913fe0328cde861f1dbc4fd40898fa20c3c646808907b63412044c1fb1702345c529834d05ae0e1c40b87cb0f9e42c440889631aa602246a6815906030c0410e92e8861f1f441678cab03f62dac18781f518050c3e18783db19390c3e1878ceb011233948c087cb21624742044c8c30eba0222187c6b926661b6c27f8ce48113022418789150bde1b0483b42298152097a02fc8c30eba252c02f864704520392529c1f5183129460fa82cf180526762e38e3c8cd70b3c6a0461f869a0c0a12cc247257219ac30f42358df64c8c0548417048e4ae412c886b133a044c11a80288cd70454089866b005129360af816d0051292e0be8fce8113133404447a3a38a368202dc6110f46016a3dfd331102d1e560af8028845308a48d9415b8f7e056a28bc21104262082253c517094d004e3ca801288bb3dec22e929a94933f6c4464a45903a0d3a521c76321850fde0df925f098a0fda4f9c1c10e4227cc3d246ad8fb21434411464b8c961a422e2c3970b8901f611590d50d5a01f404f4a41937a1f2a51dc81723421f2a51cc6e50d7128de1cd9002946b0e1c9c748758eba21d2518c5f3102d21461a688508433005c10c4163827a058a2cec1c5074a1672517c17d147513e62d5867309f11fbe5bc82cf16c51d4639083bd265e209c36e86e10d6916d646187ef0e7a4be42da85430ea11e763ce88aa94532f7440b8ce28eeb1dd45d74875918619dc43a86470d11289e3478691067a191c07d87150d7604948dd42458d960914323863b01f61c524fdc9fb23c128963278690944319744ce476799da0b3c6aa47518d761d44339803688ef11dc3b34a1d92c6328a492ca7f102e2ac223fc817191d08d611a83e488ef1ca41e78ecb04da0e7c3c7928b02262494039847708fd112e255844a943332bc1678d1a942b301c1678c1c94271a9c7bc4a119eea2b32506c37506ce0c6a35ac7950d69282e3b7888a834b11b456c4119848e011c08c8353034a473a503caa9102e29da502c8991136240485a8807154e22345794a03911a2a1243fc24710fe105a500c4ab16f527fe4038b4493f724dc323863b01f527e6214838b1dc206ac13f84a293ef0ecc1d88c6293eb0eb41d88c308b871dcc2e140898ad24c6404449f38986212a3c9c387070a2a920d6c1ad0f251d36918874c93db134c74349eb8cea439a4f4d385160524ce593893314f9) (ReplayFast.packedGroup 6 0x10a44fc8d152436254a3bdc3b10716070438f853b277226149a78899113606240c090b5069e3de4947881d0d5209fc3fc41d183f62a6c0e88c891aa22df44fc8d1283a30e2c3bd8c9118fe2d640cc8ee1131e45947bc91330f9607423bdc77b103610a4337858c90371c9c5bb477b87620e2c0e0871f170a346c4c79165042a10a46a290b1096e429c0f380a9064a040c09c8821019609fc778474f848a06941e5840b0d6e0ec41c581c10e3e2b1c3a780750a764ee42629339130a2b3c1f185cd26d6066482786e10c3a126c334881b069d1d3e35b8acf15464eb43a78a7107a210a496390b117222b123a7cac102d21d3c55e81a3229d1d3e1c581991dc216247bc928f09521a9c316880b05aa3b944d646b7990234ac55f86b71a4605c436881fb16ea085468f88e51a391ade1df872f266a32044e981c10e3e1adc692853b277213141f1845f26d64bd444c884b0c6e18d431886dd0dc202ec24d877a8d6f2afc54d87271a3919be83182288817069412283cb181a2fc460e89892696102c60a847fa24a095611480a904aa4c7a205c38b034a26342058c170a760f8c2e689850c6a18c436e86e10dca1adc522440b87161c7c0fd8a9b1682302c0df83d1131e10a49548591064e1d3a1e5c9970796102c23f8763037a282c3378d4b1a26258c0c487d9048642d42548a11a51e18b43484a0b8ec613aa337c3b10cde14ec9dc934f113606243e690b518fe4a3c1bf81fb16e519be1d8838b03821c7c6458d1503f62dfc4c7821522ca10a469f90b1096e429c34883250c5a19bc410474f904209fc337c27d1de111fe1e5840b0ec606f403a847f0a762b1a23fc3b1269e05f40c485fb1579102e20589971a45102e6408abf0ec606f469293b91132226c85890b512c622349ca8d0b1a3e1a9c52843cb981a4d2c1e5899718290f2e5f88763037a305c9dc889b0f9a42d494781fb06fe2d02122ca11012209120a9c3b11132226c85887cd214e079c0a990a8848b28440d2824502e21b440fd80a9263e05f45058c1b1a522e0c85387d90f9a11fc4728d36837b26440de80330cde102a122c1a51666091450885db1a520ec49a98d4f03820f2c6ae87210e9e0c8c54d8d5526fa131499c88850b9a4dac82786e10c42126c1a791871037232440d4a9b8e02068c0548fe525d11d3e69b8727815627b4831825e87971d8c3a783cb25c635520a9d36302ae054c39343a381aa0832122cc1b16821b2c1d18bf1210a1a9412283db1822305c60e88170f9a2a6a599c1fb142306942c08a1104151d3e971937c8d470694896451d873e24842c3416380c2058c8624495a162240489990a703ce4b1c80985d502fe125c35143cb876227940e0858726724d3c44c889b02fa01840c0818910ee1f3468c82e307960d146a48107159a125426281fb170642a49b1849d806a056a24ac6db0a3a125424e8499104634dc25e8fe30e9e3f62595c49b068120a61c99393019a431401a8828948715e45214b2386da480a351c0350e4d18060c48242834b07d430081a503ee2afa2e1c56d0b8518060fa8601034a07dc56942ef8d460bba58cd39520d22d6a023c25b008e4c3243dc89b27711806300887a8f1b1fdc25180cb0f1921ee0fa887a95ff416c345412584521a44092868e95df110c984487b83ee069458281a515de2bfc03a887b1e8a2bec5819269161b3bac48249e9894610bc834487b95f649a4482890b216a215c43d876f160627a42518af90c5a4ee457e897115ed21ee9dc887b15f92bfe02186a516062aa457d9269120a42d44468af9056a0f4457e4aef83ee07c453b44af895e2ec22e8c56700d217446f24adda16a12ba3a8c4b100d104fe1de872104ca0e4c0df858726d64cbc1f188991136228c33086e50c6a20843e6820f0ea204fc86241a583ea069235ac13f0d69234e0768651213e234a23fc47f1a852a6e482889b100e4ee46894a6b920210a20b2c62d251d05263918165029248424c3c2cf16c923de1678ce0911708ac469487d896601a23facbd70a762f52302c39f24e209c43fa865d0cfa1d2c30288f712091fd625b91cc88cb1f3485a837f251d10ce1678c9885bb0b3c558426b8dca201c43e8432834b0b7413581a51e8a2aea0d2c2dd04d63d143b7896b0b6a2b5c0d28ae284d70b742328abb048a0f6c3b786a504d62af4567888b00ea1b94563853b08bd119616e85db08c90b7616e8abb130e08e40f8839f13262b345388abd0c0229ac5674239873e071c1e482e30fea08e477380fa94d7201c3ab8904930f18045518acd159e261c03a8a6b2552201c36d87f5157929ae480842903e229c24c3cacf130e1c7c55181f114e206fc21489010e964aa436d91af0986212c562848f27590b7616e8a6b15c22a6c57181311f4615f62be92669537010c9d684a915aa02bc21e921b04bd29ae16e81f1073e264c3008a6b15362a1c5408b31159324849dc4ab380d22c4a54dc1f1073e264c54d93b90a76226c99787570db61b943fa8a7495372a044588b0a950308ac7aa4a6b91622c42300c1310ec63b7216ec2dd08cb0b3c55242dd83e2119409887631f460b741198faa88cb4cdc1d783d5059e4d7455b8a6f0e4206fc300934506aa24043a592a905521b6c41087f5154e0c9c44b901308ca4eb2300caaf24d20f445588601155529a60a7870a8b27)) (q (ReplayFast.packedGroup 6 0x6fc255844324d2119c48290b50bea137c83443ef87de1e9435281bd10ba221c404876701221b4a445cbc900ca2f4a443c6d108d205c405584bd14461c64296843c90bb010c9a2480983f60dbc9a247a5837a318c3528c6107de1e2c5a58c5b059e49a45868bfa8f1707ec54a43ef837a0fba3c3d06310111d9e1dd92f50b0e043444c89bd1c811b5e5d78215196918160218a771606085455445ef872e4bd49a7858721ee058a1f9d1471bfd0dbe0fd8992853b0e7c4904237859e2fea0e1c1fb00864d2a073c125046e039c03a83f308fe070c1dd81fb053a1d8c1b78e5b0c0a16ce1678cdc86df01948a38be904e2399214ec4b7053a0b3c71185a719b90a768a387d9216a28420e1c5ef1cb217bc25b80651ce21d8c3b3865101da0dbc14e81c31dda16ca215c0ab087a1c6c21581ba87e737ec1f98065132e383a1f9c3cb176617bc7068e030f0e09c61cb86d681cf05cc1f98e8b0bde08dc09280e70f8a0ad413886d3837a4d4c36987a510ba19fc5208735059e336c3c58b6490bb0b3c67147a580ca451c3ec90b1059e1f3485a889916de4eec67446d391ee01941678cf48ca70b3c5574425964e019459e40e787e608dc09287c5037a4ce43208103073e264c328927101da039c03184b7084905ce0b9856f07421f140b481dd01c203c444380970375102e72a80651cd50fce09282370ca63a2c2f787c5056a06f428986d304e30e7c4c9865124e203b4073829d00c612dc13881a107e617e420546d387761b4c7008baf1bfe378465a83d10e921b6c38c86a7272a05ec0558afa8da701948a38e15197e2ee43ec90b1072a1b4a329c125037a05cc2b783a10f8a05a40ee80e1110e06ec2c18deb00ca3782320c2cf267204341dd85cf19c5144e6fc80651c110dbe1b7836324e2264a11bc125034a144c15a823687e7234c4c94237834a049432085ef0ca60fcc25b81bd0f8a08dc3abc2cf0d6e2cfc60283d117fd08de1cf865124e203b414e88d3046e018c13885f91e51194e0fd86528e9f226448086b7859e28549348bfc8ca70fcc320cc430bde31246208a9103f62d1c1e89269189606f63b181bc8a2701d462282cf111630021fbc2cf17f90fce0219340879707ec03a43658a262082146c3a10d96252432986410bf21c620e8cbaf00ca2ee20bdc8f311fa42c43cd81e514963fb20adca4702b504960d28027181204940bd8cf903a223740278d091fae33da0e8c02702f633e41e5812482f706940138c0913a20ec40bd81d103f62dc41c4828d1a0e0d9467e835521622404853896303ce33dc1f98d0102c6245c3e68d091136175c28a858687e707049dc84c502a6226c22185f486cb009c1468d0703a204940fd8b7102f6069460483b113a212dc2c991cd0ec619746848f0f258e061c0c083d107e50a3601381d103f62dc40bd812513a20694604876f12ae25ac2da8d0119fa34249dc84c502a62bbc44d41d1804e2aea0bdc1a5004e30241d8812513a2340c4c981fb16e20e240bd8d07049e33f41aa90b1214e079c14681d102c50a36013817b1a0e04944c981fb16e2340c26d8cfb004e04941278cfd0156289c67f922512b620da127c0ed096e02a411481cf239a04e482d870103460a341b2824e82f7009c09289930ede193c49c8cfa824b009c0928cf9040a2aea092c02718fa069460481251a0e1adc5b88215157633f425b817b1a061dec680806919f505ee0d28027181231f40928d070d6e2dc421490b1214e05f410a8cfd157612dc0bd8d010daa01a468489f90a4633da0bdc1a5004e302463e81251a0e1adc5b884292162429c0be8abb09b64ba40548229263606ec972817b0e321c043554125804e31f435b8b71004e2aec1fb8cfd102e1f3444d876f0b12235438e84a902490fde0138abb0ede0fda35bc02703f62aea122c061105107463e6889b106e33fa013c1a5004e074412240538b76014a217c2e325650f2e1028992848b08141228ac7056f0e6459192b2848b091415b83cb085e14761df83d110ba1d22217c205159d0f2e0fe820514e10ade1028a8a848b081456682278d964eba0e8c32b004d01f628a90a6804f069412281d107960adc013809100fa0e7c1138abd05c64acc563422793263f5c567407d8122264c35b853b27720b8c28e889b216a3de4353880b14e1009e1e581a5048a074415b8c1d004e2a0460a4027804e07ec5a0851d07a214ec9548c17181e1b6c3e28f2900e601f2013c38b132614ec28e83e3168218b41138026856f0e7c6068d2b085e348c15b86d121364e0c0bb82b5099a2dd468f87a506a910be6958abf03f62dd41e892c7073e1d5c3ec889b225e162424b8d208797069412281d1079610bc048874e903714ec28e47f98a764d423a7c99714162b1c35bc993076214ec9a78189157910be1cf8abf03f62dd44cb8763037a348c5648d2488174bdc29285350912107c32243cb981a265c3b181bd182a305c9dc889b216a3de4217928e83a309140d2840b03a2449412a83cb224a1b6c56791b102fa4c7c0578ac083a3102c12281a507961adc3a781d10ff232246a88d4b1fae344c17181fb16fa10a485889011e16429c2eb83630a2a16ec8b347f987620e2c0e0871f0ff2322c648853b098a4ce49a783e30b9a4dac82780610c3a1b8405d8b2a8ff30ec43bd8d571a6602ac4f681fb16fe) (q (ReplayFast.packedGroup 6 0x4e5435384df0e321b6c93685d7121620942488bbc867314ec0af83950e3e0704543807503da29d49d68ee1272a1a9c26f871914fa1b6c93685d7092249920afc1d514ee2ecc5d587c5015627b42108315175e11bc5d640a380320f3c3b188a7256e1fd409d8edd1d061bdc09982df1eb62f3441b846f113242c41bb40198092028c00c815f165e0b14716415f8092028c00c8393054614ec0a6815f07620b147198e3b14661f140f68dbd0332162424a87cb102e387418ec0dd0fba4ba41188028858b02ac4f6831d0fba1bbc881415f83aa38346f487c5015627b421083151bfe0d446fa401983aa0b1400c8339085242c448090a702be38bc4fc91a10bae1f5c28a8dd10697472c2c6415f876210a485881e70206429c0be8901042a12f40558311037604e436d815f0bae39243ee80848673075417883931c12283c1df82eb0db60c446f14337a3961f5a188c0ab0e3205ec95542eba36249b41f785d680332bf4598842913f2006457642c5842a0bc41c981c10a760f44138898f06220bac1d88429214e0f5c0f3806105890bae0ea83371bca37ac2eb91370fae1b6c175433783aa02ac4f6831d1c1e37c489b87d701ba05f40408a4d03750c7605589ed144e1f142108ea5062b037498580288623075489642c5858a02a40bd40a38e520f3c33b83110ec6229c741813b1dba154c9c586f705be1c740518313165e14ec03a4313897a10aa188c3cf042a0c443b188a7256e3a0c09d8edd0dee04cc16f8f5b1c86370442c842886230854178830d079e14ec1098763114e3a0c6f885af1bc9084e4c782710e3e0e4c0e083b10852429c1eb81e700c20b1408188fd0f1e1e6c131882104260c94414430d87323ed2162c71f072641a425186a904fe0d92158c5d30c390a7e4b1807480330b8c00c41ed8e02247a0c9ce8b0df2064c420414d83aa05320c9cec907c905b68349395167d0536024912c82370d2c9ca40f78312118a024c1f50a4207c4158804881470c4c18640498bb603dc1e681c70b02053405781b9000201242348f41063a28342b982570e320b0c16281ed0cea0a7c33889808093176c07b814d036e02bc0518921012e445403a858109820f340e386cf0da201240c98589113642d408d816d212d046e36886bf0d9e1a9c00082f10e2204d4345862d02361cc419c938b0a36425484485dd211d064e4ee831114f20f4449a414d81ee0c5438e89d912420f340e3825f0fba4c94130833703ee248403a80fd079a3bf450681bb0592064c34180c9087a4dd450f814c862303d44038ae681ef07dc1e680f710ba276418881b703720c7412b8719141a0b14161867509ae0dca188c71d13b221741e681c704be1f74992871904c2204c34f8311066f0c241398a4c862301d41e681bb1dfa48440c993050b561a0c065843d029b05340b6c53b161505362c390f70f4903de2ed86d1101201d407b853b161602bc0b640f78da21afc36785db062a06dc04b80af0372028c00090bd01ee027c12d813506dd03de36886cf079a071c15182f106221a7419c8257070217b413980f7005205342a285551dfe1214342908320be454c83f43158da2176c0b6c16d04c20f340e3800306221a7418a8381066e06ea0b6c6bf0d9e0f340b688f692431f1420a48f784623bf404f8356814b0fe4880854d087e06dc052891891db37dc4038da691cb249458b485d8af606743e2891902da462418e4809879a15ec0ce90710f8a24640b680a31df91ffe0698df68ffb281c57c47a594f24d8c57b46e793762e7210bd36b08be4bd4789934e813712c438c86f5042e026c345461d8382161c44c90b111360efc9b5845f225e44dc107861d0bee1b7428c86e7209e126c05d87fc8ecf37744538dd687070e0c9a9838711da2dba3a3c4b70405014e1cc805281bb09cc089845101ba03221bbcbe712c62e9a0b7c16f0d9e1afc1bb82df014204d4848470fa2ea226a377c24b04bd1b4e345935f08790ce635f83110671194e2a292948c131bbc1bb45c390261c6a19cc69d067116be25889e7014245121b7c24b01420dba04dc9df0269020e124809b010516ae13990a28a3b16bc2d5870e87df41540b141c381da1822073c1c301ce081403a41c381ce070c10281a5024a0fbc35281fd0086112c49944678f9623cc40b8a02851f22341ca8637051d109697f881687df0814352804303fa29b45448215153d070e0738205024a070c07381a506560fbc58f806516290fbe15b93a503fa0eec1f7846700ca109428e8b2088cf24ac0f38b3d04e22cc21f7c3d9150d070e07381a503850dbe84880368387081454a85c300862a7c5448a9311b61df49d784b10b621a9c36d841d272a1a1c479865d12021d1c55040e7824a069407381c300ea0dbc233865301220fba329c2cf012230022d9c2cf1801119e0d2812501ce070c1b78075059e0244669436f988a0dbc6f8428f91e623ec41087ff05aa3b0c14743ef889616ca1b7c44b1bf5070e0738125034a119c1f781c30ece0dbc3298887037a1a9436986408ca7112c329436f889606f435281fb06de2c9c55793991651070e0e187678122010a3abcb5708da2d320e1c6a5037a070c9a588870ead119e1f786a508ce1d9c302809108961b5e36b8dfe8ecf06f40fd8b0504022bea233c1bd0d4a31246258a9103f6221c5a38c431882) (ReplayFast.packedGroup 6 0x7ec00d404b987231ec4038c748037012400d8019009601d40a993b91531054e10d815302e705a43ee81e282a722644808aa1100e2a3a025c0490032006c2c0804b02a6064c0b98aa1127e2a7a0a9c049003600640fe8a90803700640fd801a81c31d8c96a401b803207f410d8f7502a601d40b483a100921f7412b81e3065a0ce41af856f03ba038400d86a706ba0a321afc34f06bb14ec576434f8b0e2ba45028af486730ec47eb8189269e14ec598432d95ca0c561db8fd70312224470441e387421d8c0f192d5023a3ad2146c587113642d44aa41538032054c0b48e8b0d4a3d040b98135051a1f6485890b511321624254868b0c5a4a3c4ee428d876205a41d090a7062a079a0a9c7c502a600640b483a10d4a07f45818af715f611bc57c856f03ba03c407085830e19095e118921882a7006412b807504360a341d8832d02a60c32196c3b1064b2a9c18bcfd7031208449a7428d803207f455442578032086c5538019051a3a2c0b481fd15520ec47a08173026a095c081933f03ce12a43ec868b216a18b49478ab684af00640b48f41074227ac12b82df037609841ab817d244a0db4853824310161f6425486a7216a10fc7bc8cca862b040c0be81bb04af3d044f582df026a0d5c163836d04ae0c5a146cf750031086e0b483a1038a0b8c1e38609253d012e0b48571219218540fd86cb109217fc9b88a0d06da0b9c2f280c304360a340258616843715fc10d430da69e062455342c58a763f5c654421199d214ec67741ed996e14ec65c416fa6f232fa00cc5db003100ee33b875d00764e8a02dc1990b120ec424a821103550066024801900b62a241628bf880b700640b7805b14de2d9c5b7820516be4d4c0f68589277212a45b48b610f8a02ac21e842116ca0c5441b8b6283db22640cc91a116b9016e0b7805b00320bc41cb830d076207b419289c719d20bac36d831119890c960f682f10546006402d816f061a05041d883d104e2263c29d8157214e079c9ac889b02fa040c2c484a9064a175c36d832d209a0c44652432599de333467187c5015610f441b81390842021466c41ed85e20a8c00c805b02de0c340a08ab115720f44138898f0a76175c853935900ea0cb40f68aa6861b0c341028cbf196e0efc1e882710bae1f5c89b86db02fa41346518963197214d418891ca861b075455442e18bae0a8636d831082df016c00c830d02de2d9c5af83b10ec6229c95b813b16d22d7436d847882df0bc418682a305c20ec40a0815302de18b405482a085c332dc13888a7256e287465c42a182f6128a0abc3970f9a42d47cf90c482a72ac429d819300e905061d883970e3e07042c39339269e226c3e690b5041e43140e981630e6a1cdc0a981570166174c27180050bea230422484430c71028e5588aa90a76236c03a405b80322db455b8ce7040a32f483c805b19ea028c29d8ced19961f140f680ab097a32b421e81990842162467083150956335a051c587113206648d08cac80b7006455b8205197a0ec467380a30a76016a051c587269e22640be90b10bf632b44b1805b832633b200cc0490032016c0a08b5514da0e541028b4701462d5c1f183b30c6e1d1c5a540a396aa19dc5a6846f01462d2a0a0c01902820d7c2c34141872606fc02d801900922a7c1028c49028231ec39085870b9a1db41d9889911361b6c3e693930bce09f461c83271041050633b858711361f3440b8c61014712dc69d405b80320bc40e085871132226c85890b500b60a8438f8395272a1cdc44686a70146081419c83b1130a429c13f88210d2a050419282e114890ce63168bad096e0c745dc83bf0a7e117a18ec6770ec61a32051c0190b0e226c85a805b05420e5439b93950e3e226485881c105e229fc0ea86a9014629da150c587113242c45428205176e0e1c99c90a7020605f48e78377174e06644538bee80b700642c3889b216a1f341c980cd00b5004e2c3889b113207049a792f5041e2084030801282df19dc3b18688819b0dfc39b405b8032161c44d87cd26e6053c9c980cd01a20e4c44c90b103820bc40a6816f07624ce44c190a704fa040c030813d03c6016c1a7881d0c22299c390820e80b7226485890a7076207040cc832514ce208402d80a91d39078e3b1878f02760dd41b38275218204ca0b7c2050b0e226c3e6939307262264703816f1c2a468452b8dae82df229c1028587113221dc85881c11bfe383426289631b5e17ec0be851f269e078c1ae8499209d028e1d89339130a429c3bd827f00c20d9200cc0490032028c5aa8b4f14da14ec5a88b490f8a02ac4f68421169a0c542378b4a8147006402480a3153e31bc29d8c7518ae1f1405584bd087a10fc2108c69062a318491284ab0542224a051c019009208540518a9918ba0814621815f18e20ecc21489010e961d2432e8c510db631c425b80ab0e3210f4345816f0d7e028461a841f0dca31b20afc4b71455028e10a853b01460b146298c4d0f8a0c72051c53b042a2a4c54a807503aa064c2588e8b03da2a44550815507a21d2c32e80af0da6097a00cc019014607540af8bef150a2f845db853b070e2f9c5e287c503da02ac25e8ba7087a06642108589062a2f6c2558bd082bf00640af8bbf0032057c1628a7e82bf0e5438f80a30032070429d815f06720b145e38bc103da2e6c0cc8ee10b12)))) (q (q (ReplayFast.packedGroup 6 0x226c9dc81ad00e9069e0d382272302056491087cb0baa24041a692a90db60ca4579422780262b445528ad915aa07b441b8ad7042302bc52f898a83db0ecc3908389037e226444d88a312021f3441992a903a616441938a58834f004c0c087cd105a069c0e8c2ff15e9069e0098ae2830346045714149829207d40fb8a76829305240fa816f94de0b3c538414983ea05bc03a81ad002607dc5398a77002606740a4882b105a20c448090b510ae4a9c5428a8725521b6c97b81a7082a29f42c484a9106e29e453d864d07fa13620b7c1f703ea29dc00981f503ee4ee444c8901114620cc087853b02de17340bbc6db236d05be0fa8a86821f05bc0878bb9100e2e620b7cb97100e2e1a0a4ca73021f0bfc53a408b9912344c0458d3c8213201c3e982fe81a333a46ea8e4901170eb41a6830a809328045bc4027802a4e1c88380fe80330624135401380260bc400c80e7034a009c024808b01a214ec0878997021103462ed80d101160bc400c80270092004c0d2858711361f3485a82cf18920e5439b81fb06fe2d1a09fc89b0f9a0b3c979410981a2022c024801305e2006407381a5004e176c084847f0a76043e1678c4282130bc41678c49189604fc0fd8b4681a3022c00982488117081415b82f10032039c045853b0026069454c408b85e200642c3889b216a089c0248013034a1df454f805387be4e52024c01305e200640d280530092265c5ff404980260bc400c81a50092014c1028bf7011630141c580e72772226c85a8f790e6e4ba411987630d4e18b43de871481170f6c029c04900260bc400c80e7034a009c0298bf7011611fc5ff408b8e9e4ee2029c2050093004c1788019034a2a22009c01303f6022c0848053009200644cb82f101ce0344013410980a6012417880130bb600640738027011614ec08481fb01a10426132816907420eec0e086d10dd6275c75480cb05aa0b3c89286db021e1c7c1ca828f0f3e3f84084410f9c2a3f5c6d740d18a7605da045c05300920bc400981690742176c00c80270776039c9a785870312226c85a82cf03f62c0c572810f2729014e0098053011607ec178801901ce14ec4cb8ab08117014c00982f10032009c1dd80e7269e05f42fd81fb0519014e00981fb05e2006407380530a76004c55886eb15723f5c553405385e2004c00c80270b0e22640fd89bd157101260fe801385e2006401380e70092004c029808b0a7603444cb82cf17610346178801901ce14ec2ed80270a1241e44cb83bb01a2058c83486a70f050346167937a8117014c009804905e2006401383bb01ce4bd49a7810d02fa06242fd82cf1b51014e19580138092176c1788019004e039c029808b064605bc00980d1059e0bc400c81d1004d0346178801901ce14ec01382650bb60eec83c80d1042a058c83487370d4e18d431882cf0e3e176c83c82f10032009c1dd81c101ce04240328df9032605f40f291b110721f6437086dd041e1ad43cf41099c1237dc4af8dea81a30bc400c8027059e0bc400c85db004e38540328dfe8027161c44d90b5059e004c5db8bb912821c7c1ca83e30c6a1872009c587059e226c85a87cd11320eec9a7818125ea0424082826520f210ec12b80d10292385438f90690d52004a0a4c3bb269e060497a81050e420524997408b80a601242ed82f10032039c013816f08fe022c29d82c482df0bc400c80530d45022e1dd934f03120b3c6d88b99027e36ba029c5db05e20064073839901160b8c959816f0a76081453f839905c64acc5978053166105be1e082e30732161c44c889b1e16081454385bb1679022e178801901ce022c29d82b7040a2cc47eb8aec811701242ed82f10032009c1dd80e7269e06241028af314ea04fc57a40498092282c02485db05e2006401383bb01ce14240d2858102de022c29d81ed26a609541088cc519ce2ac45b389c705420baa0f6c2f10032039c045853b009205bc2ed8027077606942c08cbd136a2d7c65f8cb1072e0bac150820a811701240b785db05e2006401385870c82226c44c82e3197a2d7c65f808b0b7505be17185db05e20064073850907324acc0b7858727720844673805316cd05be1e0839905c6226444d8f0b19ea16ec5b740498bb60bc400c80270776039c284816f132e1d8c18680490a7607b46738b6726a61c740b18a1280930eec024430d87aa0814051828d87760c320b7c2f10032039c28481a5004e1604192816f051a0956892825504150a361dd8509051a0c5c2e78cae864b0bc400c80270776039c28482b7040a0c9218ac17715610b1616782b5862a36aa146c509058a08420a6c58711361f341dd934f03122ba440b814c84af41e40a993732726285c24e424985e200640d2934a8363451c5ea4177859e2bf20a6c3bb269e062453a41498dba004a024d34f03124bd40868ca680370eec97a934f021a062457540198b02012400c86d1029a052400d414d82ee095a0a4c1930152053412486ef03620524234910313d9095e0f18358849305c43688a0d022a092494282c306da4aca0f1c2b5110d064e054931e82f3226444d89010f9a205c4768df082c723cc47e90b10f3607940a9d0b10e3e07040f3851702c505361718247257240349768029022609cc1a9401b803205c43688f5502f22834119814d13ae15747548557099e0db443040198032) (ReplayFast.packedGroup 6 0x2d241e0c0ab019b0aa451340bf906e2d32003c0cd096e02941868007017e0f045ff8a2b07b70b3c60a43c1a302488429d87cd105a0bfc1948399059e1aec6024399982e290c605432981c200ec2bc8c74817f2d3c29d86bb0ec62d445aa90650d621fec5a24007819a0c3425b80a506ee0b541d9800717fe0b3c60a80a90272032c3d090130f960d34480887f186901b60558041902a4e4a003c3b30e4206fc052838523020564910853b0f961f3c3e687d50baa240428b889b069a4aa43a585890db6001c35b83291835001e32e82a3058e08f4003876518d1001e2fb8721092e124c247884b0992131c26f84dd0dda238447188eb11d221bc4ce88050f56481445d82d1011e001c898822100da177c145827f017e01043504377814a004c1628b48861b02940098c21058b02ac4c582a98fc64ba2066c4b7014a0334162830d062a161a066c0a500262fcc5a182a9070e161c167889b024a1f3485a803b019a30aa1b9d2ff23010dbe1af8cb706cb4604649435f902e4dcc6f781591ad50d4e1a98359059e0d768a38b6486b325645bc87d112f50d4e01d91cf0dcd0c5644d83150f9a019a19ccc5d0b0e228c3ea881717fd0cb60098bf318462d0c15482cf042a0494615803b8f1e0d9c01d432b96ea451c5d743259136228c85a883305fe0b3c18b92a717424adc5be43178d761d8c5c192b5174d0c5644d88a30f9a20cc8c082ff059e30d44238c14861b12dc0098587113642d4494864d0eba1a42175c9a925d10b8e5f18ba916de4a9c8e782cf0cd62e0a162c0a500260b1416a85870eda226c1a687cd22e64604637866b18690b56638922118f61d9450a42c5870a029459f8b5707662214167834d16820ade1808b448553004c5a18bf3185a161c1d982cf03da4dac0928c1f0cba4bc2140c81526c5067699183c7122a00a205ec7751bd9029605280bd02621d8c8c141778ace157c22889da814b07dc14080bd014a07d403a81f10552004c252857b033a472436d8177056e277448883b32552241448090b50e6e24c42558aad15ae29ec0df917323fa0a1215bc281017a02940fa807503e20aa42bd819d23921b6c0bb936f0c0a2be2154c0bd014a07d43f2807482ef07d455c81f1150e0a0407a8176850302f40fa80a500ea067414042a18142213a140c1c70ace13342bd84050c7a113c45040a583e2029212bc16b0ad646b428086cd0819043e56b8ae114922b42052c0a5021e095c0fa8aad09562aba12bc1f70502095c08781f5014a02f41508215102e1f2c4808807095627741878aea854307d40098ad715f2042457482cf160e27545614281821e07d405280f484af07d405284a1021d05be2558a7c821f07dc12b810f03ea2ae40fa80bd00262a941c78aa926de162436d889b114624dc0b74257821e07d4537417788c22c7a087c1f7021e06fc05281f5002605dc2c4889b11461f3441987fd102e4dcc9c9828d163d05de56b8ad301aa4bf49b1410f83ee07d40878a86814b07d40528a6f157205dc25481f5017a4e9c55b8069155505de0fa80bd02ee07dc554417780262a941c785891136228c9d3816f90662adc8b9808c814b07d405e81f704ae05dc140816f054202f40cd82e907920a0425481f703ea0294034811915ee06fc1c687210766483c95484290db60d1416a882104ca2b02052c1f7017a4e9c0fa8b0309520b3c58880a515990a8625493a7051e01a4573810915ed0a3e581810915e505be0bb828104ae07dc0fa80bd14ee042453a819b05d205bc2548a79014b142c0dc80a4850307d405e801314e62b54427864d050105de12b81f703ea02f400985891132226c45189010f9a20cc4038177021e06fc9b99393051a2b940cd82e9216a1f342b393a7160617142a6878d15f6101c9348919157d0a361c687210766239c046410f802607d42c488a3106622644808a77021e4dbc167819b0db64b645384177834a2b4c568817726dd095e0fb81f5017a004c5438ae304ae12a45898069109e193459e4257960a162412b8af5059e2b3c4ea8b12850312a4570806915a909ee2c484a9156509ae4878b1e84af226445189011066201c17f8b0484ab32cc93b8d1e849320b417f42278156142a0a4c34d050902f60f881f5017a09240a480bd044d06b61678b7c83030b3c56340bd83023a3405e418183ea004c03a93b911361f340c081f7128506060fa80752772226c3e68149034a46040b741498a4202f60a481f7017a07d418a8ac6829306040fb81f5029202f40098ab116622b6c57e8255035a2bb212ac3b30e420e4c0df82d705fe0d34416828106160a144078303162e2cbc353856d0ede47ea0c0c181017a07d4124c1f715f906060fa818100e908ce1678d508303060405e822783ea0b745634181817a07d40098b3115b6042408c8aec829302f40fa8a7e817b07d40a480bd0302460491087cd1136162425481f712222c0c0d3c76f0c9a1a420c0c1f700262b4a05ec149037e07d41c48181034a46040ac87cb0f9e1f344808811105a226c17f93b900ea06740d3872107664aa42c4874b0db617dc8d784c3109618842478aeb07920d1416a8821017a0aa433488cb119a1e44437827b0dda1a4c18341a787aa4d720c0c14903ea069c0cd8181046646043e58901044e4aa2119c01313aa2b52113c6db25b1060600981810f9a)) (q (ReplayFast.packedGroup 6 0x1f0446f88bd0832063c2cc8619001e132416c86031042025435984f3010e0c1a068c0d119d200ec67389510b1212a451540d1a30248843e587cd216220b444d90a705fe4ee40be820d03d902b60098c9b015a0ec464a80ab0672004c6508c9f07a20b82056c013015a325c068812508963262068c013145612f464a40ad802612dc64c8a2b024a451c13886bb193d022e0478013025e0b6c10f80ad01a20b3c1198d3d0116085440b8d4f0f9a226c096866a84670b3c1a98389076208cc40b87cb0f9a42c4480889b214e079c3a483290b1108ce1808dc081a3034411982cf1a7a022c10a87d11a9d03460e083b105d6034495b830b1b8211bc6e440d186020342185c03b256e374a175c323069a0524068830b0076391a056c2cf062a0d4c16d821f065a12dc0098d13015a10a43358d4e815b12dc1d890b11202429c3a587490a2a19746a5852305d602b21a9c2cf06390cb6151831d07120ec43b28325241e10a44a887492162162485381e7065314540d543258602374a18ec38905fe016c415431585b60c541678d510762070435d87631a9e05242758d12862b12dc51583b103821d947358149060237520a4c38905ae052216dc3890762004c8c092210f961f34858882d11360b3c85381e705fe16249dc817d095206ac10981ed048a0b161628d5514863462162c7d11a1e20dc68842459aba19ac50c41ed83da091441b83011b9d09168e78dc68427083410986bb0ec6355434d8d368427355c69c8d5d0ede1a6a106c1d303db00ec95b876683a71d9471d89d51bb904be04783b10026074c0f689f1025e36149b18215059e1f2c3e68d97024a226c01d85891b32125451d8d6283db004c10f853b042607b41678589024a091406a8a3b106e08346b0424589520e246bc824501561f2c52942138222004c10983c11b05098e3f18a2683a7023c00981d304c6366408887651b2e27e421491a11ac5098e25b83890762004c16781250076365c0b187370c5a0c720e9c2cf0026087c29d84b708ae0e24092821304c607b42c482450f960dc40e9424587120ec4858890100b6079c3a58497059507b639083890762070444c889b03da42c428b87cd214e09140f34213842600ec33b88411b39098e00982c51b05087e1c483b1269e161c0be889b0f9a43140d8c14f10c9023e009808f035b0f045b0408f811e06c41318bcb05b6087c0d642db906e2f5210fc21f113103de1a680f6843f42c410f4263859e06c4047801304c61f6485890b51056226417f858909520c5404782da84c706c4047801304c620ac44c88f305fe162425482db062b2de44ac866b12f50b6e16d883705c72ef44e68b9e85b70c045ce4263a14e05f4047826316f20b6c024858885b7226c85a897b01524ba43b789f50375098e85383b103ce06c41c3808f0382087c2c38589277206ac171878f0076098c16d8837062a0b5c410871f17b50c5645385e085b7229c5e641ab920201840e087210e961d2424b85f7062a208411081ab05b647a218ac26704d20d02171cbd3106e2f7210fc901214e05f41d880131136228c85a883305fe0d4c8e78ba9173a26ec1f387488363004c5c584bd065104461678124811f004c25b808f16b62d9c088882b11e60bfc9538b5d0cd62db2088c3b1216224040f3811106ba2d62088cb67022216249dc8b69114e2dbc88e8b648223004c5ad889b216a4a9c3b28b6c811f087c1968589011e044441582cf05fe2df41808ba082230ec4858890103ce04440d88b7c822312dc5ea8497258e28ac5f1408f843e162419684570762004c04793b9095a218c46488df022220ac47982cf05fe4a9c18b832505961f7c485874b0e9217dc2cf42cb8762429c18a81e68223023c10f858927720ec400990b1214e079c16781108443070439081ab10420b640c7411180c205f422b84ad10c623243db8387062a044416580b90356165a10fc8992162429c0be82e2811f0cb41c384b707620704009808f0fb242c43ef90b51056226448592a7059e0bfc2c3858927720c5c19287210e961d24107865d0cc6123c41184c709be137437688e110de267445d82210c3221b4316868a811f0cb41c384b70762070400990a703ce451c0be8061020e0b8c2c385892772125c24882cb105623cc17f92a7062e0c94390874b120a083c41184c909c213740c787c3084e18443d3821f011e1e241b8c0cb00190b2e48092c707ca2e145bf8b770e521aec3b186f90af202ac4c582cb0e264bdc29283710a910f9625b8a2b064b0b145e342e3865a12dc1d880131132226c4518325120242d441982ff01520b8c09c874b0cba0baa196c4b70653004c5c580a925d21f8c21f431580c212b4431800b8f6e1f040054007814a001c1f2832d07ee0ff418a832917f62ffc41b853b07dd0ca618a832d0652317441b8c648653488429d832907de20dc1678c1087fb0fdc052840517fe31746388215102e0b3c1d987cb0f9a0c2c480889b069a0ff2202c3f7014a4604910853b0f9a20b417f8405180a30043748bf4880b46043e6882d05fe226c3e5890124420b3c1fec0130b1212a41fe8c0b0cd6306a1fec3fd106e31ac43f8c3287fb318c43f8c3087ef02940098bf3184608546108c2b01560ce625e876f144e282449c432d86720cb21f7d22106520fdc609433986e60ce21f2c0a50026) (q (ReplayFast.packedGroup 6 0x1f600983c100f9029e22584ab170a4eb45c14059a28e357c6a24045802604942258432803b15a449b876f27421f9421e80a7008a191c31d857f22060da400e8058846f08dc608421f96961d5c5a0407d812a017410f8281014a0b14183807d059e112c661407d814a262403e8d38858b0b145fd830b97e2301c2368bfc843f025402e821f000d0c1e6968e1f00ca385a175c88b16f108ce0928065171d087e05289370ede1f9436d89fb0b7a08cc10f82eb0b1212a43b7868e85d72264451890110664aa417f8a18843f004c092821f1af608046bc4233841a28541198109185d0256003809505b71e3c13a80cd8cee03843b1854d0a86211498c8688812b0254055801301990b6659f8b4b169a11bc5aa42b5984620dc612419f897a02ac21e876f0fca45bc2df409580ba001c04a819f020e0b6415a8cc105b620dc66142db9132228c4a890b11066429c17f817d239e32b215ac2b50762387470f8e170852254490790b11abe162216cc013192a004c6bc82b5842a205c4d792fc833f001c02e80950026041c0cf4095814a004c04a8107056a0b145fd8c0717fa30143d48836858b313410a8c56851b162444d88a310660a3215acbf318460854615428d8f9a4d8c85481bf102e0a34631418f97e6205c61141078ad224dc3b793a10d9213e43f2851d008a0d8c1b38617099e496204ac0a5169101760038013096e041c4a584a5031e017404a41ab802604445ad409583560a0404a82ab802625d448b82ab059e331c4288ca4855725843dc8462812b049425b894b00260b3c04a41ab896e252c02e80a50356029448b820d044306fc5fc8c57217e0524617418f896e28ac083404181560fe4020921b086d041e003810704420aac113818e843f0b3c650418f814a262425b93a7056a01f4520818e80fb049418e807d1a66148c686407d824a320c69b821f241e10a495490b100f90ad669c82cf19990aae0838007044e0a065b082cf16ed08860528107000e089c11042338b66305a110cc0f059e2fe2106c01302222fca0d5cb3f059e2d02083c4b7000e041c106805d096e063c3e6889b0b120ec43e590b103ce429c41689010382004c9d382130356357c71a8d830a460bfc6df41ab87120ec485881e712020a8c11082ff0466148c65381ab1b9d08ce72d887f1b9508866c88d8d1932364c4fc85231ac1084e2c485871202145428792bf2552212c2488e28841b001c25b820d00bb02ac02e420d800e004c08393a7033f12940cf8bc10a46072e1d881c100262d845e28b8b257e2e6c17f82d7069a20b43cf827f112d067e0098b8b178e04241808b9a820f12dc0528013020e063c3e587cd120220b4113819f18a6308429182ff185d067e62c92a9100e1b6c20b8c2e831f0dc49b14107814a089c5a440d3833e06ea020c0ab09660fe421b8729099a15e4885804108420584056c1cb02ed026e1c484630a2a19ea04acc9f10fa3252020c0ab07f212cc8858437084203e2007c7cd0501001e009800701a2003c5d88cb7008237bc1af87cd113620dc6fc4041996e004c25b80951a46378c0558df9228e1f643e68040812b12dc6b780951c0637e46f180ab0272032c3d087cb0f9a42c4480889b0b12357c4538e08812b037425b85091bc61d9451580ab144e4c2c15a83fb033a1bfc37a86d90135003e056800701a2004c29d80d3020e02543e587cd113616240c790b1025e12a4009897f025a02ac9108dff0ede10f400781ed89d619ba097d147106e347a007c013025a0e3c48090b1025e003c4de8e00831f226c2c482a3002604b41c79221001e19dc3b1803b259a3832007c013025a2404858812f196a003c700412f906e357c6fb412d9ad620dc6b64107802612dc083812d071e460491087cb0f9a226c2c490b1025e0fcc694412f920242c422b812f0776451c0f281e7196a12b403082650d76218c70087c1044104be32686bb0ede34ac7fb8686825b04946b6914700ca09c46bb86bb1ae9041e083918124421f2c3e690b11202226c2c487651bfe38344538d5f1c29041e25b8d691ae202ac3b288a7131604e46ba8d7713fa0f447fb868a81a7001c00983c1175502b600380130b0e226c3e680ad1ade2ec465b87a1025e0d7a056c00701a2161c44d87cd002604b404a8bad015a001c096801301a2161c44d87cd012a2eb485a894111322404858803b01a60efc8979137258e117c3eb817d00c21b6c2fb872112d2226c429889903822ebc22184ab020e197c96d884b17661324263853507da472c23580ab097a2052096c00701a2161c44d87cd002604b48c08c93272604be06584b7001904b62c3889b216a2264858801317124a9c5db8765065503460528013078230f2056cb7508962eba04ac35f06c9023e85889010117225489b400f877e44bc0d59136800f001c047808b015a003c005805b1912019466d405b80160a8c18e83011951002e1c483b123021f2c3e68a412162240402d889b214e079c3a5858927720b44030849700162002007c0d1001e33a4644809519a2112c66d40958d76336c673894d228d003e06883892302056491087cb0f9e1f343ea90b1102221cc416889b05fe16249dc84a9001e004c04382c5228e33843e88ca6810f33d43358cae801f42c485383b103ce01840e084570426451c15782ab054e12b4431886922c2) (ReplayFast.packedGroup 6 0x35c05a808a82db004c64a86071936055c3b28c9e80cf0ec41c4810303ce42c441591650fb21f3485493630fbe06fc232827d00ce0bfc179808b86c21c840454165890e1f8c7ab408b82be074a033c0130eca02a497482631b01003e0048007001e019c04580a5041a2fec0b2816d180a48841948bfe82db1f443618bf5113a2ffa0b2c0a50615022e0528009001e001c0338237059e0c72033c0a5022a019c5fd8bfd106e228c419808a80cf029403381650cee1d8c95b86790b7e05b441687cd102e31320b6c2ff02da278c6184165814a019c14684a902da20ac41689010f9a42d48c0881718ba27dc6318c4d0e96067c32e868b02ca31820b6c2ff02da12ac62789cd186505b662689cd1861019e009818f21ee0ad2007c009001e019c0b680a500262fcc35d8c05244205e45ff416d8222029435d816d02f3245c113822082db05b4416889b05fe0b3c1cc93b9182905b63e6918107b5019e0078009014a05b46038bfd014a2fc40098bf324d224145fc87cd044e019a0b6c00f014a004c16780a925d21f8c5138c0e801f00240af80a50026003c5f9808b105a1f3485493632302053c0658bff0c0e2fe2045c0a500262fcc17f830117e9003e18680a5011620b43e69363019642a40a784b700261d940078041855244f2007c7cd230242a485a8389037e0b5463780410766003c0b640bf832a0ba2045c2ff014a12dc3b280452442022c0348301185d022e1808c34808b0c0461c40418f9a45cc8c08c6e801302942c0820b0012001c0818013008a0ec40f387d921621f7c85a882b1216022c99f84a9035a0b3c1ac80408117040c1d881e7216222644158013011602fc41b8b8f05fe0b8a05fc013171a0bfc11a8b9c81170ec40f387df121642c444c882b0fb21f34009808b106e28a45c792c705fe19744e28b9e81172e345e982ff24da4b1c5ce806d8db62882022c009014a2cfc5a58045017e2d2c0098b43169a20dc16c88a310ea20cc4db4045814a00245a5821f014a004c5a18b4d106e228c41982ff056d0026052912d000e040c00983770762079c3ec90b1216a20ac25b80090e8a0e0c0af81ab05fe01141678b5d0cd61d8c1ee8b6c808b0bfc4ac8317122e4a9c5be4009896e040c1d881e70fbe242c858882b0fb242d4004804116de2d640328b648083004c1678b8512b24b1c32e866b17060594345400982060ec40f390b11056004c089811500122d6c17f830116b900261d881e7216220ac009804105fe0e1c25b87d9216a1d94022926d0db601b411380f903960f1c48a8009033901b61808ba7254e2e82022c301175101061d881e7216220ac1c389c10fbe242c3ec90b503822e5c390926d00762e1c193879f0eca09fc9478b9480774b1c32e89c4803b24143ec889b0116161a003c0a50b02001c105400f85ee0a12003c041003a003c003803b00da01140a1c0130d86245c083813f0e3e050c10a844b1901050e0e08d6b1a3e369c1dd914705ae09543ec413f9bea112c694406d808200740078007008a01261138cb1002612dc4a584a50382089c48b89751bd21c7c024806d1a4236a46fd83bb04ca042e16b90bb12c501b60e08d1d1b4a0eec8a382d724f101260098d68808b001c16d801c8077010400e800f000e004c5c48b5f175e0e340228bad089611bc5ba803b176d01165d784b712962edc16d8b75228e2eac56e87d8808302940078b47003a001c020806d096e252c6248069187901060528bf70cee00ec1638c49042a30fc25b80411879007600780a5008a007402440cf8c6e23cc04783e280930c540368049019e042c6908ded14821dd2085c06506a2347a067cb75175a08045d7406d97ee303461f8c41027e20da00ec2ab001e011418a83bf0e420b140e080a5000e160400e810700da26d46598cbd106e12ac221835511364cf49b6889f109642c43e690b5021617dc89b8143019d041e36b8dec80db0efc0368589267a227c44c889b020e126c3e690b513e6205c2a183f51be901b6254809512fe1f2c0364107913246840bc401d820e02ac25e801c862b1ffc6fb832f1c010b161558045001e001c5af8bad17722ebc1df8721038220dc255844308de22649b6884b176e42c489b85190fca2eca155c045014a003c5a3814997ee30fc40b87cd113620dc620405f8c6e168444640499902019465a4045814a001c0078045009201761138deb1bc2089c0328d1c808b003c003805d00be01141138cb0812b42c44808d5e808b12dc11380451bd6378403ec227274e12dc6f4807d1b4a3f5c2e889050fb2357a03ed1a10851017e0078007044e2eaa02ec007001e0294024c227187901162c4889b0f9a0dc49c9400f800e017404a807d058a0124007805f008a0b3c22583890762245c1558ca701560d343c2405f824a052402f8837190d017e45189511066323c17f805f18fd052610a88170f9a226c41b86c31a91003e0a48315199e451c66087d9015612f40074315859e05261d881c1024a321436189171a8605246874049858a01f404a805d000e1fbc024844b130d0126009804916b216243b088a3170620cc02f8958858b01f404a805d000e0294162831506530294009831d059e2fcc5fe8837114620cc17f891717e90c765f8835118250c56052805d012a08da162cb3f169602fe5a0813f017d0a0699f82af26c9))))) (q (q (q (ReplayFast.packedGroup 6 0x212c2e7933926d617349a78443088a111c03085f7068101f663084ab18d1010600480411552004c00380cd00fa15e4477804100120294548814311e603843aa407d800e04b4020800900fa052603a93b915f904b606680410012001c009889b216a23bc096814395a62c0c32b838d1da61cd2096c00900ea22648588013014a0104066889b216a001c4778a910cae258c48b8ae4819b02940208009000e004c06641138c4219a43d688d0819b2a4458283e9019a23cc47e88570b12025457d40cd8cae01f64cc8af680830024020807d000e2664555407d8082002400380a500262a245528ab100fa2ae406693b900ea0fa45218ab70fe22a9a066c013154a226c85a92a707d22ada03ecab100262a943c9845700fa4ee42c483e9156e4a9c4798ee10cfe42c404a82ca80fb0ec40098793113206648588901154e079c3a582af23422a8a024cd47256e3722020c007038a01f439480cd0af21be402086d5099a060c0cb8176808301f406680410026002402481131486229c08882cf025a1fc455e40cd8082004c0038009009201f408980a500ea0344096899901a204b448b8ad5059e03349ab8abd216220ac17f40cd819a09d47ad412d8ec60b3c56381158cee04ec34486f10dee0282089cae1022601d445382cf1599044e1c380f9122e041e07b8af281f30ec41c38b2f0a7622149a79339059e0d340be8103159a473c57940d180ba1dea05ac3b115c22cbc14793b90a7622642e7852880fb012402083870012001c009807d00ea02d4068816b22163b4429186a701f21cd416788f31dc242c4480858d066e2af207cc721076207041c38b27129e2b8457982ff05ae0d34415882d1042118c87f8901101e099c134817f030a198c95483030dbe20f2068c01301a203e49d684a9017a2c2a07cc387002608442918ad515ce3b8495340d18026084458840bd815e298205ac00900fa01d4024800700262b8c59e80b5166205ac8858ed10a461a9c3fd8af4816b004c0048ae30d621fec589935d010f275457a407d8092010400480070ade115c009807d1fae021c4cc82cf016a12a457380bf15821f7412380f1008e295205ad3ad1621021e0438fd705ba2bb456389d51615021e39083b103824ee429d84c511324ce4320934f26d6212c030849b01761884198844c80fb2b8c59e805d16622664589405d8b964ee2024c3e9000d0106003800907d202940098a8d153e010454c89991525010635887fb001f0b3c0078a8a801307ec003c0090092001c488858911361f343fe400780fa029400480410092052402e80070026050c0708113022a15342a180f90552140203ec0a500120104024814900ba136c0df80070206004c18a8721077e44bc936933d25ea1f6485887df0fc21f3444c890b017a04b4963939f091e05442a0850d0d2e132c440853c80bb01240048041000e040c00980d106de1f2c3e687d52162226c47f912f03ce162418a83bb00ba19e408384ab11b101760978d20809302942c0820b02da0024043805d0092057c02ec00902da021c02e8007001201040b68087274e159c25b81030226045407c80b5077e44bc99e87d90f9a10ec065913d080e00a426885c5197a01f46ff40b59c2a01a46f5408782da002402081bf000e040c0098179094a055c04380b5196e381c6fc8d230e3e0eec8a3826521621f7c8fe836082af004c0048041000e040c252815702be063a0abc1bf00261c841df912f25ea1f6485887cd216a10ec0ab9181196e381c8fe90b90e6d055e6b781571ae9063e70a8e09244235da0bcc10300261d9435d806703ce1f643e6897300b601944bc851282db002405280d1152102d68c092210f9634a48588ece810f35bc6ba812504e23b3a033c3bf077634aa02dc1252302348a020c041014a44b2020c0a500122d1c5af8007020601045d6805b00ce2ebc255844b267a2dd41db88751731019e5db846f020d016e0048bb9014a00245a383bf00822eb40038103175e12ac99e404180122eac0048baf00262d7c02d8bb90d762edc25b8b89071a02945a3815f16ea451c3ec90b50081016e0528009168e001c081912f0fbe242c0098b8916be0e345d7926916ea2eac89787d9216a12dc3b28bb700834a9c2574009814a1604004820a801f2a3c4ea8a928013002400381030026003c1d8933f03ce1f6485887cd105642a40a7804100b6019c05a87c90952021c3b7842b198212ac66140678f9a119440b82cf1a8604948c082ff1a7a0c3c687405b82060ec40f390b110561f7c3ec933f0026019c05a87c900b6021e66b84ab19c1016e1d881e7216220ac17f87d90f924cfc25480130cf2021c02d8a3d24d902d664b84ab1931019e1d8838922ca1f349b190a9037e004c232881704fa019c8c082ff05e60d84390808b8116394c72389171b89022e33c876f1c9227ec6e34067895202a45308d788083040c1d881e70fb21f34854814f216220ac9b180cb0fbe4cfc254801300ce022c05a87c92302069c0208ce682cb1dbc34840b5802602a497487e3144e3252045c7cd26c6032c1d8838922ca42a40df801308ca0b3c13e837f050e04948c082ff05e60d843908165048a19346a789171a31019e22b81030762079c3ec87cd2152053c99c90b1105645949b1803501960e243ef81bf0546019c0b687c905fe0bcc16888030f62) (ReplayFast.packedGroup 6 0x1f348c08a6e809b29bc05183728083003c0528007040a2a22007c00703fa010401d8007014a004c0268a99165e1df400788db121a014c47988fd2162240442b912f258e162424b8b20801f1df45978a7f042a2c5c56d838d001e243458585b109621bdc4ef8342801f4ebc2d886a70db6003a026c0070ee60e74020803b014a004c54c8adb14fe07041c693a52782239407e8b17158e1f2c06a826507763b7c41082d7252e2bb2020c00703fa021c00393af009a1df400983430bd21a9c01d83d5014a02e41ca873511f221cc070807511b602f407e8395275e1a9c39a88fd0f3623cc48085b10db61df402080e90bae2132074ca6d258a2a52020c0411519038629d84c52106426483d818b09e102e6003804d002616c436d803b014a02e205ec77d0d3502e654f8a8515c20e4c05e91810a761f2c03a890111b6175c59e404d800e07f401d8087009a14ec03a8007073a16c49d793c113561a6437e80e5275215142a18787139501060208ad714e614ec06a881700ea1f2c46d89ab20722b8c8998ad0810f001c0fe803b0026021c05c8ad4810f001c043853b073a400c01d80a5000e004c4a38a9300ea2b043e588db137a2c4a05cc8c514f1021e00381fd000e00ec3be804d010e0e4c05c80bd82b2006205cc0130b0e226c57090b50e3a1a9c58c4087807601340098a730b0e226c85a92a715090136003877d274a03f402690430efa1c6c46a828b0dfa039484e404d800e4e940268373000e0e7480193a50efa0f5405291ed103e161c44c8901010e01d40a68a70810f43ac4ff8b50809b004c020ca73084a2b5a01dc205000d00b65a8853b169d00663878586801f0cfc39a40099b2e36746d180191acd001e007800700122aa2003c00f008200ec004800712221d82003c009000e003c5814007800e00240688009001e001c4788afd000e3dc435380e90bda1dbc009804d277214ec262889b10e213c483d9099005a420a01dc00f0082002457c400f801e0024009803b0b1212a405e8aaa8077004c04391a90076003c0048041155a01241d881c1000e226444d88a3216242d441981e7138203840b58ab70e3e3de494786a705ea0bf417d862f0a0a209c3f180b9054e1e0482888b70c31038655b92a71561021e0048007010e034674b8074810f001c4788009001e2ac40438385007603440098007009a0ec40e0853b277213144428899113621c43b78f7120f63fcc35382f908b21612068c00f0082002455640878012003c024c013154900ee00780a500122a22007c03b0012003c02080071d2e01244168831216a215c446893a809303440248009000e003c74b82cf05fe038404388a714862af2070c04901a20bfc16780090076004c003800f1d2e038425484ab017a2c22070c7610b122b342d28af281a3002401d8013000e003c74b8ae108de2b62067c2b30b1101b64188857106e2a5a024c0090076003c052806d0092033c16782ff151e068c38092d91515033e4168831216a215c446883718d101b60528013151900ee003800f00763b443538009002601040248ad7163a1fec483891315d100ee0208009162e004c020800f00122b5c01d88a7120d00ee00480a5000e0104024878b163a4a9c35888f30ff62404043890700762ba2024c0071d2e003e00383cb01a201b41d88007001e01240678387002603840fd8917011618dc1678897024a0d3455e40e181a201b41d88007001e01240678387002600243b192b701c219dc09d854f0de21bdc8c182df026618ac316808b08de225c56c834d15d5022e0838ae080db001c1e58007008201b406883b1000e003c02480cf09b61d14020801300121d8c95b80e10cee04ec2a786db0de21bdc8c182df026618ac316808b112e2ba41a68ad68117362435c808a81a30294003800f00920344067804100122a7c309876081a3010405280091529033e1d488f480db07ec483404980da003c00380cf0796001c009810f02220124068816c8093004c08882a301a21d8c95b813b0db61ae46e9846f0091034606881fb01f1044608881431b2e11bc6c54143876214ec068934f03124adc6b3410f800e004c026875b021e19e40a1816d83f606020a1c57107521cfc35383b1070e131429d93b9110a226c43884f105f241ea087c2cf0cf20492067c06d001e001c1e580410026033c087814302da0b3c69e416d8ec64adc09d88b51b81050e1d8853b01a24ce49a78103059e05f40c48d43239e3712087cd890ef63612067c041000e07ec33c890680db003c00383cb014a001c009806d03f62a3405aca9900ba2a7a036c0a5001219e49a0400f801201d4036800f070e010405a80870286043c06782cf159a05464ea8b10821f3f5c009834f021e0a3c04789c8828701041678fd715862ba44ea8b06810f0ec40208013163e2b8c59e935d0c6e225c589834d010d02d64788006801f02940098aa1151a0424007406d801201d41c38041002601b40a1815102da033c05a416d9662034459e4151963a034458b414380da0104003814302a23f5c0668aed02af1dbc07486ff0e350546598853b01d24ce408189eb26b9050e1d88b1f162e3f5c16780e90a762ba45618253042d01b6052801315422a3454c83b3021214ec547936b0b9a01b49a040cf819e2232096c3251a9d033639083b103824ee4262853b1132)) (q (ReplayFast.packedGroup 6 0x30920b6d221023e0ecc6384147800e07d442f8c56808b00b43e690a9029e42d40038469008a4944834905913610116003885f03ea30ac17f80448163001c0a387630b26001c04880b080e301c438e40b1828e02c43938147016207d461e800703ea0294016817f02da30820bfc14d0b1105b6451883305fe302c61c83af023d02c600381f5014a1d8c01689170df61c5405880718156289c0388312816307340584147828e02440034147800e051c32880ed096e093c0fa80a90452003490d84e7018a27b489380b8828f05fc0a3816d030207d46068c3f189610e46204181924634ac1da8db082db1c9c0b6417f828e05fc0bc81f5187905fe0b68179815627b4513822925d2486c0d187010e32489427e81ba82db00b40fa8c21029a26242c48899023e240460d8c7b24d231a20a3c02d000e1dbc4ab864f127207d40a68c21028e30f20a6cc4d0956313a0a3c989071206fc2c488991136228c3e68833215246041eb8c1518e2050e1798110827f12f41e3826d015602fc09f81428237009408d414382720b0c1288072827f02ac05f89cf080210fa08fc38f113626fc45140198032292c9a7410f91e623f4858879b03ce233c3d04107827e37fa07ccd2b1bee112c70040e99c4234c42258e18809331ec7778c2c805b07ec01640338df225dc019402d805a001c392802d009212f4055876303da10f2024c02d000e1c9401681f5000e1d8c2c9810e805b08140fa8007005a2ebc5dc8b4700ca0efc5ba8049015612f451383eb014e2eb407680f91d79029e2558837014e4cf2024c205175600b608f84bd015607d4003802d17ba2d5c51383eb009203a45e980ed239a03e609c82c1045103a62558837267e029e44d810310a6051c09c4049805a03e45f7811f03ea2d5c5ee8007170a029c4d382eb0fb2070c85a8be311624a9c074402d823e12f40558007005a01240a68107009200b408f800701f2050c4588b8c828702ac51384bd087a001c0a1816d09564eb44588b9482db09b45c78bd7073e22bc0f19006820f0124016811f097a02ac0038107029b03b409c81cf13aa3eec82d91cc820f0e14024802d023e12f400380f9020e05345e893ad012a20ac17f82591739041e1c28bdb02da2e7c1a68453020d05b619182e2829b12ac41b93ad1132066477a8ba6828714247eb81432436023c7dd8899078e20dc5cf4049823e001c02488b101d10126016811f097a02ac003804905d603b409c8103239a44bc32e8fa680930e1401681c107661c8408f84bd01f2029c5bd8bdb0cfe4a3c7bc862d0d16197496390ff120a242c17a87df0f3e0a9c0f3402d823e12f40fa8007169a03e45aa8049275a12ac5a581c3049e00b20a5d127001a11442738228823f2f1c003814d029605e4136811f0ca2088c5c5411f977605340a58179023e0ec44d98589267e4d949b688990206197436d90b1058e429c8e5817d02da0e2c07c853517cd05b60b6800682f3021c074414d823e0ec4003814d01da12dc0068103225e1f7c4858752829b2eec0a58385023e001c0a689b302db162499f936511320664081865d1dea0b1c1a58ba2829b07d4087414b8e42047c0e081f5000e052c32880ed096e02e4893800d0882040c89793390d5a49b20a5cbbb021e050c04789451779050e7eb8721076207042e692f5269e161c9b585191132413c77a849b173d047e0fa8b48823729344d04111877a1c843a0410f96ee2ef45a4844b1775041e1c587c681f30814003864f0ede24e434884a90d122eac08f8bc681d307d45a18233172d02b63948579099a1b540cb81a1015a276a073c56714b903961e392ce81c309442a540bd870a187a05cc4b711a5019e1d88066814b1dbc2da40a3824a3412020c2790081021e17880e680bf052c177404d874a1c2c0ee856b084501261d9820280770ebc2e7400f876a0a92003c041000e07f4007803b00922adc026805f11fa1e6c42b883713490126020804900762ab2007c0072426003a029c4a90b12226c3e690b500a50126024803b009a003c0208ab70ea22aaa02fc3970e6a1a9c9d7404d800e07f4020803b14dd01269d280068083003c0248041000e07f40268205275e16c435386db00be08549ca88f311fa42c4480879b10ae175c9c98589095201a4135891711b60a7c574405f801e012400393af0d7a1b341028041242607f402f891711b60fc403a82a115e62774300405f800e01242d886db040a0104026800f242607f459e83bf0bae4db4482890109521f342339373272616dc58e40538f1a1712026c03b000e003c909804103fa2a149d785b10d4e1b6c9ca88f3216224042eb8a87122e236c14f8a74809301240208007001e00ec9098b11042a004c56a8b070ace1df40268b13122e236c573807512c61f643e690b50e1217143f1878c809b1c6c38e86db0d4e046c2eb40498076001c0fe8a788083010401d800703fa02940098049015e09843f1843f09622a7c9a68a9700be2a52024c00f0082001c009839d0eee15a439f92c90d8203944e580af0c1e0eac130404180760294549400f801e010401d8ab08083003c003803b008207f40248a6f24422ada020c00703fa003c01d8049001e010401d80070eee014c29d804d157201d44d58a6f154e460438e82d70f961a9c89990ec809b003c01d800707aa0132029c5871136) (q (ReplayFast.packedGroup 6 0x8e353853b1111003e4b1818903820e141a682d7001d006625e80ab13da16fc21f864b243e45ba006c4bd0b7e192c01a4009915645b44b14005840a00060038009001a00140128009000e217c392800504da0004022802d12fe162444d801921be0d8c1cf8431031d00660008009000e217c6f44005800a089c00c80050156001c0048001005a1c9425e8a2713da0fac20980231bee38041aa84ab0886216c0a2897d093d006600280ab000e002400080450e4a217c25e8a271c2a37d46ff83eb077e029a002c00700120034002400980b2006400380390966002201cc0590072006202cc007008a077c00c80ed0ca212dc0a54023808a0efc01683110db646c42eb817d120a1724511401980460064012c0ab144e48949744023803202ac0008045000e008c4ab8107004a12a451383ff01f21d8c69d8035867a19cc0998742804b00b41cb858911361f3485a87f70e6e032c31680ab008a12f449c81390ec6040c033933c804700640558001008a00b400383bf12ae12f4083802305c22414485806b0fbe215c0978dec8047001c1df802d0b12227c99e889b0cba040c928868b052a04e200cc001008a00b44bf85891132226c85887cd000a016c8a38de0800b00b4000897f0b12226c85a87cd000e255c6f4839720d21cdc7f687f70d4e18b40a780cb0535000600380010e4a0012004c077017100160228041005a00040048457000e008c00284a90ca21d8c348400587620e240df933f0b12226444d90b10f9a429c9b190a9006a02cc89d87af000a083c38f89e5228e293a004c0070e4a00240168007028e006401280498ec601c2012c05900c205b4043829d277203a200cc76300e2265c48b8147004a05b2004c0a5000d00060038019001a001c00480ab008a00b403d8589000212a4024407b9132226c85887cd214e42a40be814f1445002600c8001008a001c048800880b326bc70e40098152051c0b684a900560ec401687eb021e0d34004852300b24a9c6db4059935e3712004c02d028e05b41d884a9021e1fac01581cd0012161c9c580c1254e04fc04a8e2080130a8c01680410012002e44d87cd2152226485890a7216a0ec41c4811f20d2016427481528013226c3e68899054600b41c481cd000e01044b780090016066409640598762047c0a040099b463bd4004402b90be001a00cc001008a001c00c802b0952016403bc0ab01da19444f681390d1601ec127916e80b301140008019007302e4003402b805a001c2c48899113642c43e690a7215205f40a78a230171006600c80ab028e12a40248006803300ac0038019095200e405580488073001c00c84a9007200b4048816d00b2161c9c58061a44203a2024c22f04c210fc116841080731dbc5124019805a001c99f85891132226c85887cd214e4d8c854817d00c202cc0a7813d006a288c00c8039024a0a048a38e5b1cc2056c40d8d92807305644a8840b1a9d0066016858911361f348548007005a07343b78f450c9e1a2432e93650ca900060038001049e00e400080450546142426d83b1005a0e2402080490156006429e91f5110501260f1814702da148c012c0a9076200b43f5834d004a36ca01cc001000e093c0228001005602ac4f6825f02f2418a015c1470a12021c0b685230152051c1d8802d0fd60d341838025895636d2000c0070072003401c8227008a16040ef857f0072001c076837b009212a41d8802d000202a409c810303ce1f643e690a9029e06ec03b802b2416009498b817701ce133c3224049800e03b422b83b1005a0e240df8041267e16240818899113642c43e690a726c642a40be80b3029e00d406b81bb14461ebc3da8093013a04dc0008005118e038c89e85a30b2a083c26881290c723f5201cc04502aa051c01c80ab13da486c1144039800e044401681df08d201240b6834d04b200e42558db282db35e42558d7a80930ec41c481bf1382118c99d882b105a20c40248857135e084c7264155808a04440a3802d015208a490d89ed060e26bc25580491a5e07a4714414d811e04fa02cc3b11132047c8588901135e016471f4147805a162444c889b21621f3485390a902fa06c2088c957000d02c6286845d20260e240df80b1022204fe3e588f322e242a2058c2f305ea3b0203ec0071136047c14e8c23185a01ac9d64049800e1f3485a9251009242a2022c007016207d4016885f001a01146208c49187e110c255807d0156289c4f684bd07d6104c0a2862d0d16197424f885b06a901f600380b103ea00340228c3c809341a482c89b8801b194407684b704b208a457f800c808b00b400380b103ea1c9442f826d008a02ac51384bd07d601f4024922524a2226c2c4813f24420ad41cf88af200d04fe62e84ab18c901260168007016207d4392885f008a12f40558a2707d601f4024813f028e0d54255890118d6309495486db2249051e00381f50122308a09fc4db005a001c0fa8725027e055408f920f0b0e051c62d8c3300d609220a3c1550956267c6318c310e961d2408487fb0dc61b7c32f853d0d5e1dfa024c02d000e217c39281f50b124eb444d8049023e04fc0aa407d80fa31ec6348c610b124d9444d865d10a61a2c3169292808b00b400381f50e4a05342c4889b11461f3485a8833215201140a390df20d20e7c0b68c2d1846309c27193090886) (ReplayFast.packedGroup 6 0x2b3201dc00500362afa01cc0050036000456740238042006c00881a5000a29c401c8ac68037008c010803b0022069403d8011034a0e1401d83bd000e00144c9806d00b60174035801b023e24742c48667095201a4584401b877a29f43339269113e241400d8a7880d729fc59086671239016e00881a5007601b400280070ca201ac9d3805b162101ae4c9896b00d501b6002800713260e141de872100fe06fc03680390b0e162449a895713ba247490786670e9202c458a407f890629f203dc3bd000a019c57d8a770cce227c57b84a9122201a403d407d83360d1a03dc005000e2c0c91c806680db06fc1c283bd1132226c45187cd10664e7c0a183d680d72a1401c8b2e80cf0014003899314ee00e457e403b802207dc0338011034a00ec0108059075e001439782f100022434543811f04f5019e00881a500420004002803b004601641d78b1f150e047c1dc405980020014582403b804200440d28005000e264c01d8001000a255c59e403b800a00045988a87007302748c0402383ee0042010c1f100230014008401b89522b72008c0111516004400d8023004200ec0038a6d00b200e4548899b152500e6003865100722a344b88a92807300e448e40598022006c011802100760ef4003899314da0e5c0df871f00022a541aa89010e92201c36d8a8f009e2a4403e91250b0e16240588a8c8077001c4c98a6d15324ee402e83d111362a34403839f0b762a3a011c007003600444c98a6d153e3d144ab876f151a2a64011873c804300440008aa0803700040088aa1077a006c54c80950022000455081fd15222a542368a968037001c4c9800115421fcc54f83a5277214ec02e889b08be2a3485a86e502d207f4547929f14262a42008c007132600ec000858100222b3c7eb806b1579004601d806700b201b4032807b00222c24258806907b1004602c803b00ce01b403d8011000e264c1dd8fd709b600841cb816320d21a9c00d8ad704822ba200dc3970e420eec0e083550a2e006a010ca73073e0082008c0590076019c036807b00ca001c4c984db00220f6449e801a8023264c7eb8a7b15d200440278af880370e5c39083bb03820d548588901011e44dc897874b0e92161c1f185ef030e041433286610dba226c319801b0b5101ee00389931fae16040358af280db000459e8a8700f62c7c3a8806c80f700040038993150e16041aa90b112c62bd4035c04f041500ee02c803b000e0e942b5816b03ba037c4c98001159e3f5c55e80bf107e034c2c18ac0807700ec035406d80022c4a01dc00703fa016403387bb074a00d40b5806d00ee00ec12b84d1107e3f5c573809701a500ee7eb83a5006a037c0b5856b007601ec33f838b275a1cd425486a70a06134441f8583037601fc21e407b95e61bac570403b9fae1c841dd81c1070a00ec047882b11e602340f4807b0e6a1a9c17a87190f3e1b6c153926c80f70e9401a816b15e602fc05780d3107d01de7eb83a5006a037c0b58ae5017e20fc069858315ed01b60008b1f08962ca2033c00712ae0166036805900ce04945638acd244229c2033c05900da01dc0328b2100b201b40338077800224345988a87167a004c1cf808704e24ee44b1889b0b762bd2036c00700b201b403b89931dd2026c0328b2715b20174590407780022cc459e80070002264c774805d15c501b603d807500da026c0fe807681370494563805d159901de03d80750e4207040338b1715fa2cbc33f928f1ef20a0401d86a708b61c6436d81e9123646c2033c07b00ce01d2036c07b00ea00045988acf167a001c02e93b90a760eec1d28ae311364d3c0b490b503122bd40fe929f14262c1202cc58100b24e9410583e900b301b4003807b000216043b78059041501b63f9800680cf4ee44de8898804310bc53a401b8f9a0e3c9cf820f0e2d004601d814d0135000600880a500da004c0338001073e1ca42c0801b079e19dc23b88af04da438c328863f00f200841b588a90c1a0c242f8854321d1006e036801300ce16040008fe900ee1c7c036801300ce00044c9858100362a5454b86130ec6265c41b84431532226496d88b109823f7a00dca0b00220494036801300ce00044c98997003614ec58b844b164101de008812500ee0ebc036801300ce00044c980a71e8a265c54f8af30ff22cba053c06700da00044f78a9f163a112c593407780da004c03380010b023fa4033800100ed01b6008806d014b14840d2406d800a001c392806c81270e9441f90da80db001c3b18011024a2a3456c844b15ae169c56a40118022001c0988fa30a4215f2008c005012600140f88007014e02943dd8011152a245c547806d05fd029e05287bb0022245c4c9838501ee1c945748abd08962baa052c07b000e00443b18075014a13ac053805d153201741c280f715d9029e1c282f10117022c54f4011800a07c400880070f761c9403380779222162444c90b100ed004600880a681572c0c02e8afc814f019c17880a7113642d432b40a780f6052204ec7cd10f500462b88011000d02563dd80068127019c896407b8086001a03bc629152101ae4c9800680cf1dac1e29255000d018638e871b11aa1b3420e812280b7142c396896d0132286a02cc04f144a13042d893af0692272a022c0fb0e3500e63338a96806b15ac98e402d8382042a012c4812145)))) (q (q (ReplayFast.packedGroup 6 0x7742a3860b005614b420185fc8057001403a8059034607fc0f887f300721c64353802b0097000456f804b167101660f8803903fe016436d805b80022b2c59d8a9d21662c9202cc1c5000a01d41d281f10fe600e400f80170a6a4bdc292854d083e014c0ee80ef035222fc41f88350d560bb40da80590c56499c01b401380022b7c0098b3880b3001403a8535083e19f42d68059081e210a02cc6d90e31014e0b3815d0c15007e00f8f2901321c041e9822f0bf900e6002835b00e9005e29992f70a4a135400b402b8002349c18f8c46800b07c40008039000a086c0ff8a9d15e200ac01c81730009013e353902080871c748dd88d50b8500e60ff800115be07f4021801d00720004578839103e203dc54e4043800a013c46b8042809f007401c8001000a4adc0f883910e3e2c6c54e8b3b0382013c55a8637111a07cc47988fb2162240442a92a9164a110c42592db09861464596939d0ad605ac24b89e10a01013e00283c7038a0e94136872b0081012e3fd8af0808715bc3ee92b9048e4c84078825b008e1e5c3f19111018a122a020d243048e499c09a403980022ce4020803902ae07c40008a9d14722bc2020c1f1000201046d68c471fae00e2020c00102ae384201cc001000a00e40208e731d3600041c292b701ee3762020c005000219e459d40398002384433c8e12800b07fc0008acb03fa0004002802100722ad401dc001059e2c0201cc169074208ac4d0809f06f20a5a015cfd71675008e0008b3880230004008402180022b7a002c1f10009004e9538b2c800b00140ff800b80022a72002c1ff00022b2c0058005002607fc000802116760194592402180021c7c48b800f15e1002e00981ff00022cb45658001254e002c479401d80022c0200dc097049a097a009c001002607fc565401383fe000459c8001000a2a740e0801316761c847b885d90ede1fcc363863b156a011457881890dca0d34246401380022294008c2cf1569002e8588007a28e2c92002c1fd000207fc5804001800e071c00883cd0002004c13680eb003a00141cf8a3f115e04d41648ebb0c7e0892003c001000a00440ea802a800300140088007009e008c010801b0016000444c835527722b5c56d805315a90006005800115a60ecc00d8011000e09b4480880725521d2c56886db0cba0f1c8d080e505924c8c0258a8c8047001c005801110be2b82000c00b00022b8a010c00b003a29ca005c0050046008401c800b0082006c29d80070022013c003803b00860ecc48e811f0cba162425491cc80870074033805315ed00ee0038043165e00ec5884041800e004402780210072002c0208059160e2bdc1d9811f019d01660088023004200e400580410e420e3c0df801b054601641d9891d275a483c3a4865d095217dc286868b0c5a128c77888f308ba212c24780b702250166010801b001600e4020801115f20d54480880713aa2b92020c0070022013c00d801102a20a3a005c041001600e4010801d0002243458980538ace0fe402980688083002c011801b0a76001c0218021000239ac01d8e3a8017008401c805d000e0104008804f00020044151805901ea1624451800b10662a8408c806c8073008c01c805b000e010c00e803b14f1016e00d853b003a29fa01dc3f90a1612c404c91cd22de10d201cc02100b600e4003801d002229ec01d8a77009f0e6c9e0403b803a05bc9d64023800a008401d80110002001c021826d00d6161c44c890100ee01ec1e1804f031a008a03dc01b00d6161c44c890100ee201c44d807b22e61db4572407b80360a3c03bc06b0036161c44c89012162001c021800100ee013c6ee8963004501de2c388a3106601b600081d1160901ae035801b003a161c44c8901100e29d2035c01b003a00045d485871132228c858883312c60bfc875404f80220e6c2e085868077013c01d405d80022cf202dc01d1509013e02780068097045c2cd403b802200742c08119041500e600e8001150d00ae00e912c804707dc025401789ca005c305401d800a07140088007003607c40fe802b007200ec1d9801d151a3ba41448a8f0dca184c9b6401d80720044003801b03fa00ac13683a5008600047eb801d006a05d40118ad10da24acc2ab871906da0b9c7a881e0803b006c01c8fd70022071400381f103fa00ac01d8021003a3ba41448ae9019a2bb200ec01d216a1c845708adb07161cdc39a853b019a0ac201dcad315220a247eb8ae48073004400381fd0056006c0f881c500022b8c5508ee905122bd40c480f5048500ae015802103e2006c01c81090076008c5478011000e07c400d8039070a0084178802b00760254011808b074a00d406f816b04da010c000801d216a1cdc39a862d0d4e0a6428291ad0e32416426884cf1026160c12f4023800e0e9401a80df02d615ac008826d004500ee00d80b5003604240038011007601749228aec8077006c0038011248a0a3a01cc02b0042001c0f8801b015601dc548402b8042006c008800703e209b41d28001167a2a841c8805d166215ac0fe816b006a2c1406f80f715ea008e1e380bf09ca403c069402180560046008801b800e00144c94011802207dc01c80230042001401d83b300b6001c00d8011034a29c44ab8acd023e162425480691581016e1d98007003600440d28a71158a2b0c4ab8837023e) (ReplayFast.packedGroup 6 0x393a053c00117d502960008b1a814700046ec409f80022cb204ec0011c61026e0008e6c8133000462a40978002384204ac0011bcd024e0008d9e811f000455a408d800233c2045c0011785021e0008a8281070004592407f800231da03dc0011c6d01e60008e7280ef000459d406d800238e2035c0011c4901a60008b0e80cf00046bf4057800234d2025c001199101261df8759120a1f642eb81e50db628ba015c3b320250066115839f21aa09bc8dc401380022c04578834d15bd00361d3885f24b60362004c001040e022400980091b3e39b45f581f518ee00640068e5c803300041d880891b3e01646ec82d70312258c3ed8819066608f4114400d8002245c95b8e670b8e3562004c001040e07d4960871f002600245c980011852366c3b18019122e35944b187d90f9a00ac0068d7e8057000464e8817005500660008d8f1b361d8c6ca8049193a164c00c8d7e8093000426280491aca258c3f082d30057361c0af802a80934adc015c2cf0145002600080130ec6081c0fa92c10e3e00245f28b5300562f7c48b8ba50002003c35c8879170100ae00087630e3e2f640158bcf08864b6c47980f30c5a24e45e1402b80021d8c0af859317020b3c5b54009800207d4103801300121d8c01580491c9600e4675800d1c610126000876302be164c6a982cf19d500ae00081f5040e004c00489170ec61c7c015804900961c940068053001e34d2029c0011b75012e000876307161c7c02582d7001e1ae453286db02763232025c001007232aa024c0010ec600e4601800d18a900e631b80d507be3f72015c001122e0e2c38f80390056370c16b800f14ca35043928cd4805700043b1838b0e3e057c2c9802b05ae003c5328c8c80570004015403980021d8c62f815f0b2600e2004c2070012012c0008457009238aa025c00125820004962805318e6395c67587250095014e00086b102b213145058053266646046e687d50a6d014e0008c67186e1e7429b40098002081c0048c731cae392c731815f009746042f98d52801300043b180091c8a057c2c98d4d059e3392004c0010ec60564358804b18be00242758dc280971d8c0af859314160004381802b9a2e0b3c65540138002081c04480130056367c7368beb1ce6399c0fa8c7700ce46043e591a114823562015c1f50002004c10380891386081c009802b015208a490d89ed009500ae000802a809700045e192211c55004e00082070112004c0fa804b1cda39cc7278c7700ce15fc02b404b8026000410381f50afe4cac0548229047a486c4f6805d00ae012c3d18ddb1b4239bc63c82d70e75012e00080a903ea081c025805317ca04245d24057896e4ba400180bf262e006c07380570142133c0bb405d8002386a025c00103ea00ae6c78c290096019418080a28027081c015801300b9019e0008d9f00b222e46ec405d800202240548229243627b471b401383ea00041c480a90026014c6d08e6f18f203dc6ed405380024cac025920f25521b6c7e9800120d21fec0bd8c36809700046cd8c291fae3592009c0010152004c114921b13da38e2009c00101524cac009920f25521b6c114921b0e3227b4353906902f63152009c0011b3630a46c783010026028a015c001040e02245c98be517d62fb40fa810916a62e941808b8100262f6200fc721037e10a410a90b1120244dc89785d7258e1b8428c884b0176126c08940138e3e07042219269120a242448588230f321f7c52d8667021a129a003c001002e001403a81ff03e2001c0158b01156a2a7400f80131675007e00088a7003d004e00083b103822ce400b8ab515be001403a82cf1596004c0b58ed122161a9c2918af1069a0a0c17f401380022ce456f8b2d00261ac447991a1009500ae1f48007800207c40ff8017000a01d40038ed112061a9c5928ab5153a2ce458d87e7005623cc2dc8aca800f000402981f103fe005c56f8ab5153a2ce45968b1b0d621f9c47990b10056001c565402b800207fc59c81f1153a005c55a8b1b0fce23cc0028075114e2cec8d0802a80a70014068404d901a0cd201cc5e3180500d60008b01156a007e1678aca802f07f40028075074a07c400b8039003e106c86d87dd0239007e01c826d002e001403a83a5003e00d40db81b3032e20fc049864303ba013431f85450a86014c297403583e224bc0028075003e09b41d285350a4a44ac08e8093006a22a432181dd0c7e48940dc80538dde0c8432c8685087d00e600b81f10241007e0d0892c802f005c00f87f3000a01d4291802a802f007c0028075074a15e437c8039002e06cc0cb883f03ba15142978991222500e6002807500721be42bc87f303e207fc0d081830a66130c926859d00a50166000922880a7000456f8acb16022ce454e8af1165a2c9438f81c1069a0b5c35891470fb21f8440782d3060a29a458d40398df215e40d185072722020400b401f874a001403a801f00721bcc029841b21b6024c0eb8059032e4b2a02cc26d06da02bc117835680a706842108082807300e43f9800500ea014c0d1802a80a7001403a8f29003e09b40f883a50a6a4bdc292841f00a6077445f883f06da0bb40da88ad00f100ae00081f103fe001403a8adf16022ce459d8a9d15e20e1477080131da63de200fc1f1000a01d41d281c50072007c02c81a3036e06cc0cb83d3107e)) (q (ReplayFast.packedGroup 6 0x16006800500e9001e003800c80030024000802d01290026104820500d1000600480130032000400a81f9001d004e0048013162500560098001002a081c589401590760002009c00900662aac00a83b300261d244808429005d004e00986db002a00cc00483b30e4200045558b0915260b3c0e08ac1003200ac214801f13f242c44808075004244bc89b874b0aea040c24d817d0cba0b3442591cb0a71005600a8009162100ce01982f1001200545888001002e00ac9108b0b03f22c24549806500922b0403a810900820082019c009000200cc01a80210002002456a81ff00560054588838b1dc227a201ac00100122b540ff802b002a0404588403383f22a4a017c02b003307fc000401383f20002004c207000301a4000800903ea004c01081fb005600bc04e80330032012a019c09900f60b3c02b801f256e01b2017c0130a460082009c1f501320024000807b0716004c04e81fb037a00ac0368ee11ef24a3c4fc86a70c5a076c025401383ea026400480130fb242d4017805701220b3c025402f800201ec7eb806d02be1c9402e888d009500260fa806704524ba411e821d001200841be93ab00b10026004806d01320c0401740098ec64b8c004402f80ae0194035402d8412081c57b40158e5e00bc026876f040e07e49418771005a235438e871b0d8e00ec01981b7002a01d42fc863b0d1100562848813002a00e2019c76f0e5e00bc026871b0e3a1b1c01d91e5006a162c0ff928311aa1dc401680331026011c344403380661cbc017804d0aca1dbc3b8802d0bf21bf431d90fd06ce18ac2aa8531247a259201dc8c3026500d63b7802d0d1d00ce397802f009a00b4382402f805e18ec323876f008900be016876f0d1100b6017876f0d221cbc019804d252e191c31d80fb0c9e00043b78715005a00d2019c0330ede159438e87390ab21c6a019c165005f1a042ec872f0066013425a84bf250612e450f802e80734b9412e40339eda00b434085d90ede4a5c3e88033096a12fc94184b9005e1c6c36d81f92696241c9ae8af713460b3c8598aae8067000434085d9001900b63638994801f00ac0168b1115261c7c23a80210ac61da42bb81bf160e2c245608443228e28c43ec8aab1046130c1f08ad5001e00cc03a402d840e00b441d8ac0805b081c01f8af72506081c516402b8116081c53c402180a6081c573401b93fa030c27a93b08027258c04c401183fa003601681f7010e00b4008800d003601dc00e8389009a0084009921d1daa08ac05d92750236018c111862d036a1cdc125803911e50086043802d0022003400d8077003a013405a802b004214441c4853f017100ae043802d0022003400d8077009a02d41cf801d075a0e2401583d7007a032c415862d21b600e6480803880371c942be8130801b00b40cd803b00220e9c1e4864f0ede43f42a181ef243a006c006403b804600ec0218077002200b4043801d076608e4010819b07924884907809f25521d2c05f86db0cba0d1403e805b007300e4059405b86ea086407040439f4600b201dc1f700590046047802d0022148405981f7007500460168011023201dc016801103ee013404380b5011e010c009880900ea29ac403404380ee00b40fb801d009a021c1d9808f072602e49d587ec807349a40414011805a02cc0fb8010805b010c105802d0546016a016c20b005a029404380b3078613bc011877d0c9200e4047401180220072021c02d014a002c04380430416033c46e808e808700b4052800b010e02cc4538725256e01d404787bf016900b60218763005a0454059402d810e010c35d8023072e1c7c0058061004200b400e8083228e1f643e69181013e02b448b8075001e02d2016c3bb11b6237403a8083011e451c13287d9005a1f3405a9181122e027a030c0430ec60ab410540438086082c02dc77d2332016a021c20b03aa010c03b91df0015010e10583c3001601dc1df8087016a4f043be8367008642c448081e5225e258c0be810300ea498c161869b0cba472c3a64043a7820e6c3be80210f96460404f80430efa0182003c1fd000d016605e90d305fd013602680b70182025c01180a30ec601e49748059012208c404681fb014e07d403f80b11fae1f7404d87c5005203741d180aa80b302dc01192e9043a01343b180790182025c051805903f6024c04b80a7019a19ec8b286db105a1c6440786a70179013605b80c10046013406880a90fba1bbc03d84bd00e21a6c73b40d1812e02c605882cf01220232026c0b70182008c0518093012e016416b822925d21c7411e821d0e361a9c36d804d0179030605b8205004502de00080b701a207dc25d87b3146e002c043809f01663d1401080c123010346000808f09da07f404381f70016000405993a5014a033e40b80c18f9642c48a38082816f000405a876f016e455400940b7800200743b780c1016e021a060c779000d02de3b780010bb6008405b873d0aa21a9c336809e816f0b5c05b876f00024e9c4b392af013d02de000808f039a1dbc1d680fd01823b1c05b91e5013d00260fd8008819b07d403f40c1814a035404340bb873e0b9c35f831881730ecc79740b7869a0b5c204404180821bd44354019803208ac90e823f01b6219c3ca40898346049c28340018002022205ac00115e102ce0008aca816300046ac40ab8002) (q (ReplayFast.packedGroup 5 0x4bdc22881ae8027183c2f58017000a002c02a9191239610b42c7800f0025005e00291cb085a18943994015899a440a009c7690cf9003e006800300aa472c21685eb0c1e00c4123800f002a005c3128013000a4644005919c802717ac02a841103ea04e409582950026064c0b8865b0ab6009a00bc5eb00aa000c8e5842d001a003c00a84110c1e00c400b813902560a5427f8019002610b43078031027207d42088247004e4c7a00cc42d0272186c04080c3003203fc53183630036467c27a831a803714ac98f401980de0764391852b0391005e00180550c36472c216800d001e00543078081000a002c00b829501fa223c00d9102802f015400191cb085a003400780150c1e020400b910304e60324313855500aa17ac0029191082200640d98926803311ec2814017800a002c2f580552322000c30d91cb085a003400780150822020401484d125de157a00ac60f00620204240847108fa04e42d58005003200a2009c1fb03fe0012007c5eb00aa472c006800f057e0aec30780810026007411d81fb002d004e00985eb2396003400782bf0576183c0408015003b0d5c7459102802b0afc15d8247001a000c02a861b010217ac11d82910702017c00a800500e606441ab40158c364644005820708e645042af4013a3960034216860f006204e43998004801f10b4345400da39610b400a82c10d16183c911800d244a11f400a82b9057a000c02a861b0bd6183c018800f003a1534009801f04760a4c311401f85ca0c24965401d88fa11c4001855f09a619143f1830903750066881800b0391005600c800d244a005432892250fc6183c74580a08033183c91140158bd6472c0069225002a0064216860f2446418c30780812492194c77684890a66113c4174019a0c6183c91187010a490056831860f0102447a007c5270a5604a2006c00d09ee00540018055001e0584009c61b010200a44e780c5000a002c2af400f8102000c02a861b002a003427e91e30c1e020488180c523de1c62006c60f006206ec00180550c36183c00a808103d6004c007800c802701548e5860f0102004c83189cf032e440a00ac0552396183c040856109f6001400a89cf2206065c51140158c1e472c27d8561000a418c009ca230346488a008c29306750036281923f0019003e2669222801b445c27a400b8c1e02044ae4009887e0002003c43d000100160038009001a0e840028169011246e2004c005000e06f4008800f011e01dc05b8023003a02d4003800d000a1f14004800b146a02942b788b301e20b3c3ee80b2801f01dc05b8023003a0e2c05a8007001a00240058ee1009e1cd2004c1f10019) (ReplayFast.packedGroup 3 0x2001c00280030011001e05780008007001c12f800304c1001625e84b90009000e02a85eb0102183c8e58031085a00340079063001604e40018411002202fc0394011801e418c3f185eb00aa000c208860f0016020488f81928007000c02a861b239610b4006860f0062002c09c808101da021424087e30d16004426a9102802311cc3f493488017183c2f580550c36000c8e5842d00261a2c040800d000a4644005800f20c6005c20880150c4e00dc88184550ebe1c1c06386c525ee004411d4015802a157a00bd1912206005c01b844f039200a413b802500a1005e3af870722b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35747 : (runProg 6 (evenMask 217) (s35747,get4 s35747 0) p35747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h24 h36 h46 h47 h60 h64 h76 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u92 := (R u124 (R u84 (R u76 Z1459 76) 84) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s35747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R Z6664 u116 116),(R u1 Z3 1)⟩,⟨(R u80 Z817 80),Z4491,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1753,Z5216,Z1753,Z1753⟩,⟨(R u49 Z2591 49),(R Z5731 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3725,Z7625,(R u65 Z130 65)⟩,⟨Z1101,(R Z4762 u8 8),Z1101,Z1101⟩,⟨Z1969,Z5420,Z1969,Z1969⟩,⟨(R u120 Z2869 120),Z5964,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z299,Z3880,Z299,Z299⟩,⟨Z1328,(R Z4854 u8 8),Z1328,Z1328⟩,⟨(R Z2184 u108 108),Z5514,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3035 124),Z6180,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z525,Z4184,Z525,Z525⟩,⟨(R u93 Z1499 93),Z5110,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R Z5615 u36 36),Z2435,Z2435⟩,⟨Z3318,Z6444,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,Z6798,(R u65 Z26 65)⟩,⟨Z901,(R Z4555 u36 36),Z901,Z901⟩,⟨Z1800,(R Z5237 u36 36),Z1800,Z1800⟩,⟨(R u49 Z2693 49),(R (R Z5761 u36 36) u103 103),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z180,Z3763,Z7844,Z180⟩,⟨(R Z1147 u88 88),(R Z4783 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1999 u47 47),Z5442,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u113 Z2934 113),(R Z6006 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z3996 u8 8),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1359 u92 92),(R (R Z4876 u8 8) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2212 u47 47),(R Z5534 u103 103),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6252 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z547 76),Z4219,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1532 93),Z5131,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2500 49),Z5646,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3351,Z6536,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z61,Z3642,(R Z7008 u64 64),Z61⟩,⟨(R Z958 u20 20),Z4595,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1871,(R Z5260 u103 103),Z1871,Z1871⟩,⟨Z2768,(R Z5795 u103 103),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,(R (R Z4816 u8 8) u36 36),Z1193,Z1193⟩,⟨(R Z2078 u103 103),(R Z5464 u36 36),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2978,Z6046,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4020 u8 8) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1407 u92 92),Z5059,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z5554,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3208,Z6350,Z3208,Z3208⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4336,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1580 93),(R Z5151 u36 36),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),Z5673,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3422,Z6584,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3688,Z7390,(R u1 Z99 1)⟩,⟨(R (R (R (R u84 Z1041 84) u88 88) u92 92) u116 116),Z4691,(R (R (R (R u84 Z1041 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1041 84) u88 88) u92 92) u116 116)⟩,⟨Z1936,Z5283,Z1936,Z1936⟩,⟨Z2802,(R Z5837 u103 103),Z2802,Z2802⟩⟩,⟨⟨Z282,Z3852,Z282,Z282⟩,⟨Z1278,(R Z4836 u8 8),Z1278,Z1278⟩,⟨Z2140,(R Z5486 u103 103),Z2140,Z2140⟩,⟨Z3016,Z6106,Z3016,Z3016⟩⟩,⟨⟨(R u76 Z489 76),Z4135,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1483 29),(R Z5092 u36 36),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),(R Z5590 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3294,Z6396,Z3294,Z3294⟩⟩,⟨⟨Z741,Z4395,Z741,Z741⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5176,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z5709 u36 36) u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3467,(R Z6626 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3555,(R (R Z6671 u64 64) u116 116),(R u1 Z11 1)⟩,⟨(R u80 (R u76 Z822 76) 80),(R Z4516 u36 36),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1759,Z5222,Z1759,Z1759⟩,⟨(R u113 Z2614 113),Z5737,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3732,(R Z7741 u108 108),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u24 Z1108 24),(R Z4769 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1974,Z5424,Z1974,Z1974⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),Z5976,(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z317,Z3884,Z317,Z317⟩,⟨Z1341,(R (R (R Z4860 u8 8) u36 36) u103 103),Z1341,Z1341⟩,⟨Z2189,Z5520,Z2189,Z2189⟩,⟨Z3042,(R Z6208 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z531,Z4195,Z531,Z531⟩,⟨(R u29 Z1503 29),Z5116,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z5623,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3323,(R Z6500 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z6894 u108 108),(R u65 Z34 65)⟩,⟨(R Z907 u20 20),(R Z4563 u36 36),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1815,Z5242,Z1815,Z1815⟩,⟨(R u113 Z2719 113),(R (R Z5767 u36 36) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3769,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u24 Z1152 24),(R Z4802 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2030,Z5447,Z2030,Z2030⟩,⟨Z2952,Z6014,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z381 80),(R Z4004 u8 8),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1368,(R (R Z4882 u8 8) u103 103),Z1368,Z1368⟩,⟨Z2232,Z5540,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6262,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z554,Z4235,Z554,Z554⟩,⟨(R u93 Z1536 93),Z5137,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),(R Z5655 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R Z6548 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R Z7030 u64 64),(R u65 Z65 65)⟩,⟨(R u84 Z968 84),(R Z4623 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u45 Z1885 45),Z5266,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 Z2772 120),Z5801,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z244,Z3818,Z244,Z244⟩,⟨(R Z1198 u88 88),(R Z4820 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2090 45),(R Z5468 u36 36),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2984 124),Z6062,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4028 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1411 u92 92),(R Z5063 u36 36),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),(R Z5564 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6366,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4351,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),(R Z5157 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,(R Z5680 u103 103),Z2522,Z2522⟩,⟨Z3430,Z6596,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3694,Z7523,(R u1 Z103 1)⟩,⟨(R u29 Z1051 29),Z4731,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1945 u46 46),(R Z5290 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2810 u56 56),Z5846,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z286,Z3856,Z286,Z286⟩,⟨(R u93 Z1292 93),(R Z4840 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,Z5493,Z2152,Z2152⟩,⟨(R Z3021 u60 60),Z6130,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u76 Z497 76),Z4145,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1487 93),Z5096,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),(R Z5598 u36 36),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3298 120),Z6410,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z750 u47 47),Z4416,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5182,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R Z5715 u36 36),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,(R Z6634 u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,Z6680,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4527,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,Z5226,Z1763,Z1763⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z5745,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3738,Z7789,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1138,(R Z4773 u8 8),Z1138,Z1138⟩,⟨Z1981,Z5430,Z1981,Z1981⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),Z5992,(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z3980 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1351,(R (R Z4866 u8 8) u36 36),Z1351,Z1351⟩,⟨Z2197,(R Z5524 u103 103),Z2197,Z2197⟩,⟨(R u124 Z3079 124),Z6216,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z537 u12 12),Z4203,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1507 29),Z5120,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2490 49),(R Z5630 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3330,(R Z6514 u92 92),Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z6958 u64 64),(R u1 Z38 1)⟩,⟨(R u84 Z923 84),(R Z4572 u36 36),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1851,Z5249,Z1851,Z1851⟩,⟨Z2743,(R Z5774 u36 36),Z2743,Z2743⟩⟩,⟨⟨Z194,Z3782,Z194,Z194⟩,⟨Z1160,(R Z4806 u8 8),Z1160,Z1160⟩,⟨(R u120 Z2068 120),(R Z5454 u36 36),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2965,Z6022,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4009 u8 8) u36 36),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1380,(R Z4888 u8 8),Z1380,Z1380⟩,⟨(R Z2237 u108 108),(R Z5544 u36 36),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6272 u116 116),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z564,Z4314,Z564,Z564⟩,⟨(R u29 Z1556 29),Z5141,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z5662,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,(R Z6567 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R Z7209 u116 116),(R u65 Z69 65)⟩,⟨Z979,(R Z4643 u103 103),Z979,Z979⟩,⟨(R u109 Z1906 109),(R Z5270 u36 36),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2776 120),Z5810,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z264,Z3824,Z264,Z264⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z4826 u8 8),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2116 109),Z5474,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),(R Z6074 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z465,(R Z4043 u8 8),Z465,Z465⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5067,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2320 109),Z5571,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,(R Z6378 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4369,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1595 93),Z5163,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2526 49),Z5687,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3455,(R Z6608 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R Z7539 u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),(R Z4754 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,Z5297,Z1956,Z1956⟩,⟨(R u120 Z2817 120),Z5862,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨Z1307,(R Z4844 u8 8),Z1307,Z1307⟩,⟨(R Z2159 u46 46),Z5501,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3026 124),(R Z6146 u116 116),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4152 u36 36),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1491 93),Z5102,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z5602,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3302 124),Z6418,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4441,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1733 u36 36),Z5208,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2577 49),Z5719,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3501,(R Z6644 u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6694,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4547,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1787 u36 36),Z5230,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R Z5754 u36 36),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z176 76),Z3758,(R (R (R Z7822 u64 64) u108 108) u116 116),(R u76 Z176 76)⟩,⟨(R Z1143 u88 88),(R Z4777 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1990,(R Z5435 u103 103),Z1990,Z1990⟩,⟨(R u113 Z2921 113),Z6000,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z343,(R Z3991 u8 8),Z343,Z343⟩,⟨(R Z1355 u92 92),(R Z4870 u8 8),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2205,Z5530,Z2205,Z2205⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),(R Z6231 u64 64),(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4212,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1527 93),Z5127,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),Z5637,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3335,(R Z6528 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R (R Z6991 u64 64) u92 92),(R u1 Z42 1)⟩,⟨Z927,(R Z4587 u36 36),Z927,Z927⟩,⟨(R Z1867 u116 116),Z5256,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2757 u56 56),(R Z5782 u36 36),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1186,(R Z4812 u8 8),Z1186,Z1186⟩,⟨(R u120 Z2073 120),Z5458,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2970 u60 60),(R Z6028 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4015 u8 8),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1386,(R Z4896 u8 8),Z1386,Z1386⟩,⟨Z2241,(R Z5550 u36 36),Z2241,Z2241⟩,⟨Z3202,Z6280,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4330 u36 36),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1566 29),Z5147,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),(R Z5666 u36 36),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3385,(R Z6576 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,Z7312,(R u1 Z89 1)⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),Z4667,(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z1925,(R Z5276 u36 36),Z1925,Z1925⟩,⟨Z2780,(R Z5826 u103 103),Z2780,Z2780⟩⟩,⟨⟨Z275,Z3843,Z275,Z275⟩,⟨(R u29 Z1260 29),(R (R Z4830 u8 8) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2133,Z5480,Z2133,Z2133⟩,⟨Z2997,Z6082,Z2997,Z2997⟩⟩,⟨⟨Z478,Z4123,Z478,Z478⟩,⟨(R u29 Z1472 29),Z5088,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),Z5579,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,Z6384,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z712 80),Z4386,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5167 u103 103),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2530 49),Z5700,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,Z6615,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R Z7550 u108 108),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z4758 u8 8) u36 36),Z1095,Z1095⟩,⟨Z1963,Z5306,Z1963,Z1963⟩,⟨Z2828,Z5956,Z2828,Z2828⟩⟩,⟨⟨Z295,Z3876,Z295,Z295⟩,⟨Z1321,(R Z4850 u8 8),Z1321,Z1321⟩,⟨Z2179,Z5510,Z2179,Z2179⟩,⟨(R u124 Z3031 124),Z6156,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z505,Z4167,Z505,Z505⟩,⟨(R u93 Z1495 93),Z5106,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),(R Z5608 u36 36),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3306,Z6430,Z3306,Z3306⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4463,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1749,(R Z5212 u36 36),Z1749,Z1749⟩,⟨(R u49 Z2587 49),(R Z5725 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3517,(R Z6656 u116 116),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R Z6666 u116 116),(R u1 Z6 1)⟩,⟨(R u80 Z819 80),Z4495,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1754,Z5217,Z1754,Z1754⟩,⟨Z2600,Z5732,Z2600,Z2600⟩⟩,⟨⟨Z139,Z3727,(R (R (R Z7717 u64 64) u92 92) u108 108),Z139⟩,⟨Z1102,(R Z4763 u8 8),Z1102,Z1102⟩,⟨Z1971,(R Z5421 u36 36),Z1971,Z1971⟩,⟨(R u120 Z2874 120),Z5966,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨Z1329,(R Z4857 u8 8),Z1329,Z1329⟩,⟨(R Z2185 u108 108),Z5515,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3037,(R Z6192 u92 92),Z3037,Z3037⟩⟩,⟨⟨Z528,Z4187,Z528,Z528⟩,⟨Z1500,Z5113,Z1500,Z1500⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R Z5616 u36 36),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3319,(R Z6447 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,Z6876,(R u65 Z27 65)⟩,⟨(R Z904 u20 20),(R Z4556 u36 36),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1811,Z5238,Z1811,Z1811⟩,⟨(R u49 Z2694 49),(R (R Z5762 u36 36) u103 103),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3764,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1148,(R Z4799 u8 8),Z1148,Z1148⟩,⟨(R Z2001 u47 47),Z5443,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2939 113),(R Z6008 u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z3999 u8 8),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1360,(R (R Z4877 u8 8) u103 103),Z1360,Z1360⟩,⟨(R Z2215 u47 47),Z5535,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6256,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4223 u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1533 93),Z5132,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2501 49),Z5652,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3352,Z6538,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R (R Z7021 u64 64) u108 108),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),Z4615,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1873 45),Z5261,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2769,Z5796,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),(R Z4817 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,(R (R Z5465 u36 36) u103 103),Z2083,Z2083⟩,⟨Z2979,Z6050,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z421 1),(R Z4023 u8 8),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1408 u92 92),Z5060,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),Z5557,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,(R Z6360 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4338 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1581 93),(R Z5152 u36 36),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z5675,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3424,Z6588,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,Z7493,(R u1 Z100 1)⟩,⟨Z1042,Z4703,Z1042,Z1042⟩,⟨Z1937,Z5284,Z1937,Z1937⟩,⟨Z2804,Z5838,Z2804,Z2804⟩⟩,⟨⟨Z283,Z3853,Z283,Z283⟩,⟨(R u93 Z1281 93),(R Z4837 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2146,(R Z5487 u103 103),Z2146,Z2146⟩,⟨Z3017,Z6108,Z3017,Z3017⟩⟩,⟨⟨Z491,Z4136,Z491,Z491⟩,⟨(R u93 Z1484 93),Z5093,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z5591,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6398 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4403,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5177,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),(R Z5710 u36 36),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3488,(R Z6627 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3559,(R (R Z6672 u64 64) u116 116),(R u1 Z12 1)⟩,⟨(R u80 Z827 80),Z4519,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1760,Z5223,Z1760,Z1760⟩,⟨(R u113 Z2615 113),Z5738,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3733,(R (R Z7753 u64 64) u108 108),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u24 Z1111 24),(R Z4770 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1975,Z5425,Z1975,Z1975⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),Z5978,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z318,Z3885,Z318,Z318⟩,⟨Z1342,(R (R Z4861 u8 8) u36 36),Z1342,Z1342⟩,⟨Z2191,Z5521,Z2191,Z2191⟩,⟨Z3043,(R Z6210 u116 116),Z3043,Z3043⟩⟩,⟨⟨(R Z533 u12 12),Z4196,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1504 29),(R Z5117 u36 36),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2470 80),(R Z5625 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3325,(R (R Z6508 u92 92) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z6896,Z35⟩,⟨(R u84 Z920 84),(R Z4564 u36 36),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1817 u103 103),Z5245,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,(R Z5769 u36 36),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z185 76),Z3771,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u24 Z1154 24),(R (R Z4803 u8 8) u36 36),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2032,Z5449,Z2032,Z2032⟩,⟨Z2953,Z6016,Z2953,Z2953⟩⟩,⟨⟨Z383,(R Z4005 u8 8),Z383,Z383⟩,⟨Z1369,(R Z4883 u8 8),Z1369,Z1369⟩,⟨Z2233,Z5541,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6264,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z555,Z4247,Z555,Z555⟩,⟨Z1553,(R Z5138 u36 36),Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z5656,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,Z6550,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,Z7082,(R u65 Z66 65)⟩,⟨(R u84 Z969 84),(R Z4627 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u45 Z1886 45),Z5267,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2773 120),Z5802,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z247,Z3820,Z247,Z247⟩,⟨(R Z1199 u88 88),(R Z4821 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2107,(R Z5471 u36 36),Z2107,Z2107⟩,⟨(R u124 Z2985 124),Z6066,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4031 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,Z5064,Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z5566,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6368,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4352,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z5158,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),(R Z5681 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,(R Z6599 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,Z7531,(R u1 Z104 1)⟩,⟨Z1065,Z4732,Z1065,Z1065⟩,⟨(R Z1946 u46 46),(R Z5291 u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2811 u56 56),Z5852,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z288,Z3857,Z288,Z288⟩,⟨(R u93 Z1293 93),(R (R Z4841 u8 8) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z5494,Z2156,Z2156⟩,⟨(R Z3022 u60 60),Z6134,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u76 Z498 76),Z4147,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1488 93),Z5097,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z5599,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u120 Z3299 120),Z6412,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 Z755 80),Z4427,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1712,Z5185,Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R Z5716 u36 36),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3496,(R Z6636 u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z6682,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4531,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R Z5227 u103 103),Z1765,Z1765⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5746,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z172 76),Z3739,(R Z7793 u64 64),(R u76 Z172 76)⟩,⟨Z1139,(R (R Z4774 u8 8) u36 36),Z1139,Z1139⟩,⟨Z1983,Z5432,Z1983,Z1983⟩,⟨(R u49 Z2895 49),Z5994,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z329,(R Z3983 u8 8),Z329,Z329⟩,⟨Z1352,(R (R Z4867 u8 8) u36 36),Z1352,Z1352⟩,⟨Z2198,Z5525,Z2198,Z2198⟩,⟨(R u124 (R (R Z3099 u108 108) u116 116) 124),Z6218,(R u124 (R (R Z3099 u108 108) u116 116) 124),(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩⟩,⟨⟨(R u76 Z539 76),Z4207,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1508 29),Z5122,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),(R Z5631 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3331,(R Z6516 u92 92),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z6962,(R u1 Z39 1)⟩,⟨(R u84 Z924 84),(R Z4581 u36 36),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1857,(R Z5250 u103 103),Z1857,Z1857⟩,⟨Z2751,(R Z5777 u36 36),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z195 1),Z3783,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1164,(R Z4807 u8 8),Z1164,Z1164⟩,⟨Z2069,Z5455,Z2069,Z2069⟩,⟨Z2966,Z6024,Z2966,Z2966⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4010 u8 8) u36 36),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1381,(R Z4889 u8 8),Z1381,Z1381⟩,⟨(R Z2238 u108 108),(R Z5545 u36 36),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3180 u64 64),Z6274,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4316,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1557 29),Z5142,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),(R Z5663 u36 36),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,(R Z6568 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z7249,(R u65 Z70 65)⟩,⟨Z980,(R Z4647 u103 103),Z980,Z980⟩,⟨(R u109 Z1917 109),(R Z5271 u36 36),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,Z5816,Z2777,Z2777⟩⟩,⟨⟨Z265,Z3825,Z265,Z265⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R Z4827 u8 8),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2121 109),Z5475,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2989,(R Z6076 u108 108),Z2989,Z2989⟩⟩,⟨⟨Z466,(R Z4044 u8 8),Z466,Z466⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5068,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z5572,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3259,(R Z6380 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4377,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1604,Z5164,Z1604,Z1604⟩,⟨(R u49 Z2527 49),Z5691,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3456,Z6610,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R Z7540 u116 116),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),(R Z4755 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,Z5298,Z1957,Z1957⟩,⟨(R u120 Z2818 120),Z5868,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z292,Z3873,Z292,Z292⟩,⟨Z1310,(R Z4847 u8 8),Z1310,Z1310⟩,⟨(R Z2161 u46 46),Z5502,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3028 124),(R Z6148 u116 116),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z502,Z4155,Z502,Z502⟩,⟨(R u93 Z1492 93),Z5103,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2381,Z5603,Z2381,Z2381⟩,⟨(R u124 Z3303 124),(R Z6424 u108 108),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4443,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1734 u36 36),Z5209,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2578 49),Z5720,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3503,(R (R Z6651 u64 64) u108 108),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3581,(R Z6707 u64 64),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4548,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u36 36),Z5233,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R Z5756 u36 36),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u84 Z177 84),Z3759,(R Z7825 u108 108),(R u84 Z177 84)⟩,⟨(R Z1144 u88 88),(R Z4778 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1993,Z5436,Z1993,Z1993⟩,⟨(R u113 Z2927 113),(R Z6002 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z347,(R Z3992 u8 8),Z347,Z347⟩,⟨(R Z1356 u92 92),(R Z4871 u8 8),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2209,Z5531,Z2209,Z2209⟩,⟨(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124),(R Z6232 u64 64),(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124),(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4215 u36 36),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1528 93),(R Z5128 u36 36),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),Z5638,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3337,(R (R Z6531 u64 64) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,Z6996,(R u1 Z43 1)⟩,⟨Z934,(R Z4588 u36 36),Z934,Z934⟩,⟨(R (R Z1868 u108 108) u116 116),Z5257,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 Z2762 120),(R Z5788 u36 36),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3797,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1187,(R Z4813 u8 8),Z1187,Z1187⟩,⟨Z2074,Z5459,Z2074,Z2074⟩,⟨(R u124 Z2973 124),Z6030,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z406,(R Z4016 u8 8),Z406,Z406⟩,⟨Z1400,(R Z4897 u8 8),Z1400,Z1400⟩,⟨Z2243,(R Z5551 u103 103),Z2243,Z2243⟩,⟨Z3205,Z6284,Z3205,Z3205⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4331 u36 36),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1567 29),(R Z5148 u36 36),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),(R Z5667 u36 36),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3390,(R Z6578 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R Z7313 u108 108),(R u1 Z90 1)⟩,⟨(R (R (R (R u84 Z1037 84) u88 88) u92 92) u116 116),Z4671,(R (R (R (R u84 Z1037 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1037 84) u88 88) u92 92) u116 116)⟩,⟨Z1927,(R Z5277 u103 103),Z1927,Z1927⟩,⟨Z2785,(R Z5827 u103 103),Z2785,Z2785⟩⟩,⟨⟨Z276,Z3845,Z276,Z276⟩,⟨(R u29 Z1261 29),(R Z4831 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,(R Z5481 u103 103),Z2136,Z2136⟩,⟨Z2999,Z6086,Z2999,Z2999⟩⟩,⟨⟨(R Z483 u12 12),Z4124,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1475 29),Z5089,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z5580,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3291 124),Z6386,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z715,Z4388,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5170 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z5701,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3463,Z6618,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R (R Z7551 u64 64) u108 108),(R u65 Z127 65)⟩,⟨(R u24 Z1096 24),(R Z4759 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1966,Z5312,Z1966,Z1966⟩,⟨Z2831,Z5958,Z2831,Z2831⟩⟩,⟨⟨Z296,Z3877,Z296,Z296⟩,⟨Z1322,(R (R Z4851 u8 8) u103 103),Z1322,Z1322⟩,⟨Z2180,(R Z5511 u36 36),Z2180,Z2180⟩,⟨(R u124 Z3032 124),(R Z6166 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z510,Z4171,Z510,Z510⟩,⟨(R u93 Z1496 93),(R Z5107 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),(R (R Z5609 u36 36) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6434,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4467,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1750,Z5213,Z1750,Z1750⟩,⟨(R u49 Z2588 49),(R Z5726 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3519,(R Z6658 u116 116),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R Z6668 u116 116),(R u1 Z7 1)⟩,⟨(R u80 (R u76 Z820 76) 80),Z4507,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1755,Z5220,Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z5733,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z141,Z3729,(R Z7725 u92 92),Z141⟩,⟨Z1105,(R Z4766 u8 8),Z1105,Z1105⟩,⟨Z1972,Z5422,Z1972,Z1972⟩,⟨(R u120 Z2880 120),Z5968,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z314,Z3882,Z314,Z314⟩,⟨Z1330,(R Z4858 u8 8),Z1330,Z1330⟩,⟨(R Z2186 u108 108),Z5516,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3038,Z6196,Z3038,Z3038⟩⟩,⟨⟨Z529,Z4188,Z529,Z529⟩,⟨(R u29 Z1501 29),Z5114,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z5618,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3320,(R Z6448 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z6885,(R u65 Z28 65)⟩,⟨(R Z905 u20 20),(R (R Z4558 u36 36) u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1813 u103 103),(R Z5239 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z5763 u36 36) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3765,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 Z1149 24),(R Z4800 u8 8),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2002 u47 47),(R Z5444 u36 36),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2942,Z6010,Z2942,Z2942⟩⟩,⟨⟨(R Z352 u103 103),(R Z4000 u8 8),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1363,(R (R Z4878 u8 8) u103 103),Z1363,Z1363⟩,⟨Z2229,Z5536,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6257,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z550,Z4227,Z550,Z550⟩,⟨(R u93 Z1534 93),Z5133,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2502 49),(R Z5653 u36 36),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3353,(R Z6544 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R (R Z7026 u64 64) u116 116),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),Z4619,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1879 45),Z5262,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2770,Z5797,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R (R Z4818 u8 8) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5466 u36 36),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,(R Z6058 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),(R Z4024 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),Z5061,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),Z5558,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,Z6362,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4340 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1583 93),(R Z5155 u36 36),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),Z5678,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3427,Z6592,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3690,(R Z7514 u92 92),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4707,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,(R Z5285 u103 103),Z1940,Z1940⟩,⟨Z2805,Z5842,Z2805,Z2805⟩⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,⟨(R u93 Z1286 93),(R Z4838 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z5489,Z2150,Z2150⟩,⟨Z3018,Z6114,Z3018,Z3018⟩⟩,⟨⟨Z495,Z4143,Z495,Z495⟩,⟨(R u93 Z1485 93),(R Z5094 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),Z5593,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3296 124),(R Z6400 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4413,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5178,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R Z5711 u36 36),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,(R (R Z6630 u108 108) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,Z6674,(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4523 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z5224,Z1761,Z1761⟩,⟨(R u113 Z2616 113),Z5741,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3735,Z7761,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1114,(R Z4771 u8 8),Z1114,Z1114⟩,⟨Z1976,Z5426,Z1976,Z1976⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z5988 u92 92),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z320,Z3886,Z320,Z320⟩,⟨Z1343,(R (R Z4862 u8 8) u36 36),Z1343,Z1343⟩,⟨Z2192,(R Z5522 u36 36),Z2192,Z2192⟩,⟨Z3044,(R Z6212 u116 116),Z3044,Z3044⟩⟩,⟨⟨(R Z535 u12 12),Z4197,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1505 29),Z5118,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2481 80),(R Z5626 u103 103),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3327,(R (R Z6510 u92 92) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,Z6908,(R u1 Z36 1)⟩,⟨(R u84 Z921 84),(R Z4566 u36 36),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1845,Z5246,Z1845,Z1845⟩,⟨Z2734,(R Z5772 u36 36),Z2734,Z2734⟩⟩,⟨⟨(R u84 Z186 84),Z3773,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u24 Z1155 24),(R Z4804 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z5452,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨Z2963,Z6018,Z2963,Z2963⟩⟩,⟨⟨(R u80 Z384 80),(R Z4007 u8 8),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1370,(R Z4884 u8 8),Z1370,Z1370⟩,⟨Z2235,(R Z5542 u36 36),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6268 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z557,Z4248,Z557,Z557⟩,⟨(R u29 Z1554 29),Z5139,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z5658,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3361,Z6554,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,Z7165,(R u65 Z67 65)⟩,⟨(R u84 Z970 84),(R Z4631 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1894,(R Z5268 u36 36),Z1894,Z1894⟩,⟨(R u120 Z2774 120),Z5805,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z255,Z3822,Z255,Z255⟩,⟨Z1200,(R Z4824 u8 8),Z1200,Z1200⟩,⟨(R u109 Z2110 109),(R Z5472 u36 36),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),Z6068,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z455,(R Z4032 u8 8),Z455,Z455⟩,⟨Z1414,(R Z5065 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z5567,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3237 u47 47),(R Z6374 u108 108),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z671,Z4364,Z671,Z671⟩,⟨(R u93 Z1593 93),Z5159,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R Z5682 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z6600 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z113,Z3704,(R Z7532 u108 108),Z113⟩,⟨(R u93 Z1070 93),(R Z4751 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1948 u46 46),Z5292,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2812 u56 56),Z5855,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,⟨(R u93 Z1299 93),(R Z4842 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2157 u46 46),Z5497,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3023 u60 60),Z6138,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4148,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1489 93),Z5100,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z5600 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3300,Z6414,Z3300,Z3300⟩⟩,⟨⟨(R u80 Z759 80),(R Z4429 u36 36),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1729,Z5186,Z1729,Z1729⟩,⟨Z2575,(R Z5717 u103 103),Z2575,Z2575⟩,⟨Z3498,(R Z6638 u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z6686 u64 64),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4535,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,Z5228,Z1784,Z1784⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z5752,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z174,Z3741,(R (R Z7797 u108 108) u116 116),Z174⟩,⟨Z1140,(R Z4775 u8 8),Z1140,Z1140⟩,⟨Z1984,(R Z5433 u36 36),Z1984,Z1984⟩,⟨(R u49 Z2902 49),Z5996,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z332,(R Z3984 u8 8),Z332,Z332⟩,⟨Z1353,(R (R Z4868 u8 8) u103 103),Z1353,Z1353⟩,⟨Z2199,Z5526,Z2199,Z2199⟩,⟨(R u124 (R (R Z3100 u92 92) u116 116) 124),Z6224,(R u124 (R (R Z3100 u92 92) u116 116) 124),(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩⟩,⟨⟨(R u76 Z541 76),Z4208,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1509 29),Z5125,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),Z5633,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3332,(R Z6520 u92 92),Z3332,Z3332⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z6966,(R u1 Z40 1)⟩,⟨(R u84 Z925 84),(R Z4583 u36 36),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5251,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2752,(R Z5778 u36 36),Z2752,Z2752⟩⟩,⟨⟨(R u1 Z200 1),Z3792,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1165,(R Z4808 u8 8),Z1165,Z1165⟩,⟨(R u120 Z2070 120),(R Z5456 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2967 u60 60),(R Z6026 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4011 u8 8) u36 36),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1382,(R Z4892 u8 8),Z1382,Z1382⟩,⟨(R Z2239 u108 108),(R Z5546 u36 36),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6276,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4325,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1564 29),Z5143,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),(R (R Z5664 u36 36) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3378,Z6570,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,Z7285,(R u65 Z71 65)⟩,⟨Z988,Z4651,Z988,Z988⟩,⟨(R Z1920 u103 103),(R Z5272 u36 36),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,(R Z5821 u103 103),Z2778,Z2778⟩⟩,⟨⟨Z267,Z3830,Z267,Z267⟩,⟨Z1254,(R (R Z4828 u8 8) u36 36),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z5476,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,(R Z6078 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z476,(R Z4047 u8 8),Z476,Z476⟩,⟨(R u29 Z1468 29),Z5071,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z5575,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,Z6382,Z3260,Z3260⟩⟩,⟨⟨(R Z696 u46 46),(R Z4381 u36 36),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1606,(R Z5165 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z5692,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3458,Z6611,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,Z7543,(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),(R Z4756 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,Z5301,Z1960,Z1960⟩,⟨(R u120 Z2820 120),Z5935,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z293,Z3874,Z293,Z293⟩,⟨Z1311,(R Z4848 u8 8),Z1311,Z1311⟩,⟨Z2170,Z5508,Z2170,Z2170⟩,⟨(R u124 Z3029 124),Z6150,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z503,(R Z4159 u103 103),Z503,Z503⟩,⟨(R u93 Z1493 93),Z5104,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z5606,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u120 Z3304 120),(R Z6426 u116 116),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4447,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1735 u36 36),Z5210,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2579 49),Z5723,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3505,(R (R Z6652 u64 64) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,(R Z6711 u64 64),(R u65 Z24 65)⟩,⟨Z883,Z4551,Z883,Z883⟩,⟨(R Z1789 u36 36),Z5234,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2682 49),(R Z5759 u36 36),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3761,(R (R Z7826 u64 64) u108 108),(R u76 Z178 76)⟩,⟨(R Z1145 u88 88),(R Z4779 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,Z5438,Z1996,Z1996⟩,⟨(R u113 Z2928 113),(R Z6003 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z3994 u8 8),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1357 u92 92),(R Z4874 u8 8),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2210 u47 47),(R Z5532 u36 36),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124),Z6240,(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124),(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4216 u36 36),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1530 93),Z5129,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2498 49),Z5641,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3339,(R (R Z6532 u64 64) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R Z7000 u64 64),(R u1 Z44 1)⟩,⟨Z936,(R Z4590 u103 103),Z936,Z936⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5258 u36 36),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 Z2763 120),(R Z5791 u103 103),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3799,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1191,(R Z4814 u8 8),Z1191,Z1191⟩,⟨(R u120 Z2075 120),Z5462,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 Z2975 124),Z6034,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4017 u8 8) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R Z4903 u8 8),Z1403,Z1403⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z5552,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨Z3206,Z6288,Z3206,Z3206⟩⟩,⟨⟨Z618,(R Z4332 u36 36),Z618,Z618⟩,⟨(R u29 Z1568 29),(R (R Z5149 u36 36) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),(R Z5670 u36 36),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3413,(R Z6580 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,Z7318,(R u1 Z91 1)⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),Z4675,(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨Z1928,Z5278,Z1928,Z1928⟩,⟨Z2787,(R Z5830 u103 103),Z2787,Z2787⟩⟩,⟨⟨Z277,Z3849,Z277,Z277⟩,⟨(R u29 Z1266 29),(R Z4832 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2138,(R Z5482 u103 103),Z2138,Z2138⟩,⟨Z3011,(R Z6098 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u76 Z486 76),Z4132,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1476 29),Z5090,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z5586,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u120 Z3292 120),Z6388,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z722,(R Z4390 u103 103),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5171 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z5707,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3464,Z6622,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,Z7559,(R u65 Z128 65)⟩,⟨(R u24 Z1098 24),(R (R Z4760 u8 8) u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1967,Z5418,Z1967,Z1967⟩,⟨(R Z2839 u103 103),Z5960,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z297,Z3878,Z297,Z297⟩,⟨Z1323,(R Z4852 u8 8),Z1323,Z1323⟩,⟨Z2182,Z5512,Z2182,Z2182⟩,⟨(R u124 Z3033 124),Z6170,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z512,Z4172,Z512,Z512⟩,⟨(R u93 Z1497 93),Z5108,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),(R Z5611 u36 36),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6440,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4476 u36 36),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1751,(R Z5214 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2589 49),(R Z5727 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3521,(R Z6660 u116 116),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R (R Z6670 u64 64) u116 116),(R u1 Z9 1)⟩,⟨(R u80 (R u76 Z821 76) 80),Z4512,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1756,Z5221,Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z5736,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3730,(R Z7740 u64 64),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1107 24),(R Z4767 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1973,(R Z5423 u103 103),Z1973,Z1973⟩,⟨(R u120 (R Z2887 u116 116) 120),Z5974,(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z315,Z3883,Z315,Z315⟩,⟨Z1332,(R (R Z4859 u8 8) u36 36),Z1332,Z1332⟩,⟨(R Z2188 u108 108),Z5519,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3041,Z6200,Z3041,Z3041⟩⟩,⟨⟨Z530,Z4194,Z530,Z530⟩,⟨(R u29 Z1502 29),Z5115,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z5620,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3321,(R Z6496 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z6892,(R u65 Z30 65)⟩,⟨(R Z906 u20 20),(R (R Z4560 u36 36) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1814 u103 103),Z5240,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z5766 u36 36) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3767,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u24 Z1151 24),(R Z4801 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2003 u47 47),(R Z5446 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2946,Z6012,Z2946,Z2946⟩⟩,⟨⟨Z380,(R Z4003 u8 8),Z380,Z380⟩,⟨Z1364,(R (R Z4881 u8 8) u103 103),Z1364,Z1364⟩,⟨Z2230,Z5537,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6260,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z551,Z4231,Z551,Z551⟩,⟨(R u93 Z1535 93),Z5136,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2504 49),Z5654,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3355,(R Z6546 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,Z7029,(R u65 Z64 65)⟩,⟨(R u84 Z967 84),(R Z4621 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u45 Z1880 45),Z5263,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2771 120),Z5800,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1197 u88 88),(R Z4819 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2089 45),(R Z5467 u36 36),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z2983 124),(R Z6059 u92 92),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4027 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1410 u92 92),Z5062,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),(R Z5559 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6364,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4341,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5156 u36 36),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z5679,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3428,Z6595,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3691,(R (R Z7521 u64 64) u92 92),(R u1 Z102 1)⟩,⟨(R u29 Z1050 29),Z4729,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1943,(R Z5287 u103 103),Z1943,Z1943⟩,⟨Z2807,Z5845,Z2807,Z2807⟩⟩,⟨⟨Z285,Z3855,Z285,Z285⟩,⟨(R u93 Z1287 93),(R (R Z4839 u8 8) u36 36),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z5492,Z2151,Z2151⟩,⟨(R Z3020 u60 60),Z6118,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z496 76),Z4144,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1486 93),Z5095,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z5596,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3297 124),(R Z6408 u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4415,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5181,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R Z5712 u36 36),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,(R (R Z6632 u108 108) u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z6678,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4525,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,(R Z5225 u36 36),Z1762,Z1762⟩,⟨(R u113 Z2617 113),Z5742,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3737,(R Z7769 u108 108),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨Z1120,(R Z4772 u8 8),Z1120,Z1120⟩,⟨Z1980,Z5429,Z1980,Z1980⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),Z5990,(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z321 u8 8),(R Z3979 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1350,(R (R Z4863 u8 8) u36 36),Z1350,Z1350⟩,⟨Z2193,Z5523,Z2193,Z2193⟩,⟨Z3051,Z6214,Z3051,Z3051⟩⟩,⟨⟨(R Z536 u12 12),Z4199,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1506 29),(R Z5119 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2482 u108 108),(R Z5627 u103 103),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3328,(R (R Z6512 u92 92) u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z6954,(R u1 Z37 1)⟩,⟨(R u84 Z922 84),(R Z4568 u36 36),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1848,(R Z5248 u36 36),Z1848,Z1848⟩,⟨Z2742,(R Z5773 u36 36),Z2742,Z2742⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3774,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u24 Z1158 24),(R (R Z4805 u8 8) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2067,Z5453,Z2067,Z2067⟩,⟨Z2964,Z6020,Z2964,Z2964⟩⟩,⟨⟨Z386,(R Z4008 u8 8),Z386,Z386⟩,⟨Z1376,(R Z4887 u8 8),Z1376,Z1376⟩,⟨(R Z2236 u108 108),(R (R Z5543 u36 36) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3158,(R Z6270 u116 116),Z3158,Z3158⟩⟩,⟨⟨Z558,Z4251,Z558,Z558⟩,⟨(R u29 Z1555 29),(R Z5140 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z5661,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3372,(R Z6566 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,Z7207,(R u65 Z68 65)⟩,⟨(R u84 Z971 84),(R Z4641 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1905 109),(R (R Z5269 u36 36) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2775 120),Z5809,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z256,Z3823,Z256,Z256⟩,⟨(R u24 Z1203 24),(R Z4825 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2115 109),(R Z5473 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),Z6070,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z459,(R Z4041 u8 8),Z459,Z459⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5066,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2319 109),Z5570,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3242,(R Z6376 u108 108),Z3242,Z3242⟩⟩,⟨⟨Z688,Z4367,Z688,Z688⟩,⟨(R u93 Z1594 93),Z5160,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),(R Z5686 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3454,(R Z6606 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,Z7537,(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R Z4753 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1949 u46 46),Z5296,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2815 120),Z5856,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨Z1304,(R Z4843 u8 8),Z1304,Z1304⟩,⟨(R Z2158 u46 46),Z5498,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3024 u60 60),(R Z6142 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4151 u36 36),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1490 93),Z5101,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z5601,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z6416,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z776,(R Z4432 u36 36),Z776,Z776⟩,⟨Z1730,Z5192,Z1730,Z1730⟩,⟨(R u49 Z2576 49),Z5718,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3500,(R Z6643 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z6688 u64 64),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4545,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1786 u36 36),Z5229,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R Z5753 u36 36) u103 103),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3756,(R (R Z7802 u64 64) u108 108),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1142 u88 88),(R (R Z4776 u8 8) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1987,Z5434,Z1987,Z1987⟩,⟨(R u49 Z2907 49),Z5998,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z340,(R Z3990 u8 8),Z340,Z340⟩,⟨(R Z1354 u92 92),(R Z4869 u8 8),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2204,Z5527,Z2204,Z2204⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6228,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u76 Z542 76),Z4211,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1510 29),Z5126,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2495 49),Z5636,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3333,(R Z6524 u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z6970 u64 64),(R u1 Z41 1)⟩,⟨Z926,(R Z4584 u36 36),Z926,Z926⟩,⟨(R Z1866 u108 108),Z5253,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2754,(R Z5781 u36 36),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,(R Z4811 u8 8),Z1167,Z1167⟩,⟨(R u120 Z2072 120),Z5457,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2968 u60 60),(R Z6027 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4012 u8 8) u36 36),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1383,(R Z4893 u8 8),Z1383,Z1383⟩,⟨(R Z2240 u108 108),(R Z5549 u36 36),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6278,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4328,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1565 29),Z5146,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),(R Z5665 u36 36),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3382,Z6572,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3677,Z7311,Z88⟩,⟨(R u84 Z1018 84),Z4655,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1924,(R Z5275 u36 36),Z1924,Z1924⟩,⟨Z2779,(R Z5823 u103 103),Z2779,Z2779⟩⟩,⟨⟨(R Z270 u8 8),Z3842,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1255 29),(R Z4829 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z5479,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2991,(R Z6080 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z477,(R Z4048 u8 8),Z477,Z477⟩,⟨(R u29 Z1471 29),Z5072,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2323 109),Z5576,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,Z6383,Z3261,Z3261⟩⟩,⟨⟨(R u80 Z708 80),(R Z4384 u36 36),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5166 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z5696,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,Z6614,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,Z7544,(R u65 Z125 65)⟩,⟨(R u93 Z1088 93),(R Z4757 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1962,Z5305,Z1962,Z1962⟩,⟨(R u120 Z2822 120),Z5954,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z294,Z3875,Z294,Z294⟩,⟨Z1317,(R (R Z4849 u8 8) u36 36),Z1317,Z1317⟩,⟨Z2171,Z5509,Z2171,Z2171⟩,⟨(R u124 Z3030 124),Z6154,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z504,Z4163,Z504,Z504⟩,⟨(R u93 Z1494 93),(R Z5105 u36 36),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),Z5607,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u120 Z3305 120),(R Z6428 u116 116),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4451,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1736 u36 36),Z5211,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2586 49),Z5724,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3506,(R Z6654 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,(R Z6730 u64 64),(R u65 Z25 65)⟩,⟨Z900,(R Z4553 u36 36),Z900,Z900⟩,⟨Z1799,Z5235,Z1799,Z1799⟩,⟨(R u49 Z2687 49),(R Z5760 u36 36),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3762,(R Z7835 u116 116),(R u84 Z179 84)⟩,⟨Z1146,(R Z4782 u8 8),Z1146,Z1146⟩,⟨(R Z1998 u47 47),Z5441,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u113 Z2933 113),(R Z6004 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z3995 u8 8),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1358,(R Z4875 u8 8),Z1358,Z1358⟩,⟨(R Z2211 u47 47),Z5533,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6244,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z546 76),Z4217,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1531 93),(R Z5130 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2499 49),Z5645,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3342,Z6534,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z7004,(R u1 Z45 1)⟩,⟨(R Z957 u20 20),(R Z4592 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5259,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 Z2764 120),(R Z5794 u103 103),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z218,Z3800,Z218,Z218⟩,⟨Z1192,(R Z4815 u8 8),Z1192,Z1192⟩,⟨(R u120 Z2076 120),Z5463,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z2976 124),Z6038,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4019 u8 8) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,Z5058,Z1406,Z1406⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),Z5553,(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,⟨Z3207,(R Z6292 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4334,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1569 29),(R Z5150 u36 36),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2516 113),(R Z5671 u36 36),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,Z6582,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R (R Z7382 u64 64) u108 108),(R u1 Z92 1)⟩,⟨(R (R (R (R u84 Z1040 84) u88 88) u92 92) u116 116),Z4687,(R (R (R (R u84 Z1040 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1040 84) u88 88) u92 92) u116 116)⟩,⟨Z1931,Z5280,Z1931,Z1931⟩,⟨Z2801,(R Z5831 u103 103),Z2801,Z2801⟩⟩,⟨⟨Z281,Z3850,Z281,Z281⟩,⟨(R u29 Z1267 29),(R Z4833 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2139,(R Z5483 u103 103),Z2139,Z2139⟩,⟨Z3012,(R Z6099 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z488 76),Z4134,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1477 29),Z5091,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R Z5588 u36 36),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3293,Z6392,Z3293,Z3293⟩⟩,⟨⟨Z724,(R Z4392 u103 103),Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5173,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2548,(R Z5708 u36 36),Z2548,Z2548⟩,⟨Z3465,(R Z6625 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R (R Z7617 u64 64) u108 108),(R u65 Z129 65)⟩,⟨(R u24 Z1099 24),(R Z4761 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1968,Z5419,Z1968,Z1968⟩,⟨(R u120 Z2868 120),Z5962,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z298,Z3879,Z298,Z298⟩,⟨Z1327,(R Z4853 u8 8),Z1327,Z1327⟩,⟨(R Z2183 u108 108),(R Z5513 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3034 124),Z6178,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z524,Z4183,Z524,Z524⟩,⟨(R u93 Z1498 93),Z5109,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2433 u103 103),(R Z5612 u36 36),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3317,Z6442,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4487,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1752,Z5215,Z1752,Z1752⟩,⟨(R u49 Z2590 49),(R Z5730 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3531,(R Z6662 u116 116),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35747 ok35747)
