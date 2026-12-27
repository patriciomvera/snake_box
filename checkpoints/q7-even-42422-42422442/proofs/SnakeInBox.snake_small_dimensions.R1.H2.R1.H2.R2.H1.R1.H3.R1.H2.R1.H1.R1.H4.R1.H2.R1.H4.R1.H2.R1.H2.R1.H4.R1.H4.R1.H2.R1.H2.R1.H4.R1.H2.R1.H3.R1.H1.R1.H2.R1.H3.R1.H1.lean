import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s34484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 98966650126366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 123158187999296) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 78074452492296) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004103) (lf 864785690750451747) (lf 13490004103) (lf 13490004103)) (node (lf 7315234853) (lf 7084360464600666636328) (lf 7315234853) (lf 7315234853)) (node (lf 53331750363153) (lf 1130485978969063432) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528440148023) (lf 114359276273686) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11745222791) (lf 17046683683) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 7527136367765052981292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728715) (lf 1130493676355878932) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 17181818990) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14429642887) (lf 7379562399781945344016) (lf 14429642887) (lf 14429642887)) (node (lf 499757) (lf 864790092823658548) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 138002668585016) (lf 7315726437) (lf 7315726437)) (lf 3309863))) (node (node (node (lf 729663413244969092) (lf 3162487) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8486322024707362447522) (lf 900806795214782494) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772262603) (lf 123158724870216) (lf 15772262603) (lf 15772262603)) (node (lf 130307833036972) (lf 8560226073697495678984) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 13624254603) (lf 95668451377198) (lf 13624254603) (lf 13624254603)) (node (lf 7449468967) (lf 105564391079976) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421719) (lf 9003056033251550101540) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9731956877) (lf 6346436645261274316816) (lf 9731956877) (lf 9731956877)) (node (lf 65424633258007) (lf 963864886579478572) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101305045) (lf 936833944711200790) (lf 15101305045) (lf 15101305045)) (lf 3260675)) (node (node (lf 1269907) (lf 9371864802941729341456) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 12080611380) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 1130531062973005892) (lf 15906676901) (lf 15906676901)) (lf 3359035))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 9371954882630858309662) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082829) (lf 1144026463994871884) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577896691) (lf 1153011673955860492) (lf 16577896691) (lf 16577896691))) (node (node (lf 112709673787531) (lf 12214255651) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154485289) (lf 123156577386536) (lf 3154485289) (lf 3154485289)) (node (lf 990909030104334484) (lf 936833944040112140) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693419988264583272) (lf 140750642249784) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161207443) (lf 8264916043329066860560) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 819750798014988334) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038111) (lf 1044925283906158628) (lf 14967038111) (lf 14967038111)) (lf 3244301)) (node (node (lf 1302673) (lf 6420223629252828135454) (lf 1302673) (lf 1302673)) (node (lf 46734412161093) (lf 8265096208204882935862) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 1098992668690514000) (lf 16577847527) (lf 16577847527)) (lf 3244363))) (node (node (node (lf 1122439) (lf 9664225296) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 9150359772062875484200) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 139652339056726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905641320661) (lf 9529917454) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 25840603750411) (lf 1117004865827602499) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282405043) (lf 7379508371979579588652) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 137998239203342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366077) (lf 17181474884) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 954862087049461892) (lf 7084360451406527102992) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564827) (lf 117659421818926) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 11141341222) (lf 843877) (lf 843877)) (lf 3522845)) (node (node (lf 1351717) (lf 94568603549726) (lf 1351717) (lf 1351717)) (node (lf 1026937276964864197) (lf 109964048269376) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 136904835915945) (lf 1130534363923857512) (lf 136904835915945) (lf 136904835915945)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3244397) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553314) (lf 8264961087021922041886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15638012101) (lf 136352327729216) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 8560027915313891016712) (lf 1941613) (lf 1941613))) (node (node (lf 11342520453) (lf 11544059948) (lf 11342520453) (lf 11342520453)) (node (lf 130303739125925) (lf 810740300225347624) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206733) (lf 1130494775062216712) (lf 15101206733) (lf 15101206733)) (node (lf 69826975162423) (lf 1153052356557783062) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 9346855575561) (lf 139646433460291) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517749035156) (lf 9150449846254446313516) (lf 99517749035156) (lf 99517749035156)) (node (lf 1663131) (lf 882790749048438804) (lf 1663131) (lf 1663131)) (node (lf 141304358772929) (lf 1153055660595642472) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 118209782145171) (lf 105562780467216) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 9150485879449511854132) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 138004279394360) (lf 7852630117) (lf 7852630117)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 918821193724297246) (lf 1384489) (lf 1384489)) (node (lf 15772246155) (lf 1144024264971616328) (lf 15772246155) (lf 15772246155)) (node (lf 69826438291503) (lf 17180983304) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 1008905279020367907) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 7822320299542938452008) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771796639890) (lf 140754333794312) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310323383) (lf 1044926379994841126) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14026940559) (lf 7379454313390888255504) (lf 14026940559) (lf 14026940559)) (node (lf 135801968418983) (lf 136350985551916) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 1071941933532561430) (lf 1826911) (lf 1826911)) (lf 3449251)) (node (node (lf 156136825651220) (lf 9371900831738748370960) (lf 156136825651220) (lf 156136825651220)) (node (lf 17114325175) (lf 7527136373262611120182) (lf 17114325175) (lf 17114325175)) (node (lf 9003074085041038983332) (lf 1098986071620747332) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 756694357259911184) (lf 13221666949) (lf 13221666949)) (node (lf 7046766601) (lf 1116979577328959518) (lf 7046766601) (lf 7046766601)) (node (lf 114912724033677) (lf 1008922873085821012) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880243) (lf 9395699724) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552868493) (lf 100066497888310) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154452497) (lf 136350717116456) (lf 3154452497) (lf 3154452497)) (node (lf 1098999269653250196) (lf 1044920335097200652) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956300009) (lf 15570108472) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5704425491) (lf 9371720687753653223440) (lf 5704425491) (lf 5704425491)) (node (lf 66524279136297) (lf 8265006131814288850990) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 1071946881670430756) (lf 1843297) (lf 1843297)) (lf 3178773)) (node (node (lf 1581201) (lf 7822176178857304195102) (lf 1581201) (lf 1581201)) (node (lf 97926681079912863791333380) (lf 117659958689846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 16846225512) (lf 16577781927) (lf 16577781927)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 79173159247888) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 6715398561528040243240) (lf 11611234443) (lf 11611234443)) (node (lf 1958097) (lf 1117015861212676192) (lf 1958097) (lf 1958097)) (node (lf 136905641205941) (lf 1153035863346249742) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9961448981879765196810) (lf 14362001443) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 778323) (lf 1130517865209397262) (lf 778323) (lf 778323)) (node (lf 14020088513050138345532) (lf 1153055658179723332) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 30238650327047) (lf 9150395787665754980368) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056371) (lf 9371954891426951331886) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 1130533259983028262) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 99517413531813) (lf 6641611579735509680158) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964839556) (lf 7896125303430559924288) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136904835670185) (lf 1130538762373087342) (lf 136904835670185) (lf 136904835670185)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 7527136360068471586846) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638012041) (lf 9372062987713613070400) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 8560036922513145774088) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490069641) (lf 900815587817930787) (lf 13490069641) (lf 13490069641)) (node (lf 129753983303844) (lf 8264961092519480180776) (lf 129753983303844) (lf 129753983303844)) (node (lf 15101206673) (lf 1130511267736879112) (lf 15101206673) (lf 15101206673)) (node (lf 136905775538391) (lf 1153012775078117412) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 44531361898505) (lf 6641539514444890226704) (lf 44531361898505) (lf 44531361898505)) (node (lf 134152566636692) (lf 109962706092076) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510321741) (lf 1044920335634071572) (lf 6510321741) (lf 6510321741)) (node (lf 1157564758855778496) (lf 1153055660998295662) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 118209782145159) (lf 7527172381168909221904) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309039) (lf 8265096207105371308084) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 138005084799032) (lf 7852564517) (lf 7852564517)) (lf 3277107))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 2751782921) (lf 8265105202209998159902) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162629) (lf 9371900864724097204300) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 1153056753664835592) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957189) (lf 1116991671687995444) (lf 1140957189) (lf 1140957189)) (node (lf 131404458746023) (lf 9371846801737359360040) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308438262509879316) (lf 738675560435449868) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9372063017957968363702) (lf 1153035864956862502) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14026940553) (lf 9150341744470226436112) (lf 14026940553) (lf 14026940553)) (node (lf 135801968320663) (lf 9372062976718496792620) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 747687708499165220) (lf 8523604055) (lf 8523604055)) (lf 3178761)) (node (node (lf 34636696838159) (lf 1008885489690476560) (lf 34636696838159) (lf 34636696838159)) (node (lf 1581121) (lf 9150449851752004452406) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 140750642962500) (lf 7047274535) (lf 7047274535)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 810737552788455440) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 6641602578033813061672) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629957) (lf 1117009264142909524) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329415253) (lf 1153035863212032012) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7527046280383705464964) (lf 12885426211) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362444817) (lf 7084333445201925619756) (lf 4362444817) (lf 4362444817)) (node (lf 1540282755446358038) (lf 1071941932861472780) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 140754200477928) (lf 140753058463800) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10182981059645083369476) (lf 7527055287578597376016) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 9371810776238875213870) (lf 66524816023593) (lf 66524816023593)) (node (lf 1585320401457348688) (lf 140748495478820) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277079)) (node (node (lf 303139) (lf 756691607138664478) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 9371954895824997842998) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139051561) (lf 16846274670) (lf 57731139051561) (lf 57731139051561)) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 10603749406) (lf 40134926016521) (lf 40134926016521)) (node (lf 15771984011) (lf 7822203205952626606120) (lf 15771984011) (lf 15771984011)) (node (lf 1958111) (lf 139654620758136) (lf 1958111) (lf 1958111)) (node (lf 1117027414004498612) (lf 1153052356020912142) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 96216999387271) (lf 15033172035) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638579221) (lf 7527091331768779194412) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810643) (lf 1130531059349127182) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529086) (lf 134154378182736) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777044239291965446) (lf 7379517363785671557136) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1126004372394033306) (lf 1144009971320455214) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1925351) (lf 1130537658029604902) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 125906229469349) (lf 8264925058224903012382) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430052487) (lf 9371864829330008408128) (lf 14430052487) (lf 14430052487)) (node (lf 9150634525732254580904) (lf 6124949611188743929864) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 864777998195752990) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035209) (lf 116561655005256) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307497500845) (lf 140746615619592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739467) (lf 11677319203) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 7379562412976084877352) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 9127813128) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 1153029267752779812) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5435957261) (lf 86871082516496) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 116559775957036) (lf 31339772698647) (lf 31339772698647)) (node (lf 761941) (lf 1107970730417373204) (lf 761941) (lf 761941)) (lf 3162371)) (node (node (lf 1237129) (lf 7822338300747308433424) (lf 1237129) (lf 1237129)) (node (lf 8523341871) (lf 123157382692916) (lf 8523341871) (lf 8523341871)) (node (lf 15638241477) (lf 13154607172) (lf 15638241477) (lf 15638241477)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 9371909846634584522782) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 1008918475039309900) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718383) (lf 1153002877862707212) (lf 17114718383) (lf 17114718383))) (node (node (lf 5167489029) (lf 864791188510081078) (lf 5167489029) (lf 5167489029)) (node (lf 1071952929991475342) (lf 116559507521576) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007206597) (lf 85221546852364) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393833) (lf 1153049059096592422) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422740499) (lf 7084324422609508073488) (lf 3422740499) (lf 3422740499)) (node (lf 1107986125593821334) (lf 7084369475098456277038) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 1130511269615927332) (lf 1843423) (lf 1843423)) (lf 3293449)) (node (node (lf 1288081174635470862) (lf 1116971880747565072) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 565315) (lf 9150485880549023481910) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1044949473161969744) (lf 16040927463) (lf 16040927463)) (lf 3260741))) (node (node (node (lf 2617368583) (lf 918813493921341456) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 7527046293573482151976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117504253868195217548) (lf 1008923972597448790) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329300565) (lf 1153055654421626892) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1171471) (lf 105561438314560) (lf 1171471) (lf 1171471)) (node (lf 1369129474045837328) (lf 783720901484331052) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 14430134423) (lf 738675560569667598) (lf 14430134423) (lf 14430134423)) (node (lf 1040507) (lf 1153035866970128452) (lf 1040507) (lf 1040507))) (node (node (lf 12147925125) (lf 9150368766067990708240) (lf 12147925125) (lf 12147925125)) (node (lf 1007679) (lf 116559910174766) (lf 1007679) (lf 1007679)) (node (lf 15101305041) (lf 882796796832153638) (lf 15101305041) (lf 15101305041)) (lf 3391773)) (node (node (lf 1351843) (lf 7084324430306089467934) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 1144014369366966326) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807751456828358694338600) (lf 2097307) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539287))) (node (node (node (lf 9740205152083120300038) (lf 918826693899681832) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7315234859) (lf 9150368779262130241576) (lf 7315234859) (lf 7315234859)) (node (lf 1712209) (lf 698136016694919176) (lf 1712209) (lf 1712209)) (node (lf 1117027413064843444) (lf 114359142055956) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10671480971) (lf 1144037461594194016) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864357) (lf 100067101294636) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827027) (lf 1130537656418992142) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 134155988795496) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10671546503) (lf 100065222246416) (lf 10671546503) (lf 10671546503)) (node (lf 8389140541) (lf 7379562419573154644020) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 140754334040102) (lf 1925283) (lf 1925283)) (lf 3162407)) (node (node (lf 6641602578041397330052) (lf 9371729702649489375262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 9371900858127027437632) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 1152998479547695112) (lf 7315742763) (lf 7315742763)) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 810734802667208734) (lf 1368103) (lf 1368103)) (node (lf 1477224663142137864) (lf 9150593972437638709312) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040943819) (lf 1152999579059339272) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907717) (lf 963864884028997667) (lf 9731907717) (lf 9731907717)) (node (lf 7315234829) (lf 7379508369780556333096) (lf 7315234829) (lf 7315234829)) (node (lf 1513254010118275088) (lf 738675560167014408) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 69826975260759) (lf 9076734915458884042774) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11745353871) (lf 17046683715) (lf 11745353871) (lf 11745353871)) (node (lf 99517816152213) (lf 7822284272944942678060) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056403) (lf 747682760227078164) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 135256305746036) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14429905047) (lf 7527136352371890192400) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 9371810779537410097204) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1269816) (lf 7852597349) (lf 7852597349)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3211639) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 7896125284738862252062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980235) (lf 136352864600136) (lf 13758980235) (lf 13758980235)) (node (lf 130307430383788) (lf 8707800026287440527368) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11476787339) (lf 95665833664558) (lf 11476787339) (lf 11476787339)) (node (lf 7449468943) (lf 9150449844055423057960) (lf 7449468943) (lf 7449468943)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421687) (lf 1153051257985663012) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 114908697059469) (lf 6420223621556246741008) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407855654) (lf 123156845821996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305037) (lf 10403102742) (lf 15101305037) (lf 15101305037)) (lf 3293443)) (node (node (lf 1269899) (lf 116557896908816) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 139650057355316) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 1130533261996294212) (lf 16443547845) (lf 16443547845)) (lf 3391803))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 136350046027806) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 117661971955796) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662547) (lf 747674507715854348) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835723) (lf 12215148598) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362461229) (lf 9150593959243499175976) (lf 4362461229) (lf 4362461229)) (node (lf 1098999269653364884) (lf 1130517865075179532) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693419988264583224) (lf 13959299128) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 7748434236364146507923) (lf 94567664025616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 9371765740242601426990) (lf 66524279136309) (lf 66524279136309)) (node (lf 2089183) (lf 1130531060825522212) (lf 2089183) (lf 2089183)) (lf 3162383)) (node (node (lf 1581215) (lf 6641584558137745408030) (lf 1581215) (lf 1581215)) (node (lf 42336097181701) (lf 116560447045686) (lf 42336097181701) (lf 42336097181701)) (node (lf 1958119) (lf 1130537660848177232) (lf 1958119) (lf 1958119)) (lf 3293515))) (node (node (node (lf 10134610055) (lf 1116971880478695440) (lf 10134610055) (lf 10134610055)) (node (lf 3154485291) (lf 774711503206318120) (lf 3154485291) (lf 3154485291)) (node (lf 1712331) (lf 136354475212896) (lf 1712331) (lf 1712331)) (node (lf 136905641320629) (lf 1153029266276384782) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 25840603750407) (lf 14227767331) (lf 25840603750407) (lf 25840603750407)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 778333) (lf 882790748645785614) (lf 778333) (lf 778333)) (node (lf 14020088513050675347548) (lf 1153049061109858372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 7822230214356251344912) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 123156980039726) (lf 2056383) (lf 2056383)) (node (lf 827427) (lf 16845684774) (lf 827427) (lf 827427)) (lf 3359007)) (node (node (lf 88255274378863047984037892) (lf 9150359766565317345310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 954875284611965060) (lf 9150485886046581620800) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 136904835899593) (lf 1130534364192292972) (lf 136904835899593) (lf 136904835899593)) (lf 3539291)))) (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 100066161770526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 12885917760) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478797) (lf 747672308692598792) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13490004101) (lf 94566321848355) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125901) (lf 9371756729744811786280) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027432081) (lf 85221278416904) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 747687701855387684) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1140973581) (lf 6198817656675055681552) (lf 1140973581) (lf 1140973581)) (node (lf 134152566751396) (lf 864785694777147436) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956932425629850) (lf 936833944576983060) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956119745) (lf 1153056760107286632) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 100615985488007) (lf 9150449830861283524624) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 900818889842688052) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 138004547862584) (lf 7315693637) (lf 7315693637)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 116558836432926) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 116561923440716) (lf 1679437) (lf 1679437)) (node (lf 1648378493627318318) (lf 1153049057083326472) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1140957195) (lf 1008905283517022260) (lf 1140957195) (lf 1140957195)) (node (lf 131403384971431) (lf 7896107275837910876200) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 698136016963354636) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 140748628885542) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9731940489) (lf 7527028265980833103888) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418967) (lf 11543740460) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338135) (lf 1130537656955863062) (lf 6510338135) (lf 6510338135)) (lf 3514795)) (node (node (lf 156136825651212) (lf 117657408552976) (lf 156136825651212) (lf 156136825651212)) (node (lf 12819226783) (lf 7822284278442500816950) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 1130537660042870852) (lf 1892455) (lf 1892455)) (lf 3375425))) (node (node (node (lf 13221798021) (lf 774698303698001936) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 9372062969021915398174) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960662733) (lf 136353669906516) (lf 130306960662733) (lf 130306960662733)) (node (lf 16309182643) (lf 107761535320076) (lf 16309182643) (lf 16309182643))) (node (node (lf 112711552835717) (lf 100063880175670) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362461201) (lf 11275305000) (lf 4362461201) (lf 4362461201)) (node (lf 1761367) (lf 1130531059214909452) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 16375513144) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3556941829) (lf 6641611572038928285712) (lf 3556941829) (lf 3556941829)) (node (lf 35737953542185) (lf 105564793733166) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401457348688) (lf 1098968479434702884) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277077)) (node (node (lf 1843345) (lf 8264898036627138740254) (lf 1843345) (lf 1843345)) (node (lf 97926681115941660810297348) (lf 123157516910646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892519) (lf 15838961772) (lf 1892519) (lf 1892519)) (lf 3342673))) (node (node (node (lf 1237127) (lf 1144003925214478352) (lf 1237127) (lf 1237127)) (node (lf 15772000427) (lf 7084333443002902364200) (lf 15772000427) (lf 15772000427)) (node (lf 1712271) (lf 9372063005305799114848) (lf 1712271) (lf 1712271)) (node (lf 136905641074869) (lf 127552879132686) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9961448981879765196806) (lf 14362001475) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16308920467) (lf 810742499248603180) (lf 16308920467) (lf 16308920467)) (node (lf 778315) (lf 10403037198) (lf 778315) (lf 778315)) (node (lf 114852565098911132447113276) (lf 127557308317776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 47832447049751) (lf 810727106085814288) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 136351119769646) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 1071947981182058534) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 95119098552453) (lf 6715398556030482104350) (lf 95119098552453) (lf 95119098552453)) (node (lf 1761481) (lf 112163071557696) (lf 1761481) (lf 1761481)) (node (lf 1117020816129425608) (lf 140754334629998) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 7822284265248361283614) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 1144019866925105216) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429720636300764741676) (lf 1153012773199069192) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13490266249) (lf 900815593925050414) (lf 13490266249) (lf 13490266249)) (node (lf 129753983303820) (lf 100066832859176) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085556937) (lf 936833943771676680) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775538359) (lf 11006312484) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5435957263) (lf 7084261372214724771856) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 1071941933398343700) (lf 8389402717) (lf 8389402717)) (node (lf 141304291655872) (lf 1153056760509939822) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 7896026205551422750854) (lf 109960827043856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309023) (lf 116560312827956) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 138005219033144) (lf 6778560549) (lf 6778560549)) (lf 3309875))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 7046766631) (lf 117658348077086) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 117661435084876) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 7674485122781442850828) (lf 17114718439) (lf 17114718439))) (node (node (lf 3020038157) (lf 98966986260532) (lf 3020038157) (lf 3020038157)) (node (lf 131403384938639) (lf 8265060171711282511912) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726246480931749908) (lf 1130493675819008012) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9150697582724241866934) (lf 127554489745446) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 936828446616682632) (lf 9371702673355143708688) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 855784546461073558) (lf 1144008871808827436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376054815) (lf 90170355810340) (lf 6376054815) (lf 6376054815)) (lf 3211529)) (node (node (lf 1288063580368977934) (lf 136349106503696) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 864791192335286326) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986864231) (lf 13959913552) (lf 7986864231) (lf 7986864231)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 819734300642795536) (lf 1543577607) (lf 1543577607)) (node (lf 128104447385737) (lf 6715389554328785485864) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793800333) (lf 1144030862041382996) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867093) (lf 127552744914956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918828891648401546) (lf 12886237248) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362412049) (lf 7527055302971760164908) (lf 4362412049) (lf 4362412049)) (node (lf 12618104422856248672278) (lf 140747891376140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140754200461544) (lf 140753863868472) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12147925139) (lf 7822203192758487072784) (lf 12147925139) (lf 12147925139)) (node (lf 11511308765289750364200) (lf 109962840309806) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 193520556818512) (lf 140754334023716) (lf 193520556818512) (lf 193520556818512)) (lf 3293463)) (node (node (lf 319523) (lf 6420241643651337650206) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 136351656640566) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500509225) (lf 16375832692) (lf 66527500509225) (lf 66527500509225)) (lf 3408215))) (node (node (node (lf 9740061023700435124228) (lf 89620801880094) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 7895990182247599030312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1826959) (lf 17046683772) (lf 1826959) (lf 1826959)) (node (lf 1117027414004367540) (lf 1153056754067488782) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 9731956871) (lf 1117015863829921888) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864371) (lf 7822239236948668891180) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810635) (lf 1130533258372415502) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 17181573200) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546515) (lf 7527091316375616405520) (lf 10671546515) (lf 10671546515)) (node (lf 4362575925) (lf 7379517383576880857140) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1107976778201088038) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 125905424130181) (lf 95668115193886) (lf 125905424130181) (lf 125905424130181)) (node (lf 1892567) (lf 8265096213702441074752) (lf 1892567) (lf 1892567)) (node (lf 1117020816129196200) (lf 630578718380752904) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 9371810767442782191646) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249731208) (lf 954873080487510088) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307833233612) (lf 107761266884616) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5033287691) (lf 11678277678) (lf 5033287691) (lf 5033287691)) (node (lf 3154468879) (lf 7527136365566029725736) (lf 3154468879) (lf 3154468879)) (node (lf 5839167571) (lf 16845438984) (lf 5839167571) (lf 5839167571)) (node (lf 136905775440087) (lf 114360215797796) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5435957257) (lf 9150296708473952649232) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508519) (lf 9371900847131911159852) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369933) (lf 738675561106538518) (lf 8389369933) (lf 8389369933)) (lf 3195139)) (node (node (lf 1220745) (lf 112159850332176) (lf 1220745) (lf 1220745)) (node (lf 8523341855) (lf 9150593965840568942644) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 13154345028) (lf 15638241445) (lf 15638241445)) (lf 3178809))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 3825541157) (lf 123155906297886) (lf 3825541157) (lf 3825541157)) (node (lf 100344827885064449117683724) (lf 136353133035596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144045712696983726) (lf 1153003977374351372) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5167751181) (lf 918834384642531382) (lf 5167751181) (lf 5167751181)) (node (lf 1071961176664260750) (lf 954855488301465640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 137998104985612) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393785) (lf 1153051258119880742) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12013707411) (lf 7379472327789397770256) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 7379517380278345973806) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17114603743) (lf 11007123492) (lf 17114603743) (lf 17114603743)) (lf 3326217)) (node (node (lf 10671546511) (lf 9372062961325334003728) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 8265060179407863906358) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1130531063778312272) (lf 16577798375) (lf 16577798375)) (lf 3293509))) (node (node (node (lf 2617434119) (lf 1008895936393117712) (lf 2617434119) (lf 2617434119)) (node (lf 1044928033423917192) (lf 7822194198753371848744) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707800064226900869260) (lf 9371954913417183887446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329300533) (lf 1153003977508569102) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 17043571204107) (lf 1144019866924638272) (lf 17043571204107) (lf 17043571204107)) (node (lf 1466419) (lf 9371729710346070769708) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 747682759824424974) (lf 135804116164759) (lf 135804116164759)) (node (lf 2089211) (lf 127556503011396) (lf 2089211) (lf 2089211))) (node (node (lf 14295408773) (lf 783705508321542160) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751533025017898) (lf 954858786836348974) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17248821469) (lf 1130511269750145062) (lf 17248821469) (lf 17248821469)) (lf 3440925)) (node (node (lf 1368227) (lf 7527046288075924013086) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 7527172407557188288576) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757367775272) (lf 2097403) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359067))) (node (node (node (lf 9740205152083120300036) (lf 11275624488) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59926403964965) (lf 783718702461075496) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 1130481580922486792) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1153035863748902932) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 16643981379) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 9150404810258172526636) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 140747891392526) (lf 1827019) (lf 1827019)) (node (lf 141304358953151) (lf 135255500439656) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12282224791) (lf 9150404794865009737744) (lf 12282224791) (lf 12282224791)) (node (lf 4094074925) (lf 7527136372163099492404) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 107762541953080) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 8412526040113757855906) (lf 7084360459103108497438) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 8265105220901695832128) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960523) (lf 6124958618387998687240) (lf 7449960523) (lf 7449960523)) (lf 3309923))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 9371756724247253647390) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477237857751474184) (lf 1008911877969543232) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 16040943787) (lf 738665109437841416) (lf 16040943787) (lf 16040943787))) (node (node (lf 92918464454789) (lf 1008900885470511148) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403915789) (lf 8264952085320225423400) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513262256791060496) (lf 1130493675550572552) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 69826975260727) (lf 1153035863883120662) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6420178585566483398790) (lf 136347764326467) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573477) (lf 8265006130714777223212) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728667) (lf 85222083723284) (lf 1728667) (lf 1728667)) (node (lf 141304358969569) (lf 17181868148) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 100615985488019) (lf 7822284257551779889168) (lf 100615985488019) (lf 100615985488019)) (node (lf 1024061) (lf 7822320306140008218676) (lf 1024061) (lf 1024061)) (node (lf 7047258181) (lf 2056248) (lf 7047258181) (lf 7047258181)) (lf 3309867))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 8486322021408760414342) (lf 112160789856286) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1925323) (lf 13422788680) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 1153035862943596552) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 1144009973803499566) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810447) (lf 864783495753891880) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430134419) (lf 1130538755527983112) (lf 14430134419) (lf 14430134419)) (node (lf 135805995245751) (lf 1153052357497307172) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9731956873) (lf 6641584550441164013584) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 1008900882853265452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804045) (lf 16845553686) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 156134677839884) (lf 9150539902853831098384) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819292335) (lf 1144013269855338548) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 1071964473856475204) (lf 16443547813) (lf 16443547813)) (lf 3506491))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 3825541129) (lf 10604216350) (lf 3825541129) (lf 3825541129)) (node (lf 121510062301381) (lf 123159530176596) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443662515) (lf 1153012773467504652) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743109) (lf 12214362166) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485265) (lf 1008898683830009896) (lf 3154485265) (lf 3154485265)) (node (lf 1098995421161226388) (lf 10403020812) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956300021) (lf 1044949469739221048) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1220629) (lf 9150359758868735950864) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 7379562416274619760686) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826975) (lf 1062939682415673380) (lf 1826975) (lf 1826975)) (lf 3244303)) (node (node (lf 1843359) (lf 7084306415907579953182) (lf 1843359) (lf 1843359)) (node (lf 46734143692805) (lf 954863184882860086) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911015) (lf 1130538760359821392) (lf 16040911015) (lf 16040911015)) (lf 3457357))) (node (node (node (lf 11208351879) (lf 79173158985744) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 9371720700947792756776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027415695) (lf 15033401440) (lf 14027415695) (lf 14027415695)) (node (lf 134706483601589) (lf 114358739402766) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 81604190059559036492267526) (lf 14227767363) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308936883) (lf 7822230229749414133804) (lf 16308936883) (lf 16308936883)) (node (lf 761939) (lf 1130511268139532302) (lf 761939) (lf 761939)) (node (lf 14020088513050675347516) (lf 1153051260133146692) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 30238650327059) (lf 8264952072126085890064) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 9150593962542034059310) (lf 1466539) (lf 1466539)) (node (lf 942183) (lf 1044926383417786406) (lf 942183) (lf 942183)) (lf 3408159)) (node (node (lf 88255274414891845003001860) (lf 774706005648179230) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878649892996) (lf 900825486912454720) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835899561) (lf 1130537662727225452) (lf 136904835899561) (lf 136904835899561)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 819742001921966110) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638077641) (lf 139650862661696) (lf 15638077641) (lf 15638077641)) (node (lf 68726792429645) (lf 7674593206973476683784) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 110512261111941) (lf 94568939749420) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739076749) (lf 7084369471799921393704) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 137997836550152) (lf 15101206729) (lf 15101206729)) (node (lf 113038991888536552793096246) (lf 91270471270436) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 44531361898509) (lf 6346391609265000529936) (lf 44531361898509) (lf 44531361898509)) (node (lf 134152566751380) (lf 9371810775139363586092) (lf 134152566751380) (lf 134152566751380)) (node (lf 1810525) (lf 10403086356) (lf 1810525) (lf 1810525)) (node (lf 141304291852512) (lf 1153052362329145452) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 118208171532423) (lf 864770301614358544) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 9371846808334429126708) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 130852286480440) (lf 7315693605) (lf 7315693605)) (lf 3309873))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 954849990743326750) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 9150539935839179931724) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718443) (lf 1153051256106614792) (lf 17114718443) (lf 17114718443))) (node (node (lf 3020005387) (lf 12080021539) (lf 3020005387) (lf 3020005387)) (node (lf 131403384971407) (lf 109962437656616) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 698139315498287116) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805189939383) (lf 1153029267886997542) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 114908697043081) (lf 8264898028930557345808) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642742935) (lf 139649520484396) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523620447) (lf 1130538756467507222) (lf 8523620447) (lf 8523620447)) (lf 3547567)) (node (node (lf 1279072875734794252) (lf 123154966773776) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 17114325167) (lf 8265006136212335362102) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 1107993270875504708) (lf 7449944167) (lf 7449944167)) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 774708755769425936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 1144001175227432990) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510062301325) (lf 14228095060) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224480056519836713138) (lf 114358605185036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774698310208405636) (lf 1144014371850010678) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362444841) (lf 139649252048936) (lf 4362444841) (lf 4362444841)) (node (lf 65426781003799) (lf 1062934733606715404) (lf 65426781003799) (lf 65426781003799)) (node (lf 140754200477940) (lf 16509747256) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5704425477) (lf 6715398548333900709904) (lf 5704425477) (lf 5704425477)) (node (lf 66524816023605) (lf 9150449847353957941294) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401457348688) (lf 1130537657895387172) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162391)) (node (node (lf 1843393) (lf 92369580261406) (lf 1843393) (lf 1843393)) (node (lf 97926681115943859833552900) (lf 9150593966940080570422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 16846258284) (lf 1908841) (lf 1908841)) (lf 3424597))) (node (node (node (lf 1368199) (lf 10603487262) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 7379481348182792060968) (lf 11745452171) (lf 11745452171)) (node (lf 16040730767) (lf 1144037459111149664) (lf 16040730767) (lf 16040730767)) (node (lf 134705544077493) (lf 17181032462) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 96216999387275) (lf 117656066375747) (lf 96216999387275) (lf 96216999387275)) (node (lf 8929043885775664726162) (lf 9371756731943835041836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12765696389844770111562) (lf 16845488142) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2089087) (lf 129756331606096) (lf 2089087) (lf 2089087))) (node (node (lf 10256777044239291965458) (lf 9371756716550672252944) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056363) (lf 11677958190) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 1130534359494672422) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 125905692598437) (lf 7084333437505344225310) (lf 125905692598437) (lf 125905692598437)) (node (lf 1892553) (lf 9150503900445091135552) (lf 1892553) (lf 1892553)) (node (lf 1117020816129425576) (lf 5239505895649074839560) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 8265006123018195828766) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455598217) (lf 112163608428616) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788191944845393964) (lf 936823494652919816) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7379454313395251101828) (lf 900815587818102830) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062944631225090188) (lf 9150404808059149271080) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724066449) (lf 1130517864806744072) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204444672231) (lf 1044925280483213348) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1140957193) (lf 7526983229984559317008) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796951) (lf 112161729380396) (lf 31339772796951) (lf 31339772796951)) (node (lf 794717) (lf 1098963531162615828) (lf 794717) (lf 794717)) (node (lf 1157564758855778496) (lf 1153056760912593012) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1237141) (lf 900799098633388048) (lf 1237141) (lf 1237141)) (node (lf 8523341879) (lf 8265105214304626065460) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 936856485035114564) (lf 15906709733) (lf 15906709733)) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 9150548917749667250206) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 123158993305676) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 78074720927756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5167521805) (lf 98964368547892) (lf 5167521805) (lf 5167521805)) (node (lf 855780147877691534) (lf 112161460944936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319301) (lf 747682759690207244) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372058511608756486326) (lf 135251071254566) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1543675923) (lf 6420241635954756255760) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 98967723868206) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8523603999) (lf 137999715598372) (lf 8523603999) (lf 8523603999)) (lf 3227913)) (node (node (lf 1288081172555022350) (lf 9664692240) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17248559295) (lf 9371810780636921724982) (lf 17248559295) (lf 17248559295)) (node (lf 7449927719) (lf 13959651408) (lf 7449927719) (lf 7449927719)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 819744752043212816) (lf 2617319431) (lf 2617319431)) (node (lf 92919873962120) (lf 7084324435803647606824) (lf 92919873962120) (lf 92919873962120)) (node (lf 130305886822541) (lf 123159664394326) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867061) (lf 129751768203276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918828891447050372) (lf 12885450816) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908652483279650832) (lf 7822203208151649861676) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 12618104422856248672278) (lf 140754333827084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 140753998102584) (lf 2056315) (lf 2056315))) (node (node (lf 14295408787) (lf 8264925050528321617936) (lf 14295408787) (lf 14295408787)) (node (lf 11511308769138242388008) (lf 900815591307804718) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 193520556802128) (lf 91269867438118) (lf 193520556802128) (lf 193520556802128)) (lf 3326231)) (node (node (lf 352291) (lf 6641602572536254922782) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 12214829110) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004648) (lf 16846323828) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424599))) (node (node (node (lf 79791760605864921497911300) (lf 774711505823563816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 8264925063722461151272) (lf 1417261) (lf 1417261)) (node (lf 1958031) (lf 698134917183275016) (lf 1958031) (lf 1958031)) (node (lf 9150688575524852891828) (lf 8560027921910960783380) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11745239183) (lf 123153624596515) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412501) (lf 7896026213243641315372) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056413) (lf 1071941932995690510) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 1153049061915164752) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282159251) (lf 7822239221555506102288) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 1130538757541249062) (lf 1892515) (lf 1892515)) (lf 3309861)) (node (node (lf 99517413499013) (lf 9150368773764572102686) (lf 99517413499013) (lf 99517413499013)) (node (lf 1761415) (lf 116561118134336) (lf 1761415) (lf 1761415)) (node (lf 1117020815994978472) (lf 7674476113383164837896) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3195253) (lf 1204363) (lf 1204363)) (node (lf 127005338427527) (lf 7822320294045380313118) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175328511995280900106) (lf 9371900862525073948744) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 130307833233580) (lf 1153029265873731592) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (node (lf 7449468971) (lf 7822284270745919422504) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 1044920334828765192) (lf 14430150867) (lf 14430150867)) (node (lf 136905775440055) (lf 129753378816036) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10035389073414974177288) (lf 711647914283483152) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424767508503) (lf 8265105209906579554348) (lf 65424767508503) (lf 65424767508503)) (node (lf 761933) (lf 747682760361295894) (lf 761933) (lf 761933)) (lf 3219847)) (node (node (lf 10067542152) (lf 9150503874056812068880) (lf 10067542152) (lf 10067542152)) (node (lf 12953575607) (lf 1008905280899776564) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 16845930564) (lf 16443613413) (lf 16443613413)) (lf 3211577))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 2751766537) (lf 9150593953745941037086) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114897932) (lf 13691224140) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990771) (lf 6125057699778824273932) (lf 1990771) (lf 1990771))) (node (node (lf 81000834017446539126980612) (lf 954863182198366262) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 8265105207707556298792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 882790748511567884) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440295481) (lf 1153052357631524902) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161191059) (lf 7527046280379342618640) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8264961095818015064110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 11006861348) (lf 1827031) (lf 1827031)) (lf 3178765)) (node (node (lf 14966579351) (lf 1143993478646038544) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 112162400469046) (lf 680003) (lf 680003)) (node (lf 1908967) (lf 1071971070926241872) (lf 1908967) (lf 1908967)) (lf 3342661))) (node (node (node (lf 9597689991) (lf 9663963152) (lf 9597689991) (lf 9597689991)) (node (lf 127554691580040) (lf 8264916056523206393896) (lf 127554691580040) (lf 127554691580040)) (node (lf 8707854109071898132620) (lf 136353804124246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329169461) (lf 1153012773601722382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 17043571204103) (lf 13422362691) (lf 17043571204103) (lf 17043571204103)) (node (lf 3691421747) (lf 6715425585324827770924) (lf 3691421747) (lf 3691421747)) (node (lf 16577716439) (lf 1130494775464869902) (lf 16577716439) (lf 16577716439)) (node (lf 2056435) (lf 129755526299716) (lf 2056435) (lf 2056435))) (node (node (lf 14295670933) (lf 9371729694952907980816) (lf 14295670933) (lf 14295670933)) (node (lf 1564851) (lf 9371900848231422787630) (lf 1564851) (lf 1564851)) (node (lf 17248821457) (lf 936839992360697894) (lf 17248821457) (lf 17248821457)) (lf 3473693)) (node (node (lf 1400995) (lf 7822194193255813709854) (lf 1400995) (lf 1400995)) (node (lf 125907840311429) (lf 7822320312737077985344) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196222757233557544) (lf 1130533264412213352) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3391835))) (node (node (node (lf 9731907719) (lf 92367298781224) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964941) (lf 9371729708147047514152) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388905489) (lf 698139315229851656) (lf 44535388905489) (lf 44535388905489)) (node (lf 69827109511255) (lf 17181081620) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 96217938911367) (lf 1335420) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 819749698503360556) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 140754333843470) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 17181769832) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14429708439) (lf 819734305340571664) (lf 14429708439) (lf 14429708439)) (node (lf 499765) (lf 8265006135112823734324) (lf 499765) (lf 499765)) (node (lf 1089999768121016482) (lf 138001863180344) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3227943)) (node (node (lf 8412490009117514285188) (lf 7379508364282998194206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 117660629778496) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 639585917635510280) (lf 16040960235) (lf 16040960235)) (lf 3178857))))) (node (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 7084369466302363254814) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 9371954901322555981888) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234301610) (lf 90169080578056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110510650499205) (lf 11543085091) (lf 110510650499205) (lf 110510650499205)) (node (lf 95119232770189) (lf 98967321215016) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432137) (lf 747682759421771784) (lf 14027432137) (lf 14027432137)) (node (lf 69826975162455) (lf 17181098006) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1187857) (lf 139648916504700) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 105564659515436) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 137998641856532) (lf 2056395) (lf 2056395)) (node (lf 141304358969537) (lf 17181884534) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 118208171532435) (lf 8265006115321614434320) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 109963242962996) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 127553751547960) (lf 7047258149) (lf 7047258149)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3342711) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 9150503881753393463326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663115) (lf 139651399532616) (lf 1663115) (lf 1663115)) (node (lf 69826438324271) (lf 127552476479496) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7453250302387237781643) (lf 864790088998453300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 9371810772940340330536) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 140747891343368) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323415) (lf 936839987327336486) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 114908697059465) (lf 6715371526736136437776) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 9371954890327439704108) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160135106764) (lf 1130531059885998102) (lf 123160135106764) (lf 123160135106764)) (lf 3416479)) (node (node (lf 156136825323532) (lf 954842294161932304) (lf 156136825323532) (lf 156136825323532)) (node (lf 12819292319) (lf 7379562420672666271798) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845)) (lf 3522875))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 7046897705) (lf 139648580960286) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 9150593983432754987092) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880275) (lf 936825693676175372) (lf 16577880275) (lf 16577880275))) (node (node (lf 112709673787525) (lf 1116992771199623222) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362461225) (lf 9371954888128416448552) (lf 4362461225) (lf 4362461225)) (node (lf 9003002017000365523092) (lf 16845471756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554793) (lf 140751447654456) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3556941843) (lf 774698309066784784) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023607) (lf 7822284274044454305838) (lf 66524816023607) (lf 66524816023607)) (node (lf 17114587295) (lf 1130533259848810532) (lf 17114587295) (lf 17114587295)) (lf 3457297)) (node (node (lf 15101075615) (lf 7379454321087469649950) (lf 15101075615) (lf 15101075615)) (node (lf 97926090784102505085681668) (lf 8265105215404137693238) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2023655) (lf 15570526312) (lf 2023655) (lf 2023655)) (lf 3211601))) (node (node (node (lf 1171591) (lf 89619862355984) (lf 1171591) (lf 1171591)) (node (lf 11745468587) (lf 6641611585233067819048) (lf 11745468587) (lf 11745468587)) (node (lf 1827025) (lf 139653010145376) (lf 1827025) (lf 1827025)) (node (lf 136905641205973) (lf 8560226076996030562318) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9961448974183116652550) (lf 1117009263874179139) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 7896017206044386557996) (lf 12282388627) (lf 12282388627)) (node (lf 761931) (lf 936833944174329870) (lf 761931) (lf 761931)) (node (lf 14020088513050675216444) (lf 1153052359644790852) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 47830836371475) (lf 98965710602256) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466523) (lf 1008901982364893230) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 1130531060959739942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 88255274414894044026257412) (lf 9371720695450234617886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276696404100) (lf 7822338327135587500096) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 128108474212521) (lf 140754334613612) (lf 128108474212521) (lf 128108474212521)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 9371765731446508404766) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399305) (lf 1116998269026631744) (lf 14027399305) (lf 14027399305)) (node (lf 68726792429613) (lf 91268592222216) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11342585993) (lf 1144008874291871788) (lf 11342585993) (lf 11342585993)) (node (lf 95119165653132) (lf 7379517376979811090472) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027399313) (lf 882790748243132424) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672243) (lf 8560036937906308562980) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1140973577) (lf 6420178585559972954128) (lf 1140973577) (lf 1140973577)) (node (lf 1098977826827436180) (lf 7527172396562072010796) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321749) (lf 16845537300) (lf 6510321749) (lf 6510321749)) (node (lf 141304291852480) (lf 1153055660864077932) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 118209782210711) (lf 9371810759746200797200) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 112162266251316) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 138004682096696) (lf 7852564549) (lf 7852564549)) (lf 3195187))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 3825541159) (lf 9371900839435329765406) (lf 3825541159) (lf 3825541159)) (node (lf 59928551710733) (lf 954875279510765644) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773485231) (lf 1153055654153191432) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5167489035) (lf 12080930868) (lf 5167489035) (lf 5167489035)) (node (lf 105015105872015) (lf 900812292772921384) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308438262509879364) (lf 698140415009931276) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9372063017957968363734) (lf 114360350015526) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14026940557) (lf 92368640737296) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 1116987273910353964) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338079) (lf 140747891458070) (lf 6510338079) (lf 6510338079)) (lf 3383707)) (node (node (lf 1302559) (lf 9150593946049359642640) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 105565330604086) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 1130538759554515012) (lf 7986815079) (lf 7986815079)) (lf 3506497))) (node (node (node (lf 1105927) (lf 783715955024183312) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 6420241649148895789096) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323533) (lf 139652204838996) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 8707800028486463782924) (lf 2007157) (lf 2007157))) (node (node (lf 918813498284261508) (lf 1008911876090232867) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3020234769) (lf 1144006672785571880) (lf 3020234769) (lf 3020234769)) (node (lf 1540295950055694418) (lf 1130533258238197772) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 136905708437736) (lf 2097208) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5704687637) (lf 7379481334988652527632) (lf 5704687637) (lf 5704687637)) (node (lf 66524279119913) (lf 864786794288775214) (lf 66524279119913) (lf 66524279119913)) (node (lf 193520556818524) (lf 1107975678689460260) (lf 193520556818524) (lf 193520556818524)) (lf 3211543)) (node (node (lf 123158188507280) (lf 9150341752166807830558) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747322053) (lf 1008906380411404342) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 15973179502) (lf 66527500738633) (lf 66527500738633)) (lf 3539285))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 7527055300772736909352) (lf 15772016811) (lf 15772016811)) (node (lf 1663119) (lf 16644014200) (lf 1663119) (lf 1663119)) (node (lf 1117027414004498644) (lf 1153051256509267982) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731956875) (lf 15033720928) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 7084369473998944649260) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 1044920335231418382) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 130855843250256) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777044238822162438) (lf 7084369458605781860368) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056347) (lf 139649654702126) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 1098969578946330662) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 99517145063557) (lf 7822203200455068467230) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646727) (lf 918839885421969472) (lf 1646727) (lf 1646727)) (node (lf 1049465172316979368) (lf 5534653800828964536328) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3309935) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 105563719991326) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595131529) (lf 918844283468480584) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 1044909887320424456) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1138699) (lf 1008901984982138926) (lf 1138699) (lf 1138699)) (node (lf 129753983254668) (lf 819747499480105000) (lf 129753983254668) (lf 129753983254668)) (node (lf 1008921229187940496) (lf 10402988040) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140204444672215) (lf 8560172045895129923620) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 44531361882121) (lf 7822131135164449013776) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508531) (lf 918828890305691692) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389369941) (lf 1130537656821645332) (lf 8389369941) (lf 8389369941)) (lf 141303889002688)) (node (node (lf 10134659209) (lf 9371846788543219826704) (lf 10134659209) (lf 10134659209)) (node (lf 4228243487) (lf 117659824472116) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 1130517868833275972) (lf 16443580645) (lf 16443580645)) (lf 3359031))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999399) (lf 963857189998084126) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 9150593979034708475980) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 1152999579327774732) (lf 16040911023) (lf 16040911023))) (node (node (lf 3020005381) (lf 1144013272338382900) (lf 3020005381) (lf 3020005381)) (node (lf 1071961176664260774) (lf 8265096200508301541416) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 1130494775330652172) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 17181229094) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 6715389541134645952528) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161174) (lf 9371756733043346669614) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321431) (lf 882795697320525860) (lf 15101321431) (lf 15101321431)) (lf 3260681)) (node (node (lf 1288081174635470870) (lf 139647641436176) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 17181450430) (lf 109963377180726) (lf 17181450430) (lf 17181450430)) (node (lf 7986798631) (lf 16846028880) (lf 7986798631) (lf 7986798631)) (lf 3227973))) (node (node (node (lf 1543626759) (lf 819734301515366416) (lf 1543626759) (lf 1543626759)) (node (lf 127554691580068) (lf 7379472340983537303592) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898132676) (lf 9150593984532266614870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528305913909) (lf 17181016076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 918828891648401540) (lf 105561438289955) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369119578441187344) (lf 95669054717996) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 16577650899) (lf 698140415144149006) (lf 16577650899) (lf 16577650899)) (node (lf 1024123) (lf 114362363281476) (lf 1024123) (lf 1024123))) (node (node (lf 117110136283283) (lf 95667175669776) (lf 117110136283283) (lf 117110136283283)) (node (lf 1007677) (lf 112161863598126) (lf 1007677) (lf 1007677)) (node (lf 17248821471) (lf 137999849816102) (lf 17248821471) (lf 17248821471)) (lf 3375389)) (node (node (lf 417827) (lf 6715389548831227346974) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 139650191573046) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282128667113555558440) (lf 16846340214) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490135))) (node (node (node (lf 9740205152082650513412) (lf 783718705078321192) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3020251149) (lf 95668786282536) (lf 3020251149) (lf 3020251149)) (node (lf 1071978771065159822) (lf 1130480481410842632) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1103514964915290292) (lf 936830091722686484) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 96217938911371) (lf 123156242071648) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 8264961094718503436332) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810587) (lf 1130534357884059662) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 1153055658985029712) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429642899) (lf 8264961079325340647440) (lf 14429642899) (lf 14429642899)) (node (lf 532541) (lf 100067638165556) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 140748629696550) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 125906229502117) (lf 783713204902936606) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200129670) (lf 954868682440998976) (lf 126458200129670) (lf 126458200129670)) (node (lf 7449976939) (lf 76974940848136) (lf 7449976939) (lf 7449976939)) (lf 3228003)))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 109961766567966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679563) (lf 117661166649416) (lf 1679563) (lf 1679563)) (node (lf 1067481769849749676) (lf 114358336749576) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11476770955) (lf 1116988373153112110) (lf 11476770955) (lf 11476770955)) (node (lf 3154436111) (lf 8265006128515753967656) (lf 3154436111) (lf 3154436111)) (node (lf 16309199059) (lf 1130531058946473992) (lf 16309199059) (lf 16309199059)) (node (lf 136905775308983) (lf 17181212708) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 79724190736521) (lf 9371657637358869921808) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 117659287601196) (lf 65424633258023) (lf 65424633258023)) (node (lf 1024093) (lf 882790749182656534) (lf 1024093) (lf 1024093)) (lf 3227907)) (node (node (lf 1302683) (lf 918813497142902800) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 136351522422836) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 1044942876092203076) (lf 15906676933) (lf 15906676933)) (lf 3277113))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 7046766629) (lf 1008893186271871006) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 139651667968076) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986913395) (lf 90169349013516) (lf 7986913395) (lf 7986913395))) (node (node (lf 95117487743115) (lf 1008906383028650038) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 117659019165736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364932) (lf 1130511268005314572) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528306077753) (lf 1153055656166457382) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013723795) (lf 7822194185559232315408) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 100067235512366) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114587351) (lf 16845668388) (lf 17114587351) (lf 17114587351)) (lf 3195149)) (node (node (lf 8191210140077751713934) (lf 6346436652957855711262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 9371864823832450269238) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1130534362313244752) (lf 15638257831) (lf 15638257831)) (lf 3457353))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (node (lf 127554691563656) (lf 94569274638376) (lf 127554691563656) (lf 127554691563656)) (node (lf 8707854107422429315212) (lf 14362312790) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 112434528969722038816768052) (lf 936826793187803150) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 25840603766799) (lf 13690830915) (lf 25840603766799) (lf 25840603766799)) (node (lf 92487031301390908245950482) (lf 7084360466799689891884) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650839) (lf 85221681070094) (lf 16577650839) (lf 16577650839)) (node (lf 2056427) (lf 134153572876356) (lf 2056427) (lf 2056427))) (node (node (lf 117110136283269) (lf 6715425569931664982032) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 8265105211006091182126) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942032) (lf 1130517866820010022) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490077)) (node (node (lf 1466531) (lf 8264916051025648255006) (lf 1466531) (lf 1466531)) (node (lf 125908377182341) (lf 7896107289032050409536) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915977) (lf 1071984265065775208) (lf 136904835915977) (lf 136904835915977)) (lf 3473755))) (node (node (node (lf 11342520455) (lf 783720904101576748) (lf 11342520455) (lf 11342520455)) (node (lf 3020201997) (lf 6715425583125804515368) (lf 3020201997) (lf 3020201997)) (node (lf 53331750395921) (lf 698140414741495816) (lf 53331750395921) (lf 53331750395921)) (node (lf 69827109511223) (lf 8560027923010472411158) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10671480967) (lf 1015875) (lf 10671480967) (lf 10671480967)) (node (lf 93089501971846011145191444) (lf 9371765739143089799212) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1826971) (lf 738675560972320788) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 17181802604) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282159239) (lf 9371765723749927010320) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 105565196386356) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 114359611818040) (lf 1876069) (lf 1876069)) (lf 3260711)) (node (node (lf 8412526037914533249156) (lf 8264952079822667284510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 963875881695756352) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 7674485120582419595272) (lf 15906726091) (lf 15906726091)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p34484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142a3a1cfdd0e85406680c873aa0ab18e47db44dd89ba415239cc07305061ce416b87e50f191de63bc882d0e6201ca239c4730a1541f603584df07ed41ee0878072a0f31494261507783060ce2004c00901cd41d602483e707ca12ec8394fbb8a5a3eea005c5b30015201e4178806a0e7107c2855071905a1d0a409c8251025208e141858b086e417a40ccfdf05ad1fd631587a18f061ea440c4755907e1e841ad400b8bee1a344118827105e1ea43fa87550ace002c0b7506f8bca15f2825c5bd209541160e98231208941b629c855e80f7165403d506b85f612b40a8506983b63db2833d02b01cd132634f8338898b131427884c89fbf3f7c3bc474d905a1d32832c3eb0325158e2b1856120c70c641065057808a415a830c41f08ed3c0e0e98f02a0bf17dc309505d826a05ba82dc575004141662ca80450812415e22a83e4a0971664825505589ae142a829c53d0a15414602080cea09f16fc2f6432f8d1e15f2194c329065e0dc2826c4090bdd08960ed8224904320b44104f038b6e3c0a03dc5fd0c3d01e603c800100f5412e20485eaa09309d430f503da07a186a823c7590ec93f9e13783708f6b3f9c3da4ff183a60c647f88078a08b0a7c1054805900a1e0a803c5c10df2401c821c5770c754106150820aa07f187481ec5770cdd3f562058fd4a07701240ce5039893a138281bc6410b4615f281ac041200520163d488050ba940ce3f28738a063171c19dc06107ed0ce619c835d06753f2e0e88fcaa05f19bc1728620a05b074c814502b8efa1d164128744a05316c402d820c8eff1dfc3a8c8150ea1057e0f7815f0621409e36c852d07361bcc7bccf19036d3db60368f6c8cf305f42a084e08ce70eb47bc4623882616642f546218cf215b4339456b8c4615ac31050258b4e0802811c4b70a15408604e80cca03f0e94199457b8af6008280bd0171dd540762b4856b0c75406e2cf84550c4540663d488049ebb167c7ae41e383a200bc14281e2a02f3bc435f8ec2a02b027408240d1813a0342809c6410ce940460ed82278b92089a807c39f1efd4036290852307d1402e42387a786b61ecc3d35009864a210c3ccc82b0f31401e2e086f90d614016148829704d2033a801c09d019d40060d180ce9fff127c326481d905e20727fec1dd04d200827fdc6f90c753c0e18d820c9d9b3c0c35f8ecc903f205440f4ff985c20dc27fbc6bb1d913fd61b5828e9fe7076c2e2857c9fe308347f7c7b10e613fb602e8fc89fd73fac4b5865312c53fae32a8657134d3fa603a87718ee23f9e41787328f1720943c54fe58bae3f8e1058fe18f621ff27efc82d0f0d3f7641687309fb7099c15a4d179b220bdc68b4fd9895e3f5e41b87cd90561f327eac03f07cd20ce2be86dd0c8e142a371c51f0dc61c9e419872710531fa42a746e38a3e1b8a394c72910510f261dc83c89fa713dc28484589fa307440f146e38dae1b8a372c6d706fe1b927e6c6dd1f993f3e1dc858507f60f227e6c6430a153f2e17b8587006607927e4c267014604127e3c17d0a8206fa06bc547075e1c02069c0d30022035a7e2c525079e11627e1c6db0a7e1aac37f4fc187461b6c34787070dfd139e1c186110dd110f63f787f10f5d10ee21d84e708793efe1d187009f7b134c3eac7d50ecd1c7602483e28e37003438e871a9f77154437a8fb9907a1f9a7dbc3ad0e053ed62cc83e09f67166c12785ee9f6316b42ed4faf8b0e078a7d6c33709c20b8424e8160897312d425c850a9f5715240e742a981460aa40824fa985d20dc27d3c52508b93e9633586ce9f4710347d0c5bd07ed3e7e17083349f3b3e443ce47038db61c0a3cfc8150f3d3e6e0ec804b00413e6624e850a9f2f1494285480f905a203a67bccf719ea142a7cacf910ffd3e4e2d3804b07c91eee3f287ba9f2320bc3b8477782760dc2392c7250eed029e0d180a69f1f148c20f848908b10c1618285a50c8a19da7c5c1eb00413e162358f8a8ec73e143b14f8d8c4a0aea397c7630e5e1f9c2a84f8b88d20aea7c4c6db044e17142e487029f0f076c1134f85907e1f9a7c1c15502b600827c0c1031eff099c15d4f7d8a4a13027bdcf690aa13de636d85430c721c027bbc1db0b96089a7bac523092611627b9c7b70e8320943a047b98f721d2e40a874a901320944044f718c8219ba7b7c82f0f693db62e582248fa320fc3e84f6b8eb21fa27b4cf1f0fd11f5e3f887d68fab1ca43ea4f678f761f943ba4f658bd2106a7b1c2671e6d3d861c7839916893d7e32a837f0dcd3d762fe861c9eb7099c15b4f598b7617aa7abc2670c323d560f682908beb15a435845f38be615a42fa4f53851e0dc40f082db06013d4639588389e9f02a47a6c6091e853d2e2e086b09e93057c1ed84c89e8f20f44184f3d86fa3cf27a2c1dd03be0dc27a1c26705253d06211850a9e7f0b4c4c94f278dae3c9a79ec6d70a3e19543734f3b9e520eca79cc7ad0eb320d43ac4f3783d20a3a79ac49b09613cce06581f505293cc60a2864f09853cbe1708f2d84ce0dc2795c51f03513ca678f87ac9e4f147c3734f258b460f9a3d8c82d0ef11cb639687b09e4712742614f2183de096a78fc83510653c763d58f1b907e1d8a78cc8450ed71fc43b5483d907e20f23afc83d107e1eaa395c72b0ebd3c5e28a837703511556297838d036d154e2aa84e30aa5) (ReplayFast.packedGroup 6 0x167433891698aee186a8b3c1630cf60cda8b2c20f056907ee2cd81fa8ed31d1c3b451638b2600ba844c411211141362cc904c9f3b447c17c8f9ca2c3165c8aa507b80a241ea888d1110ee201e283ac59920e9457e08d8078a2bb3fe433a515b8ac2082a09dc13b05d9438e03290e2a2b300a408a8fe9227d455e2d885870bad45562dc86cb0bd9454e40185d6a17712b485d483580ca20d28a8c099040e0396072914f82ca1c6a8a6c7310f621f928a5c73b00f14526022845307c944de2d39136a28f08f42c882fd00e61dc40f2514588120f9a322c64505d9450e8198072860f011c2d2830703fd450602283e2a27f161c017513d8b4e012c1f446058f160b5a139c60504e544ee285813d095144062c385ad220200ba89cc11500f144de02583e6a26b0a9c2305133880e1122898c5d7225f200c8198078a25b16642098448a133012484c4449808a1122895c27f05ad43de12790f688e7166488a446f88de11ca820c5b5208144a60909020a24f120c3e48734a23f0be488f51258b2e1b2c2f55123885644862c983c8a23f16440f2511d82ba0c3288dc4210c0d446617083369f3b3e741a9511780d243da88ac40907c9444e2e582228e7b1cf405e402f805e09fc7e85111806a0bdc0f2420d80b60c64106510f8b4a07fa886c2e1074a0cda885c2471591442627784e0a20f166c882c5bd0bdd440e0bb8142a2033e443ff85d6a1ff127482950fd85ee3f2c1aacf9d06a943ee1738336a1f316e42f550f78b7e166c87ac225044607fc79781fca1e7169c0ff50f186be0a4a877c061012943b62d381fca1d700f40fc50e98a7a4182873c061082202527fbc5b11fed11862d882390415116e22d84f308c143962e580f50445438e15985c51f0d20d61598834a1c3129c3248142a1bf1f9c2a750dd8a9e1e4c3f450db85c20c2286cc5c90445435e1748ffea1ab0aac1b850d384de15f2075c4f90a0211da074c0eb000a03a2868c2a30c55433e25e83e8a19b15c430d50cb8a8a06fa864cfe3086617727b9c58b013200c414180bd1ee60f22863c4311f9d17762ee8482a07f1b2c81f50c5883e115a861c3a906e1418e02d9062a18314842604ff79fee3fc285fc157028542f62c186bf0bb13f8e0188fe2a177163c1e550b98a8a0e9c0df50b7853e082a38fc71f01cd42d601f90b38b320f92747c29f1d1d42c63fe85d4a0cf419c10350af88ee42b620f80a1019d42ae128805f012942a64bc816b13551c7e3a2871ea14f13042808458a14b107c22c45dd8f921eda2edc5dd0ac2176a851c7c9090542862cf9094907f20fc7495099897a3c92844c0611f41420e2dc85eea08b151c0df502b8846029a811c5950bdd3fde7f08fe49fe3016414f85b104153f962c285d69fc710cc7e74faf8da619043684f898b061afc2ee4f5f8b3e0f927a4c42700413a3e073902b041520fe123822f1d1d20d62e28222905f16042ea482d8e960032415c5f70fe920962e583f6903714542a74815846a3fc23fdc5b11fc91fe62c090988fef16c47f147f18b82408a3f7c1db1f111f9602890828fc70154822456380b6158a3f0c6b91fed07460e88fae89cf1b5c27347df8a4a3d22375c6d70dd5079e0e881e683cb07440f243c787720f1a1e6c3b90799081e0e982068417074c105420983a60822378c6d90de11bde36c86f68de71b6437946ef8db21bba3eec6d71ebd1b9e36b86e68dd31b5c37446f58db21bd23d9c6c521111db63d9876c8ec31ecc3b047a38fe21e8a3d4c7f10fdd1cee3d4873a8f231f943c847238fca1c8a3a9c7e50ea51f1640d87c48f7f206c3df474790361d1a3cac82b0f291e4e41a87928f1f20d43c747a5907e1e923cbc83f0f2d1c8640a8720883b209420e47c9904a1f223c2c82f0f091cfe417873e8e3320b438c45678ff6159a3edc7f90acd1f0e3fb856689db1f8c27647c18fbe13b23d2c7db09d91e8e3f084ec8f271f74276441d8f8210723c8c7c308390d6e3d2835a8f1f1e8c1ad42df8f260b7a3c2c78f05bd1c863c882de84cb1e14132400d8e42003238fc71f00191c6638c800c8e471c8c006503f8b3a40fa84fc5770c3940960ec90249fff1b747ff41e38b1a078a7e3c19f1f8d3f2e1218fca9f7f1b6c7df4fb38b7e3eca154c0650551050e0d081428c9b1b74326427383ba09ca37ec6db0df91bfe36d86fe8e031b6c380422383b6088a110c1db044108060ec820083ff07640ff41fb83b207ea0fec1d903f9087e0ed821e8c0f1b7c30342ed83be0bb20fcc1d903f106fe0cf81be9e4f0e1479350558a86415283ec5c720f93f0e1d48fc281af1b6c06b4f7780da3dda224c44907c942761b2835f066941760b98020a05313cc23b477f80b6074c82e877f20513f961198fe4a13717f430d50578b3e415a797c3a51e5d1e0e3d48782a133091c2eb5063846e418a84bc42308b93f8e11981d31f620a847f15095883e1172198c5c106613f960e982a11fc9424e7f085d6a12314fc7db508f9f9a142c0a084a8a11b04f42855023a0861aba25dc4bb2045422e0e982a704150f2e1dc83ca841b074c106506383a616c483143318df21aba113c06903b60cc411350898b3a3dc2001c00300e9009e0138076a10f03ec010504183a64102842c5c307ed3db60ed83311ed9420e2d89044a1030284285507f8b0a16b42eb4fdd8bfe)) (q (ReplayFast.packedGroup 6 0x320c08a836b0526351491285f7199a142427b81a3033e172c7c38d1b0e661cd4403878b0f92492416c82d719b20e2c082812908ba3a6c21a848513b61854289924d8a5e480a68dd139022a008c1fc807300a6346c0c18824a477320c11492310492088c2df8d40a2032b4c3fa9101045248c411e823f044616fc64e51018b1a3314569836b052635143fa92250bee33340d1819f03c61dcc404878b0c26492421a9101192648ec63c5101998a0dac1498d450fea48942fb8ccd0b1a078c3b988090c2610d43c592490eea045416b82d905424934880924f2465440608a8ccd1a8a008c9288f7724a60fe420491011b71494e8198825030601cc0298d20a4a30dac149924f928604a41d8836106ce123c24888251eee476c3898cfaa49b068c0cf8cdb1aba48ee09481049a2341ec6554ad386d60a4c6a287f5244a33345698cb1247608a411f822b1992344465a523b8b1a00fc2fb80231fa21dcc4048613246648b465582a30112293a916c1a3033e48b2569c4f70a12351401f845f06d60a4c3fa92250bee33340d1819f24762b4c2c681e30ee620243c588230c2648cc924922d19c54926151810b05ad2b4e01f81a3033e34dc21b8ad314b20a8c042810519b148ee01f9249247634da924c229007e08fc1159249086e367c6888d58a4932b4c1649245810624f2912cccd0a1213dc6688d49248a4924650803f08be369421b8a59047e08ac9125249a48a33440118115047a24840f187730eea1d04924524b886e2962924d03319a20454924812920f633d2924d24b19a149162c68cd1004608a40f187730eea1d0481987bb249200fc6508115248a492e6de843524954916114850909fe13dc282907b2489492e05e800500e5492666880230a1213dc0cf845f1b4a10dc56989db079249240448ca0a493142427f84f70a0a04541fe80bd1b7a0384922c46b19ed1fd66a2836b052614240d084f70a0a068c7cd803d008e117c3fa8da519a232846898437050649140f78ae3248f053c2608b12a48b29641188249244b35ac6ef8d118b7e088a3fac4f70a12068c0d08f9b08be351401e836b052617dc688922518ea1fd48898cb48feb08c43fa52258506489491dc437162948961418c8f244a356411185bf1b3e092452f5225854208c45274d11808e00f401181ef244a344491d4fdf854216d402a82d71fbe082a91dc1a303423e6c6cc5019a03244e2688c283086e162c4118ad315c6202c15087bb07920f340a78d0318fa093c1ff8d10a44b08a42fb803d034606847cd8023197a31d42c587f5196a093c65c8cc907fe16b491287f919821ffc7b790c68feb0a842da80550fea082a6a2d23d1a89489e03a90191fc935161b58293199a06840d1923a999b35149138ccc9a8b09fc1418d44a487490c151829f1ad5490e28484ff09ee141466d82a119ed49060d1819f0916041291fcd59053e338a91ec1a1034648da91dc889004148e67f78074a46f07640105235871a0eca919d233086a10c465e5233998210dc6ca5231a46208ac11e8c86a46334c41188c82a45f48bc11f82331a6148be6a0822b1ac948b60938104a457076c01052298342068c43f8020a44f0a046585225834606847cd8cbd004600f463a83ff0bae200c8199223a0f611ac6555221817606aa90fc20f04b948760ae819ca437167c2ce84bea433144c79d86e8a42f1b7c301850aa42b07740ed82b4831b061c0c68020a42714b436c85150f25484613682baa41f14b48bb8fb90a9d483628a91fea2ef0e548bb520b8a2a47fc904cf6b0a9d481e28a91ff240b3dac2a844fb8a0213ec2705203837248063b1854ea3ff0e0405981aaa3fb107c22f4ee387fa0fec7154ed99db238742008ee2a05f40bc18451fb8b4a08028fcc21104a947de31c82b8a3eb0eb415ec6970a7e1bfa15cc2bd06be0ae28f9c53d23e305dc27051ef8d2e41528f6c20f0671476e35591da97732ee45c4834716e52ee61a6833f177147ae10791e9a13a0ada8f3c3ad0e01479678f917ea3c7195432b8c1a8443172411051e18a261f728efc4a502854776032821ea3b7060c19b51d9873614d437a4fbf8a7e3efa8ebc427014d465e0a29196a08715cc82151d58c8e12a27c6c0d91f19474e34c86fea2ef14b48bb44e78a36139a8e8c2110041473e21380ef014d473610c901ea33b14c48ce51cb8c9e3c9a8e4c38f0de5471e41d917e8fe30ccc19a81830fe147161bf865d0dcd470e0f482e3061146e606291b8a37f099c07a8639237d470613391bf875a0aea8dec835067146ee17081e9061146e605f8020a36f07a412a51b585c20c328d9c4fb08b946c62cf83e6a35f19ec0b18338a35b14d48bc51ab8a0211728d4c15d0985469e10183228f331e643b351a58b460f928d1c5c50441468641e86f4a33f12840a147cf8ec21f3a8cec67d0de5466e0f4830aa3330fcc2be51978c9e0c328cac2050645464e0328020970b194c32a8b84a3231ea42a5518f87361bcc78c81b8a31b02a40f0828ea31702a48c4c6090525461e1b28290a30b127425f518386be0a428c0c5170ca61b9a8bfc6531e4d210e7a386e68d871b0c3948842a2fb0e7c15d517b8d161bca8bcc39522ef19fc3795175a2ea10e20d6c14f035945d63e2875ca2e71f7457447d78fae21128b8c28f22df09ac30d516d898612fc0248f5ea2d7) (q (ReplayFast.packedGroup 6 0x10046ca480d99260fec647480b901600be0178c97080236ca405c80b101a33146e7846b049234ec675827f227e1fd4924480d901631d46508c8304fe08fc89f87730f1649242358c78901700bc1b58361101631d4650846b18f20aec08582a3101a08a41199113190d20360d181a103b2008453b895703d62b5c05d848b16ad202e0d181a11f36076412483ff197a00842358675808e342408a80251b4a0dac1b082bb19c6026402882a3113a29dc44c81ef166a051c38d873300e500be4068c97101600bc33a81a303423e6c12491392066200c666cdcf20fe366249ec05119d52036234880a8ceb068c0d08f9b197a00ac2c28674805f202c64b802f1962161c0148675849211a466885ad0cea175a405ccc50a1213dc0d181a1101a3e6c22c80050b42076464b879f0492008440585fd0c3e07ac0f1892e9017142427b81a3034220347cd8459192e1e7c2e6880b1b32106c2198c149017068c0d08f9b10163652406cc97005f00bc69d480b8492406483f90c91b791e7e08d811519811cfe087811519551cde11f913e8ceb200c819922300f244e408d8cc08c4717f47f9458d8b3e12122bdc1a1034615ea242c44707c90b660d081a320b5079e18d8a7e82530464219893c800b372c6a2836b052604a4002850509ee00fc01d84c10a12117c01e8cc50506079c21b8b131a1a0d9c16c41e7807e0a0c2348d9524660464922400582520014662846903cd02f604c810b0179079e141836b0526142427b81e685b3053c1848ae283cf117464984351629001609480051a8a008c0d081a308d2330408d81e71f3632f4919858b07fa17741e441e7800a04a46a280231962163411e81e70eea40cc23a8d1083cf33347e88cb0800b04a423480050252351401181e7086a48cc6dc804b04923a6c89f8775206611d483d8ce683cf142427b845d022a0a0c037812906d60a4c49e81e388ea04ca017c23d227e1dd48199138800b04a46a281e305b208f42c6802f0eea40cc3b98741022a0a0c0118073000a014405e843503cd0b66234812883cf11d467341e3822a0a0c6a2802306d60a4c28481a109ee14140d181e303ce08a416c8f9b008e166c0f7845f090a188c21b8d7b1ab2015403987310f623c0c6d686410d8e130433a462395c613dc28292471a19121627b850908be1414263848515c62c5c589865d029e3452242c4371af636a468482fb15d10b66037825483f71ed403a41e783c60a0c037836b0526079c9188a5e83cf04a46a2836b052614240d084f703463e6c023859b03f6117c0f382831aaa35ec118924a83cf0a0c1b382450909078e14181291a8a0dac1498509034213dc1b381a303ce09140f182d91f36011c2cd81fb08be12161868a5922aa10dc6d842d98b72088c14c8225106a091408a828306ce336468d8d5101321cd48b082d90f160c2c53082d5069a29420f1c1e7025216e408a828300de351401184f70a0a093c23a8cd903c61cdc04c84850e661cfc05e842b086e34dc02485990826188c7da8ff30cc2130a39bc1e7025216e408a828300de35140118cd903c6026424287330e7e02f421b8d370c460b643188f86890b0914011907a85b31adc12281150506008c1898d1b0e661cdc39f879f017a10dc69b804919fe0d4c17d8d510d96352a0f3c1e7049e34ca0f3c129022a06840d188351a663e6c7d983f919be35ec21b8f7283c70dac149850909ee11740998e9b086a24f2094c1e303ce091465c84f70a1235141b583610252078c0f3823d048a0b6422f82bb05260454242828301ea24f2392c80b0f760f2216cc04b1a65079e0f18d4503ce0b641df87390c2b08ec64542d983ce31d4141836b05260d8409482bb0a1213dc22f8c8f086e03d47ef893c83cf0dac1b08129057604946a2803f03c60b640f38739047635ea0f3c36b06c204a46a2803d199a13dc284803f08be00ec0f180230526079c6588437127a04647c28e9a83cf08ec0f384371971079e2c585f70c26202c40687bb0e4a0f340f3814f1a090b66880823b1b19078e1b5812905323514011829305b2078c30a8739050216347e8877310124894650803f1b49489639c858d05020dac1b085f70c263f7c01f8f8524653f7e1b58361244918561b582930532078c1b082bb0a1213dc1df845f0c2a3f7c912cc7502323e146494fdf89ee14241df845f007a33347ef8cb0a203328401e8d488c2b162c01182811fa21dcc404861519a232847efc4370112296230ac58b077e17dc242861283c7008c30a81e318ea00fc01e8cbd199a32c42c582d71fa21fd67c8878883c70a0c16b8789100e3e4441181e30e731ce4025803f19051ce6647803d1a6d185628484f719a23284141803f08be369421b8a59010a24f216cc36b06c204a415d82991a8a008c30a8ccd05b216347e887730f160b5c1b583610e7118561b5836102520aec6a286150e73046c08a8f85198118560d181a11f360a6401186151fbe1ce43fa4fdf9fbe01d230ac1a303423e6c30a80791fbf1cd43c582d70506331230ac0050c2a1fd2569c46b1b791fd665e83fd08d6330230ac28305ae1e2439f80bd090b11ac91942d980463334658811505ae1e243c6873f206601cc00280bd086a11ac74d41299a8a0dac14987f5199a48945698cc52202320c08a923b02523f7c69841298fea2b4c880923b198a) (ReplayFast.packedGroup 6 0x106601e8d3a811b00bc650803d011a091c11f8d32811b371c043c085005e00142ca84192209021601780050cea0214043808d1b7209443cf408d805e19d40ed81a1034631f40438cc10cea0214046883519ce042c01781db1fee365400285fd0a1213dc22c836b0a0a0a3c6c68e9b047e202c52c803b1242295c1e0861f14b616742634087805e19d40ed81a10346021c094c0890041021e09480050cea142427b802f03b63fdc22c80850f3e021c08c836b0342068c010803d051e1774864803d1a3634144908a568bbb0fec68d8d0514bd04a60028675010a1e7c6e340878cea0214002808d010e1e7c66440878cea02140468835005e076c0d081a318fa076c7fb8cbd07f632ac08981a103460084658823f007632b4658836719720c2417b8a83010e2492046c02f0cea076c0448ca0810b00bc33a81db1fee068449d85dd045209346d98085196233246688cbd197200dc2c383fb20fe1ffc7b78f91079607947e584ab05de32b401d8160810b00bc33a81db1fee24ec2ee824d1b660dac147850909ee116408c824d03b63fdc28481a109fe068c0cf8021010a02344958477020a0a643fa812907f635022eec93b0a1213dc017867503b63fdc22c836b0342068c2ee895b198236e48898021053200f41478e9b047e1cdc52c8773016a18124adc02f0cea076c0d081a318fa00bc33a893b0bba142427b81db1fee11641b58361051e444c14c82bb198a04643fa80f502511fd66cf8d371a0a256c3fa87369a0b367c11f8d368bbb34146c681db1fee346c2ee83fb1fc733246a0c27f1a8117760ed8ff71a3606840d180210046331408c827f086635042ee8fce927700bc33a80050b2a09442df893b04493636660827f1d35346e6c68cbc92770d841b39089082217c449ac1830f771a7c19b46758cea252c33a8125005d19d61b58d1b051e19d40178005127624d49218fdf203209fc82d87370eea1eec8728fe3247d43964448ff6a0b733bc14f8d64a03334c414f8cd89fbf17f44c8c5950c3924d61b58d1b051e001449a856f0af2187249ac675127604641b0836b056a346c147802f000a14240d084f703463fdc22c899100423f7c917893504fe34dc1fd8d40926b24d40428a4e9fbf142427f8fde9fef06840d1803f0041264633a893b02320d841b582b51a360a3c01780050a12068427f84f7034611640108991245e3f7e03d847693232484495808514d924ee1b58d1b051e19d401780050a12068427f84f7034632d46558cb1045611dc4c88021007e116465e893b00f63fdc6644991805e19d41b0836b056a346c6588cb5045632ac089829f10ee023c427493b8a1213dc22c8cbd00f60fec664492b932202ec49d4921811a021c49580bb1241363613f8d369a3700bc682c1a10346327233ac02f0342068c33a8c9d83b231f601e80208ceb19d46ae8cc1005e0dac1b0828f1d3609fc1158125056a339c14f8a4f010a48a233accc11296339c085867492970dac1b081a3033e041444ec475056d202e0d081a310ea0082371c28f0c3d19d66ae8cc1005e0dac0d0836103460ad4673829f109e008401e828f1d3609fc49a41e384aa17ba017c02f1b8e078c371800506d6165433a85fd0f3e093c147861c8f3f16542fe85cb0a1213dc82684590c351cd66cc83fd1b6519d666286e31b661b8c64b879f0a1213dc39a8459034606840f181db004200144058d7b048a2274127867521ca24ba44ec36b051e15aa405c36b0866202c55a824f051e34ec13f8b148e7314d48c747358dc6078c1b581a303423e6c14787350f3e331427f850908ee102441281a30342076c01080490e721e2e7bb87458306067239cc0f5034606847cd894304fe34ea39ac1a30342076c01080491f360efc63a873904fe31f41b38c8b06120bdc57441e3992e3dcc662874503c616f439a83f9004a1b8c3cf850909ee11643c5889d0ef2252a4add12b1a6d252e6ae83fd1ab11de602a8779208122766de83fd1b491e2e002859506d606840d185fd0c3e17bc14781eb246d1d16371879f03c600142ca850909ee1cd422c909b004a1d1402a80750e621ec48208dce8e8b35746ac8433224e01e239ac1e30342068c7cd85bd04aa41320f1c6e3005e0dac0d081a3199232746dc8d65022a08c439a8ddf0e8a367c7cd828f1a82096413f81e312411d1639a8ddf00aa08c408a802508660ff403a87330e623dbc3d883c90ac21f8c44e473580aa08c408a80250342068c15090410efa1e043c5903305ae01d413f83fd1a823e6c6cf46e3805e1b8c64e836b08d20d8423582bb1296332467780991bbe0a8c0288115004a039c3a2873520f5252e114823122263592371c5bd06d61b8c14780050b2a07640d081a3081a00840f585ee8e7f00940158cbc8dc7325c371846b0e7d1b8e234836b06c21b8c23582ba8dc711a40028d05192e346c24385950c1206841b084f70a0a068c0cf92411b1a3f7c80c92431ee6213c4878923004216f41db8255091244940f78955097e256c4a5852f12a61974371501986c20d9c2df8f870bd60edc364833703063e8a7efc48b1a353dce11882451aa9363668d848b1aa3255c4c48d458586250a68dc56b0009344611e82451a653416223856a994306840d18020991f00a40128cb0913b11d4677480b848a360a017c80b08d200ba406c80d07fe)))) (q (q (ReplayFast.packedGroup 6 0x256c0838a4f00ea35648a68ce280ef0f2c07386151b96068c1df80770fca003c027806712b6113c234895101aa041c13a828d00ea206480c893c92b7256c6ae47e580ee0f2c3f28ad388d2357402a861508d211d44adcce7021e31d23f2c0770b0a0efc1e580e70c2a074492187e500a224f40878074927b1cc481987b1100611844ad47e599b61f943a0c0550ff5074603780d912961f9408381230b5a357402a874080ef0f2c0738c871942041c41680430c2a372c0878ad30ffe200c7b78f912066323c03b80d3127a09d423581d11d35328623a8469193b043c6734c8781ce20b402083cb0c2a44bc6438d0b20fe11a46894c878c2a20b40738043225e0f2c6e580790e663dbc7c88c8f2176321c2fe84691d3637040e8859d2091321e416804300de0dac1b08c870576097c3024c8781b22b4e83f87e58a1213fc27b850515a633da1e5c0e70c2a32843f28045193a046c1e58475225e33322d7cd370b0e36942d691308797011408d8043008218546e583cb1a6e3424671858700a201d439990331f22200c0f285d705fa16bc2d68da91b5a32b46d243cb8236010c02086150796452c3de43cb8c2a321c30a912f1f2216141e584ab0c2a372c7f285db0b5e1adc6588cff1a32079417786571a2a16748094cb18c2a176c35b8fe50b5e41fc7c88585079612ac6e590bb1962079417786211ba532c66a48d4f1a9632b62fe86410b3a3fca64ec11b0c2a01e407387e5008601040228015194218548198803193a32b481988030e663dbc30a8dcb1ab2256c68185fd0b8642ec7f28d6f0b5e16746b986410af932b630a90331006455a64ecd371a6231f62c285b10bad1f9665080e70c2a372c0d081a3105a32742158455023632b465880750e661cc47b787b11f9e34dc6ac81d90fca00840338c7c996306840d1804f00aa00840ec8d30995b039c6508c9d023620b4037861503c20964658807500a232b403a4cb19b96115421586150e6640cc7b788031f9e455c6ac4cad8342068c02780550042336c0908848993b20b465080e70c2a068c06a900104ea041c64e81d10eea40cc03a805500a2048466d4c9da002041c6e581a301aa0a3413a882d0c2a34c402a85b1017601d46a4873120661ec440187e51fca3272650c0e700de372c0d18023005600a44168a6b08aa03541468d3a993b11d463e4a6b94d634da647c42b138231fa643c73300f1320e13a80d498ff113c22a8d9498fb068c6718cd908aa31e614680d498eb453403a4a6b84ba296a4e0c5850791248e2fe8ffa81cf0214002806f0c2a01b403380e704b2248c099892e924701bc002806d01ce09641b0806706d60ad4027800f0c2a372c2348a4f124635946988cb513823562527c4070b19248e002804f1246377c6a48cd11b4a27061ff91589247323c7fa8005009e02148208781206601d449182a7149e346c1ff8fe281cf0014036806f04ba039a4adcd651ad641fc6ac454d880e1532491ccef07fe338a2a6c4471f25039e002806700da0214037861501ce416c921854d00ce0fbc234813312511536921840108d2357414f8ce681cf0d84002806706d601b415a804f010a01bc0cf8923138204cc247848b092211e47c98a6f14ea1cfc28e852f0a9a1fa43ac852f0a3a248c0398731039241c45358377071a06ac90180af01cd18566e5808792b608a430a8a5b000a021c0368f7294b7010c52d461592b6344430a8c82801300240b74a5b8b420a340fe495b92b608a452b841121de2966095807d0009256e4ad8a57801e00e4002495b94ae361c4ad822f1ac9295e4ad8247046635524adc1a10346076c02f802092a3113c80044858342068c242493b8342068c2bc8020925708c414f831920f63fbc103492586d6068c06780d300860a42490c12d10f300e404a482d8342068c0ed806d00412036148880c9033164c01b8fe91fa1203628484f70346034c066804508ad202e12580788feb010c91e479f853e25423b9c53503711d0640692271b291cde6de90411ab91b8e28f83850dd119d678e83b28c3f0ffc6cc460580da444a2eec5dd0c0a04240868c928c0b31d40888cc08bbb31e4655811719cd04a61d881ce817b0a8459f4087800a021c0338c7881770a8440c9040810f0014036806b06c203641b582b5190e0a7c0438c7f190e0d841b38c8b066608bc18c8a68811b20b40a84087845200140368c8700d631d404c8085009e322c14f8c7f0632419a042c02f010a042c0878c74810b0014042806719550216017811518f2019c002402f80c20016002802f010a0234043836b017a0a3c0f582d903da07642bd80bb0c2e15f205ec02f0342068c64e8005005e021404680870342068c30280bd1a3604c44268128817b3314018802f010a00140468087045202ec69d842b22c609fc3b98741017a1772302ccc502161776042846b19d502ee0428005005e02ec0468089010d02ee0d081a3017612162b78020817706840d180bb0041106602c8e8e817700141b581d90af21b8a046c59f007e10542424087810e0214017836b06c202340ec81db051e48bc43a80bb04fe1064916846d056d10660ed8cb506c24854655829f10ed02ee0ec8cb1017602cc43c848b10910236046836b005e328401e828f083200ec686850509ee00ec260803d0bba09fc66245dd86ce296c0a7830914a1) (ReplayFast.packedGroup 6 0x2546295881a9297331c662850a927b063c85c49218a4612242af48959f7a06da18fc83d0de20c7c3aa48938a8e0ebc381817b237a1022448c47709e6157a046c099005a023242cc54f10333ee43794815874a45923f2c66b23511f8e0bd83a706651e7e1b2877983d20a423a0c2b7057602748c9473fa30e0c2a39bc1e9230e466a39ac37923011cc628f81aa8c2b18cc34a86fc8b5f107c244845c8b2706ac2c6c76110761ba22bdc6970d99104e209847689ff012425d91b088c318b42be44518e5e06e2221c0b50355104e0339014881b198c2be432f8d2a0cba204c3af20890f1e22184510a150cc62ce862285b3048481a41fb80aa11820f1c40f1241039e02490ce81cb422429e84110b323f5485a8525093a41ca06ac5990812445403683e71f420206292841f21fd01ee2ce903c80ef424c1054027804e325c52c8a570342068c040922b0102252c30a81e307f2372c52b8081000a01dc0739001085611540d180cd04ea01ec0d0885f004101ee06a80e500f5020604081e3805e295c0f1806105b1078e6e58a5701ce078c0308095105a095a072c59301c9078e52b90011b96068c06686170c3201dc2f58a57215614241b584ff06c2141403083f712960ad423b863b0d2e07460cc84e081cf068c14680cc81cb00dc20940d59b2a044c671407b9d36044c66c4077825a2542027c0370b263f42013c02700ee372c284836b09fe0d84416807b000a019c15a858d08ee009c4168d610c2a01dc013882d00f60214002806b00ce372c1b0836b056a16343a080d5009e348c4958d8281ab336c3bc8cf480f7009c41680d500ce01ea06ac0d507f2372c82b80e508d21cd2072c50909fe11dc6e5802703a103560138dcb00ee18541b581a106c2068c06a8741105a103423582b508d2490c4498021009e01ac0e8836106d60ad49218891112a0d9c04280750e661cc43d8907101ce410465a8cdb1a3a03941998b3a81cf142427f84f70a0a33446b58cf722a234a206ac73f004e20b41e3807b004e20b406a805500a2336a06ac361004e20b41b582b50b5e068c0d083c7004207642bd873f00ee372c82c86150e6e03546718d591a6e0a7c014889310ee01d41f585e90e6236c43d88331216e16dc6d640d583b201dc6e59059004e20b430a802b00ea1ccc3988f6f0f62039c06a842b22420f2480c915a81ab1854013882d00ee372c82c81d901ce00ac03a87310f620d841b582b50b7a165403781a301aa09d40f1881907d6406443b820b040e17a42db83130d66353a073c1a31a6207ec0738818878f1cfc03b8dcb20b2009c416861506d60d840d1804f00d6019c2d782b50b1a490c39b828d01aa10ac3f1802b00ea1ccc3988f6f0f620f1c1e4879f0956158481f820b1aed1f8e68f8d591b4a35ec2da88148f3f00ac1e485610b1e082c6b7458d803616f42ca85fd0c7615f41f7858d0bd51cde2d787e30f3e365439b802b24711f8e0d18d491b4a00a440c807504ea1ccc06a8f6f22451e7e0d1879f04ea035421581fb2082428c3be41fb9a62356401481fb22411e7e05d8d311032356239fc615004e001404287e50fc6013c6e580770b2a01bc1b58361105a01ac0339115056a04cc39f80750e661e7c65a8caf195624ac65c479f86ce0d84199819f0f3e356468e8cdb077210cc04c8859122a453c4b9479f92b624f468f879f19ad256e6bd8cdf0f3f10cc3cf493d86c20d9c18c892b0666338c21989728fcb013c660882d00d6019c0128d5d1a42339c4958d7e8fc73f4c002801b010a009c6e580770b2a01bc1b583610fc616f44168067056a04cc4a792430bfa18ec2be858d20951f8e7e9840900ed1d06014802b03460f2c39f8d37089e31e22d7c11b1939039604c80e48b1b13fc1b083670a0a1a3c37f91250c99104e1e48f671fa10f2e209858c81cf10ac6414027801e001403b806f1b96039c10183cb004d01ee090894a804f01542de80430082011401180151b96165430a87350b5e009c67f8d0b023601d440c87330e6209d47b787b122424104215807b1a25009e022873500aa010c01186151b96009c39987311ede1ec48208db302361d041e48d3b1b9e10ac40c827500f51d060218dcb0b2635242ca85fd0c3f186c065861c8b5f1cd402a86151b96342469b8d950236009c3bc91470e6236946d487b10bfa15f43208dad0b6e1f8c23a8ce281cf01dc2de800f1b9616541b584ff06c214146b080e7081a3e8c7c285eb1eee1a7c0c184e081cf039c08d8db281cf003c002804301ce011430a85af1b3234ec6c18593222116be073800f000a010c0208cff008a34242c9802300ee18546e5850909fe01e43998f6f1f2244847e8842b04ea01ec069812108ed0f2e2de800f000a010c20682552045039e6b08077001e0fe47d085bd000a01146e5859506d60d841b387351f0a17ac49a8f7680ef372c073807707f2415c30f8dc683a304bc4a840779b8e039c0378dcb03460f2c03b8023005600a44168c7f14d603544ad828d1d3501de1e580e700ee0744569882d008a11a46ca41d181ce0f2c03b861503a220b402280431b2a16bc087846b19c5074607383cb00ee1f9430a8dcb0342068c0e88f9b12b63a6c6de8d5d0b0e1d020e8cd5903a20154671810f127a01d24adc59f226524f6921893c8fcb372c63f8615001e013c03680672002)) (q (ReplayFast.packedGroup 6 0x147c1c2875710623cac39891cb0dd20514054830d0c120d9414952558b761c0a929cfc9202a0a4a928cb63249f0b24560524b8cfe1ce2924c7590e61491e184924586ca0a3a921c1e9007600e48de524183ee165c185522f85c248ba91fc5bb0d61471e1c28f2b0ec2471a91ec05d012a0044082523b8952142a30ac5430c2a11843804f798a660e6c63f816b1ef148e61cc919ca46f0c0c1b85233828a06727a4c5451f9e06fc23b81791e9148c63958730a45f43b46825105870a4412916c039051d48ae08182b4a453041c79790670346009c04280210c12032c492522780c63f2278cc267056a3d6c06c86251e321dca912c1f70e7d486615d82b50b8a476e02f8224a2cb066c1844dcb873e099c79b81e91b96459490c4dcb83d2099c1488609004e095c7ad85e50bc217f48ed86dd1b9545961338f37007207a4148821303360c248b285fd14ad488e01080c30c3548861fc85d8a433097c365919b06220b94171804123b61d028f9c6dd0af947be12f825700be40428edc1e90bca1784365857d0bfa1cfa78ccf1923b1471634f818f066d46f679b91b386ca0c228d4c51b086a1ba2685c2e121da3cbc36e8d0a8fdf151c1d787eea32f0de437351938d561c0a8c7c1951675342e1708f2f074a1b7c685518b8a7a20928bdc66b22cf05741885165a17210341884d099a120c228b1c1e9052d3ede31a8fb6a2c319a40f883109ba709bc6e9515b884a18b4303515996ca28f48268c56a2af41546cc85c9056d45560f783089f7707bc1884d5d9aba31923f7c7ef1f7635623f1c20f0fc545460ac8308a29f0ddc2214d5d9aba35828a6ccdf0041451e88b81cea27f17a436951399a76211a52bc35d06ca295a89acf79190d44c66439167036d44ae278850108bd42de0ae82e3216d449e0cc8409039d448e0ef8dce9abb3ef413383791ab943961c790e4a243065c12a4f8da3b23e343b9511782fa2cea88acffb039d35766a78d5d1e6e182428f80a90b25444e78f87590a3e3d3e3988f4f0dd1444627791b29d1f18e474751059e3e1d6428f8c9d0e621ba41b2918aa2031b7c1358370a1db07dc334830a9b0714d46c150e5906220ec871cc751a75434e0bc905c8877182421d50cf80ba0252864cd1316453f8e7f18b62a177198c18650b983ee19a418850b782e6467a7e7c0ff1f9d42d60f48256a15b041c0e750a381523e9a850c51f0dd1424e16d87549a8b35144ad5091872e06e2843c101210d419e0d082e31e5903f628f8385209206a207bc0fd01ed416e0fa8159062141667588e8506323b1a826c0df072e34ca825c2c9169141267a88f26a033412480c8ac2a0930d441a28bcc9777110c5dd504580c2067281fc1f5200540f60348222a06b19bc18650259eb63cb42e482e50d6540661a38a90a0270d9415b4ffb82f62cea6b2c5251ac93fd61888cc509893c7678e81b89fe3058c0ce4fef87160e344f84fe98bfa0a427f2c36506060a3a7f1c0df14753f3e07c80208fdf089c3f7806508113ef61658b629f77438c3f78069037d3ee62a186fe9ee70d941b58dac9d9b0d9418540f781ee0082765c2e50c993a3e1d68f809bbf1a5c8484dd3884a181a6e7c2e30041372e7968f4505ca15f26e0c525079e346c25f458d8706147c2c68d129b7b0b3c54f4d4b8d52352a6ccc2b71b320aea6dcc6db1f6e142c2e3864709ae1aca6d8c3ad0db61aa43518dad9e8a434c1b84da985b60d941918203057d36961c683891411367e02190209b3301941124d9585a60b4452e4d8d96920b2454f4d8785ca0dc26c1c0df037135fe0b581b29af715b42b486b29ae734241874ab388862aca6b7c04507d135ae323857c843f017c10f4d65879e115a6b0c2d1164535761658d4f16c607a467b4d598a8e0ebc3814d558c6a15f26a7c2d31581352e351857c9a9309ac88d4d458d3241526a0c3891e7534ee39683b29a6f051432784c49a6714cc0dc4d31871a06e2694c4871f89348e317911a9a430e9c1b84d1f82d6347629981b69a37140422b4d1982ba131268ac1f104bd344e28f91fe9a230b840bd83369a1b0f3c2624d0b8afa341410d83349a130d9414a4d058d261a742be4d0383d2097a67fc53d08ed33de1338290806700cc8a34cf58db23eea495c055125533be1bc921899d7093c88b4a59883e296206ac82d01a9339e1658d4499c70ea48ed4cdf894a47ca66dc041215932d602a913485bf075c16f472183ae1c823c2c1d70f0909960ea8264883b0eec20e479187761e42650c3811969321e29a8ca098ff0e5464349238a7231fa490c53912411cc61c287308c2b150c30a45af8a4616ba0f1c06103c517062e0892299b3145c8e24cd78b7a4132668c2331fe133362fb862a99933b3435c86bd1d952cee2a28b3a81cf168c0734cc5809643b220bc4172169209603688249983012c8124cbd87363c6c41e8535194206dc33d816309c132e61d6863504263d6a65ac51d244132c67c99057051d32be2ae8496995b14d44188f1b107a06e4655c2a323b132861cd86f2993b0e1428f87591e3e06a48cb8f26991f083c80f4c878a6245ea641c53b07521bfa63fc41f091211da63cc51923fd31d629a8f1b107a06dc18e86f2888714742214b3b8756040c0df4ad38b8e135c1fb4a6b8a5a153a52cd0a108b1295e1718740949f47bc4adc7170ce5) (q (ReplayFast.packedGroup 6 0x199c3694b0586fa14640a781a88eb71d6c08381cf24a24b6458252db8f5a499e1c483b28eb71d6c63251a3873e468a7c6c39b1f191d6e92892c903864b6a17fc75b0ec21e5441d82ff0dd2078493352dba5420dfc1cf8f4f1c86468e13391a29a3f0e4c68f51a3a45e18e47ad4f4f870a147c3ab88311e9d2f1e0408bc6844308848d18702a5b3099c034c3ab00d14b5e2dd86b4a5ab1d640d450f3809643ca969c75b0f2a0bfa968c7591e3e3cac3ccc2fb1e4d0c960b58533064a1e640db52cf8b2e19c2966d2cd16ea0d2c5d652cd86820d145be52cb873e0eda964c18d17314b1e333857ca4b7147c1c2925b0e614b1614982910086443a961c23f047a385a960c04300820c22914d2c124522f42960d2bf18d61a0462d52bf8cfe1a2c62b528fa51e1eaa6aac62f1aa91b0e33f86c2a57b0fac24b4a578fc6295a95dc30d008e0c2a8a8c1ef22a131d61ca8c750ead4ae629a839b036d4ade1cd8c74a56b066c959477387361dca263c52508be140426352b3a1aa00f41844e13846e384a958c61118694abe2a381031676107c31c90551b7b11dc243907c9b2b166c2cb83109ac335846004b059b2a36f458252ad8c4a036415c52aba0d20ae2954c5770ae21aca953c49d25470f3c7be52918b3a1872941c5c90d650aae37c82aaa4bb09b48eb51d183ba076c15b4317a10e0c5a8aac42521fd448629f8702a1ab0c2494b81fca193421c15a91d723a13f9e2d0861c9c872f2c6338dcb831628ea65dc68b0ded2c9636f8fe685570aac19a47e38c6218dc2be440d893a14941e784be863f15c430e418b907a412c36c83931e3620f43b9832101b21d5413082ba830b062c0c2802080d3040c59d929f00d20ad20c6c18d1b95065e17087e2831b4a44206818d25420e7c170820f066a323c1db81970e1a1b6c37c86a30d520adc7b981f122424a5a0cbc39f05c2083c19a8c8f076e1b14364830d032e097218bc2b924220864010418d881a0634592925d18ca2f2c63190c90c9e194c36b83830b1a1d5c62282790386057451d830d0726424a0c6d155010a4a441cf83b7081a1c1c0c68625164a31946338bcb21921b5c1c18395016616343ab8279107a1d5418f86f105b60c5c7218cbb21a906360c680b3164b1034591418da5220e7c1db8707081a2c943278b2318ca319c5e588ef0dae43241c183950b1a1d5c13c8f1b107a1d5463f82db18aa0c341858047064228ec0818b3b24220632190c3950a6a321c19081b6a2ab4a441cf840d020e02a494192a122aa2c9432792a5204218e415d5283820e1034948839f25464a9481080cd2422189494181c314754a0e6328c6721924a0c8ec4d878dba361a952c04100860c42951c0a9081a193c592d25d164945561b2826d019a01048aa525da0923192592d25d16494a8656082cf16454a7e15d82b50b8a08927ccc5251f3109ce0518272a53b1d648ff45f58c8217d4337529b894a142a8ccc477084a46628e2c3a7238944c629a839b1e3620f48985299889e104a8e9c3a923a54a5e18485a5061906f60de908e9a430b84690529584ae097c02f8f86a527037c39c5291881a49fc5b1528f907a321a7ddc1591f754a360229020a5171a6419b5289a02a003c81052879e523c9a942c5c70d614a0e39588448e931d240a8528185c2338a93fc2c5164541268248d12a4b71d8492d527d872e0e64520527b862a1d5293cc50309ea130293bc75707323c6c6c152558b72495293acf39076549ce340849b112b14cc44a5271a02a003c8014d4f9a9e3002400c809100108768eb86370042087415f526f80ba017c15a51cd82fe4732936c2bb0c460ad28c1d183076d49ae0fa922ca4d3171431d51358a861c0437f862d1a95363633d8163226935761c28442881b35742068d8d073e3002754c245049208c4754504b8c4a47626c6c40d06ba412c0f4919b0612193c6ae840d1b1a0e8c1af8c6502ba493c5f987610a2e0e1441d86eb24cf1824148504b9aba10346c683a3153e35742068d8d0746412a6c6c40d06ba31946c681e9233649961849025a49e1d8441d91ca9b1b35748128d8ca49f05148b2c3851e554096206839d1eee4092765c4a30d22198c7655025881a0d7481281e922ca0952915c6cb0e19409620683a11fc640949278b68a04b319420683a1070e493c4f892570ee510362068dcb9aba30023cfc639057d1036915879f081a084c1db820f03b6372c1db826703d20a4430480271e6e1c3436d863920aa419c3a090250112416c12f859d24c70fac2f55229979a19f45e3440da4561e7c9318219081a0edc0ed870d0db648a2917c63920aa17246cc440d8f3e48ac0ed92630432086c20686df2451103617090ed245e0cdc0ca840d0619498e834922aa4af3c6c92b522b8f3e0edc9158f5b18ca498c31c870c9e330e6c78c5263876e1c1c6338f5b0c4a495c41e91d91475444e1c29112a4c30b84199522b8f3e099c9154e319ce6043c7185231815248c292fcfc906e1164e1c2851f0b2549768248730a4b720ec3754ca99952043c67e479f9aba1e7c60052599f9e432a3cfc3b70f3e49440f48f7705c208548cd82e1061206540ac815d02a60cdc7fe87b30521490e6468247193d1e7e1db925103d2095412b924303d201fc049819b06120c440ef836505c61e7c36585971e6e17ac2b89222a4af) (ReplayFast.packedGroup 6 0x27c61308c0091e7030c14a46e5803e006c08246718752150c976862d0e050d6e34b903885ff1a643814261855a05b413086e5158206345cc8795074642b413386db06fa0bfc1ad8c69179e30e451f82dd0686110c1c987570f2e415431c867b234e3d6a1adc37d18c6195479e88390e562eec39880a9010a0d0c1ad42ff9eae0bfc3388c6906862f3a338cf571972099c36d8f4f1e3619c441c872b0e6202a40428f43051e3d1430b81eb219215f2338c37d21423cf43048a3d11e62f346918d1f0afa315c350905485ff319413386db05fe195479e88390e561cc4054808506b50bfe7a78f1b2642099c0c68a3d179a311c68f82dd18ae0bfc82a849d028a1a8433890788f2b18e495f46e5855a0984747816c84c305b41568fe304c10d6e1bf8f5305261e5430488370dc909861308c648603195c6244261a5920e1436b81c3215a0d6c5b289f1167a195479e82dd07260d0c418883710721d543ca872b04c20c021add321070a1b5c1d186db25ea110c3988f2b015202141ad86551e7a20c441b8f1b0f2a2f1c5e08bba978f0e4416e83430eaa09847a94bc194122f048268bc686b702149908a3d06b630da97ac76110764bd2983c609052d3f8e7f192c8a5db150c2be8d4b0c661c0a1adc39706b53f8e0b681c318ca42b49908b631fc628ec6318c45072e3cf44188f1b209a06e40d98c550a52058c96fc6ab20714636065828ea15b0e8c38383b6956f444c3d6416d82da319a477c64b094a0bb2180c731231a0c020c5c33f24cd05b60c5816d055a041c56288ef039e272c559c39f25d923be0c58ac502da070c0c68a8526422adc1be8a9f071e211c7fd8a91067e31fc9338abd0f5a1d6478f92df1565062e0c588ef21592df69838b7d26122dd2983d32926124c1a994cc0306862eb2993c2e906694c5e10783a51e3140a62779028a57f083c1d28f5aa447211c37a505da3e6046408d8df89f2b3e542ea4e319cd2043c71248ef855a05b40c5905d0e2a099c477828f03b23fec0f683ab1c6147ce72881151c4923be0b683ab055a099c47791f319ee040c7bf82b50bfa084459d819902e6097c2ca861f244547ce156816d0316417438883ab11de3fec13381ed1c634c5c7bf82b5042609348f983ab0fc619247e38bcb257e38c28f9c3ab033e2c948f98370a6330bb432486cea0bb4174156816d04ce0a3c0f581ed03b23d0c1d5819f262e3dfc15a8623219347a48645317820605b282ec18b11de1c4c0b683ab055a099c82e81031efe0ad459d863103324c5c67b825f0bca186a98bc1ed049e3ebc3f1505d82da0ab413380cb018641728f4c6dd05d60dc282ec3ab1676040c15a821120b9453600e8013019d062e0b682ad0386062c7ffc70d2595372e78d883d1f19062e1cf818d03162e7497689fe83170e7c8f4931906fa372c7ff8a3f1872062c98b4fffa5da28ea6e5c39f259647a498c8f5706fa0e7c20f8dcb11ee28fc0c58f790eae31645828c490a4a453480787e30dba1a443308fff21fd372e1be839f1b963d3a7ffc3671ffd453624e8525020203ec7c18f231efa1b141ed914ca63328249768bcea3d347a451d46ef8c4a1bba93ec373261d32ee2988cba82db319c9649319055a05b45b1417182161dca0b6c37d24fa31940b887571e3605b2992c6090c9e1baa0b8c7311e5602a41ad816d9b0628ea003c171000e05b27dccf2b1e4e05147dc53238eb22c12990cb051ea23362865c17b2195211e1c28846900307ac044825e8c27200430948479082211c69dd2d11a754c7e0ec81db04ad4c7623690caa6371a7c368531983863ef460053178eae110a98ac1eb01960a5a989c039019d4c462b4863a85ff0df428f82ff1e554c3e1c7930d869a0eca985c7ab107a4672984c33f068e2e6a983c34d17994c1613e8754a017010401c819c98b714cc62d427b84f6402a8c9c3a923254c0e2de857ca60316ec19c42ad855a3192155c20f102a0ae41b282aaa5ff17a412e51e9874a083c97f876b108a321c8ec867b0c4a47a297fc39b0a6a1dcc0db927f81b2058c809d30310293ee63278f229c8706d40b191ed191e1be480942ad96460ab472181070251390e1568fb91c8630046898761107649fc97c92fea4ff0b145b14e43a4fe30045b1839f1a261d5c1c28e429f733ee4980530386ca323a7dccc011a261d8441d92ff07521a643838fb8a603344c3ab82ad24fe28ec5b183a525de319a968c38525a135861738c8e855b070c6b04273855a09ca97fd2f525914be63838672a0130e54345900918fd4bd679e8c6291271a64449434f9582070c1a752f18b424bc2950c21905690d3e1a78c64a4a3099c7a182910086166c0ff475b8cc23ffa1a7d2a125ea49443ad839d04ce4be436d8707069d470631c91c0869f06345cc8c6306fe0d3c79e8655106e20e43ca872b0e6202a40428f52a5f349443ad839d25f14bf60cd841aa5f7066c0a152f994764bb463352f79e361dca97ac75b25e70e741db52f1807a07fa977cf1b107a44c41b28f8ca5db099c88988410eca3e328acc1830c0a132261bd159186e0204623435b870a147c36b87650ed63c7c3748f270c120bd4149826106b54bae2cd8296a5d34a8c2808fc4a5cf1d8441d8f3ca5cb060c29e9038a5c7199c3308d54a5c3165c33b52df893a14947958f311e4d4b7617e8f26a5b3))))) (q (q (q (ReplayFast.packedGroup 6 0x1b249e882f91d9d4f462cd8e9ea79f17941aa8aa1279619ec9e7833f15261a7c34c8abf159a14c47938f4723914f3e36486c71da54f3636486c70bca0d549e593cd17ea2ae41a58ecea79b197478253cb8d9217941aa8c0b15963b3c1a5834517422f5417090ed18162b2c1668b2aa793051426253c78a0213cc25f53c59632184461553c389f2157a60acc15132611ec4cd4c15890211fc60a4879a72221e240cc52d10314efe29284be84833b3c1208e9e86ab0d547b3c6c90b363b3c11d8e9e848309047144eff81920a5a1aac6c90d8e178c2cd85950b3217949df8eff076215fc35b8aad1dc23d9c55c83c51d3e3c14767865d06a93d9e770842b09563a7c7828ecf006e447c7b383cc9dff2ad477f8e9f1e0a3b3c30882f914be1cfc543435586aa447a9e0c3c11dc14efe2f28acaa43714847914d7383d235ca2a5c51f0a963da47934fdda436186c36f8fdca77b459482381b6a7770de453588590fd21fcc78f872d2773465c35d83b2a76f0b8488e4a5785ca295a9dac39b23394c361b9930ca76714ac2a753b186fa06a29d7c39910b13e061d58f80a6e30ddc9b84d7f872635fa691c26f1a45497607d925c9ba718c46e9518986d6462401353ad80523a6a3a0d1d10e812ce61ca8b38a4eb0ddc93a51e9834247a2656c38b1959468629691a10a9d45161c7838b07122d0a713c5992289386e70d83fb1c4d4eae185909906114ea61c186e6a74f0e040d5537187024dc29d2c1f506114d360fa934ca74713642375275a4ea06aa881c153220504f609e819ca74320f48bb4b458b322d129cfc52d0a5e14ac51c519581be46529cec52d0a5e247a9cdcf5109cd4e661518772a123037c8485397a6a617c26fac10f0216044c6fa539589fa141c23b4ded823604646f6539380d60fda9c8c017001e03323b1c7630aa14e3e2e5857ca71b14bc3ab87591e361fa40dc81130aa138d602283e49bef37dc70081151c6935be67f83f688ab11546b7538b84e2181a996d32d2712046c70049ed93da0f8a9c4d32d1cc94e1e2b483f69bef042c0878df6a70b140427984c2a7070e040d45191a322211240cc8190aa146868d087e6a7030b14586537f85960b4456d50cb874e432a9bec35d06154dee115823d1c19244e0ec8912a07f0a4481f829285832134160884ea6f31cfc9bbcf9309894dd69529002a6e70d941708d98a6e30e14585536f873629f285fc4a1217d4db61ff8ed69a43067c690536b808a1312921d243048a09246c453698e5e1dca5a2c04507cd26fe1bb81aa92270774148490b9226242c1698b44921726fc48553678c12009a881c4a522054d960c19260a6c73e4c1f0871d0b460c429b0c5970b360c2a9afc5130a1e2fda89dcbf1016a263a754d20b16193a364a4895d0586263a70bc39d073e3dda4f6c04b13d937ce6f981191c29216629688589c233f3489d4e0b9d52384411982471c1538467548e11045e385a707c2e306d20b9491d4e079d1a383c1158e069d1b08f41188e8ca6bb0ddc91a535b82c648029a9c1d926a54d66297872f036901360f7804ca6af0f9400a857c818f031c010535585c20ea419950bf85c642fa881c2e32205436625a846e97b719b41854b45921a0b344894a9980ca43624c0c011001e04124a7c47f17b524a6494894f05a60b245a2494f93020b1c4a74929925229b41658a9897db2fb46508b08a6a7076c12a50d98a863ddc86c83a90e054d462cf83e09adf167c6b7534f87521a8c993534d82b201329a5c16b24014d26030803d01291d8e3b181b6a40314bc90081b6a68f0c647ce4f1d871a3c729a2cd4b0e054d0e01e90cea1871b6c17090c2a68335ec7b8533f82b2054c7e749ed808a01246b9490f921e27b299ec1f70b2e1cfa99dc3f70ae612a299cc15302b2421a99bc2e302a6050a031c06300ca49824dfc2d1137d4cd628991969b9f3d146e78370a65b043c0898e1e93db276499689eca66715cc2b4866ea663018c02e819c93a71cd41bc8f3a921f243c4e982cb1219243e16182d1121d4cbe297838d08a1244e4e289d9059e244a191c38906454cb61628912a32b0e5c926439187224652901c52f071a480a81ac30d0c824a5c81a532b8f52154a994c52b099d2d36584898b058a2d327c6c83d1e36099c1d28f8ca61300640078160a58f19849634fa7883e03242458fa6a60f0e3c1c68a40a5eb122c85250a1870a1d6478f8731214202a498352ef893a32f296ec16d039226b2966c20f01ea0ad2964c17f04320ce25c8c3a3076d0c065c8830117392e4632a8b90a13b0aa41944a85841e427440a432ba59a2a44542833f153d04fe195813ea56300e480151a7803a00640824d6b9ad6142a192c39306820b74192413f827e43228c6c1ef01120952864c64905d940261c98324835b0df428c81ac9fc7167433b4d6182ea35826a7c66b22390d3e0b5900882db05b46a7816d069d32ee1ca8cba9b070e646c14f53874a4bba5c8c65317213d3e10d833882db08a40b64f2b808e0a3a6c6c53d1979315e1bc86e8989312940a183690a1520ce2e38832986f098c1bd878e8dd70dfc3754bcd8ad2168494a49f1a57a33fa156c3a5041e0e6c29a8c8f1b1a0cd2130cc6525622c8a0b6c261020e073c156816d1d1e27c25e3c1eb23192f06236909497774b7479549f19f7a27c259ec5a10c35) (ReplayFast.packedGroup 6 0x172c4958d790afe08a408d87cb090601e4218903322a636823e5d14b0f9535a601590c68f93169c6bc47718f9215846ba82291b0216846c58d690ee1360669781d91af31b7c36e938e8f9334bc12786df0dba07646ee85cb1af115866ba8d2f049e1b7c36e81d90b5624ac2b087c91af237723e4c2291a5e093c6ba85ab125607642b086df0dba046c3e48d798b4215f23e4cd8b0f9237922b0c2290ac235de6be8da11b56046c3e4c6bf0bb6200c819880a8ac315843dbc02b08620f243db87c90236120a6bac05b193500c636f8fe70c360a342158c77006227026b5c6dd0db617243574d69823644ba6afc6dd0db64a126a9ccd1208236fc23a8ce8883316042c18de50a9a370a001c05508d211ac6f08cf10b6a41040878781083240cc0014ccb84ea24ac2d380550b8637846a98ccb226636ec08d80ba9aa724ac2e18de104ea015408a80ba9a5f016c12e8d2783b2349a696c6db17c71c345dcc1cd0e1d2e9e5dc8ba716f20d0c5f14d278b3633f636f86dd260533ee36f850706de13f427a88331b5d33ce35f8dd499ab16f412e4cd388d633c2653c46b19e520766af8d5b0a9a35a23fccd9d1ba2170c495479b8d16364c6ba83191a59016e36f850706de13f427a81d9049a016c40e81990f36171c419892b0b4220ac23487f91b0920ae6ce83fb1b6d1fe66b18d251ba237342d89063054220aa3cdc24d06d20d8c0cc8333103a016c1fc803d04520db427e850303b201842709085056e1fe49ca81250336050c010809d0f36358c6c28dd71ba2331c18d82a1023225323fcc3f900c213f428184e1210a0fdc2b485ab06da141c1b4846b0336050c01080a7089236146eb86bd0ff120162348dd0817b0db41b182b706d20cd46d78d5b1afa02f46d347f99ac636146eb8dd11b3a0c6c1508585100a08223cdc36d06c60adc1b483351b8a357c6c08dbf017b0c6c05e405b84a6093465382290f361ec46c48d6700b60664693405b80b60c6482082070ff23782653c79b0f6208a40cc8ca70b623344692805b041a410467084751b1d329e1268d6298fb1af46c2479b8ffa0934114879b103924ae36f86dd03b2169c2be481d84a637223fcc29f08ea33c23cdc6df0a0e0dbc27e84f503b217642d388331b0a176c35e8dd68bb317646ab8c7d1af9176636f85070dba0dbc27e84f503b21e6c419857d0b56170c2ec8da71b5e1af47d845d98b0a41fc2ec86bd1bd11e766f1907f1b451e6e2d085a50ee216c47c48d708ee31fe485e8de48e67358c6688cec80ef0164119829f00ed1c061408e3e8d6b017c01e824d012916462d1921a8acb26d4308899a8ac7250c49782cd131101de2d8807688e30e3c28993ba887f143c53543cb8a5e144c2284353874a4d12100ce770be503563d780538f52206a019c34724cd00be20f8f9680471b247b3802f0046094475b40239ece1b2436393cd07f2008c0178701006608a42358e2907f200ac7368f051d6e41ec7d987331d3e3e4488f403384523ba47568e1d1f6611ac74c8e63005241ec3b8911e805f1adc36486c7279a3d9c011802f04060fe47708f051de600cc714907d08d635ac73640338452094c74f803720fa4d1c743402f84520fe423c870104a6094483e8eb71dc23c1474f8e87006e0c6402d911f0ede1ec482082071e020a7c23a8e6c80473d9c1fc93cd0d8e1b2401783cb004608047828eb704a23ecc7148e9f20fa3a1c06a811b00a601240198e7c840308a41fc8ef71d6209447d98e25275a3a6c83e80d5223e3a1c022877500a641748a140238d92376436486c7005e0f2c782802307f241f4743805b1ece08a49e682410d6e03947148ef31d3e012c89b84ab06a6046c17782fb040239f413a84b720ea11c405d8f0086a70c641a9879b087e1ec42b14023a79a1b241fc907d1d0e0c647b3822904821adc17c859100460f9c2558353087f1e743cd881d0f621592011c0231f390f2e3648dda805f0fe412085bb0d9244b4235843f005e0d8c36e836d0dbe33f4234857d26ae37ac0ec81db088e0a546a98d79057e379c14282a710fd00be21f846b07f241f489693cd0d920f2c6978cfb08ce03546bb86b5005e329a35ac0251255119e0248445807e06721e5c3f9088a03541e5444581ca0fe483e903a887f11ac1fc907d225a1b1c3648cd51cb2334c71d8e3701ca015c6fc843f1c8a3ecc06a8e410092043c0198e38887f44b436493cd07f241f471d8cd30d8e396466a8f6704521adc10183190796008c0258f9d1c810f2e233907d04821b1c2dd86c907ce0f941e58445087e12ec7918fa3003611a435a4f6787f239de12085bb0bdd35ae0158eb712563a1a380ce291dc20ff477946b58a4a41e479184f90a06127c6b5911b06ca0d7c19987010d6939a6728810b1cd1208e02a823100e91c9621b80310e4a208a2b2c65f0aca08321e2c281009d0d5617e8e7684830d542f2859b0bc61b1c33d93cb04820c440a293cd078a2ab45f08345176e1a7c34c8c1f27a2309a1e2c6c90b323b847b393d3078a4f34363859b0d92178c2f293d5152641f48348e8706323ada9eac6b706263c147ce8e9ea7a709042f2859b1ece45ec55c53d18a62472442093cf8eb245929e6c6c91d9d09062f282411ece2a1a89cd1392391464629691912391090636486c70b3616649e693cf098a066c12053cfa79e)) (q (ReplayFast.packedGroup 6 0x19dc369422b847e08ac7594613873e3f6a300c39f1eb517660cc8e808baf1b1406b42ab87520aaa2eac22f1d5d174e13f8e548ba304c404a45cfa65620e22e1c0f51509162e0ca84c48b0314bc1c9876287930f248b2457fa73632822b0c1c90e2515360ea81d70f1d111e05a91748833194c2a5440f871e0eca1e6c3850eb23c7c8d4873087933d4437142a78c1207f6054859283f712b41e6412d8bfa180415d4073821201ca091c1231399049e26091a50985048e2e98a4281a308ec76240bb888e167430d856b0c0232c203cc5fd2622186a03bc28104763f42015c5c7206d000e001892b0b8e00aa02dcc7d1bad01561c28f3b0dc500ae015805b000643cc06885cd1f4a375c63e8127159100ae01580030b4e3f52018c233048e355a015c0031256169c02d86df0a0e0dbc27e836309ea0da40ec802b191a349c6bc88330b86327c6448335194a0c6c03c402b800610640378003125617341f680bb00b6490c556400383b200ac6bc857f0246349c0188003017601543db8da080ab048c0188003017601546b487bd0e7609248af4055800607640158d790b4a349c01880bb049235da015c1231a4e00c400180bb005616040968d5b00ee015467287fb08ea369a096c003024602ec0188d27005635a47b787ff04921762015cda11ace00ac2c584310236184c1e440319a4e00c4091cdcd000611e409682a6817b170c2be4031806202f46e48d9d03b2048c6bc85a51baa07640918d790b4a140c27a84bf000610c423c812d185612b40cd8d0e824f091c6c24123800610c423c812d0176016c0918d63046616c42c085d70ffa1ec423a8732824735b41198ab4817b02f40014031800600c405ecc91086211e4096805b24862ad2018c00308f204b405d805b007a37242c0803108621c9409180bd198d048e55a862506da0d8c15d860516ae0a8c2e740318b0218941b68363006202f415d8ce50c0a01dc6ad40bd823e400a03ac199028500c6304836d052632fc21a82831629000e6db80310006349c03a8c9e8007349c0188db70176016c1b68363017a17440018d66817b349c11885d51acd00c601888051b6d01d602d854c806336dc018860900b601d401e8061081e4d2409380bd0ac24e1c0fe40759b6e16b401885810176016c1b6836300ea324412485d70ffa1ec409185d11ab5048e15081fa80eb36dc01880bb0b021c942e6805b248641fc3fe880f00ea048c14c82a10c0a32da091c5ad199a00c203ac0bb0b9a490c83f87fd101e36dc2d680310bee016c03a862b05320a843028c8880eb016c05d8db7006241fc0158625100640cc03a892f021e1ff440785ad0bee0db41b1862b08d63e14150877080eb0db41b181070246208c03a82bb00a21dc63028cdc8c271ed441140319a4e3724234805b06da0d8c01885d100b608cc1248c890a9b103c0989348806300c405d805b06da0d8c0ec8da31b4e16846bc8cfb1ab60adc2a682a10fee29b402a840f192100c605d81d900621e742d08d790bb100c63ff8f6f0b0a02ec02d8aad081e37342d082a7006210ac01583c88bab016c1b683630ba33e1430245cf99e208cc66e42a78dbe2cf20fccaaf1552197454140bd86da02f2096c05b0a0e13d422c8a5b08ad02f6096829281770fe405d82a71936016c01e806126920db4283836303b2173c0f18469024e0aec0538605004207e4881903109163e4c05e41f980b60db40fc81ff0b420a4a2e7c0bb0b9e20ac05d85cf00b60d8c0ec8cc50b4e24ac6bc85c31eb61fe46b18233054229da2e7c05b1a4e0db41b181d91b42169c4958d790b86359c6f082b7054229dc1178d88854f02ec69382a71b42106669381d90b4e35e46b3805b198a08c466542a781760fe420082a70b9e092420c45cf9b3a31f427e81d909ea1b7c283836f0b4e20cc6eb454d8d7a35f220cc05b03b2367466285a712563e4c13a8d790b56170c21584191ba224ac2d585d500aa3e4c215805b198a09d43ff87fd100e1ec465a905f1aa615346534419903a35b42fb8613105d0a9e05d83f90dbe141c1b784fd09ea07642bf85d10b02173c6bc8833103a367402d836306d243cc89b84190cd60cd46c28dd706362a5205dc1d90dba1b7c3b8857d0b8616ac27e84f50a0e0dbc4198d7901a20fec1ff858507f2016c1b683630db602ec64a8c89194a328c1f9846b057e31ec153823319a229cc53e87b10cfa42c203ccca319120db41b182b7046601e205dc1d90dba1b7c2be85c31af2016c01e934903fa09d40838db71ba2049c6768d630466016405d477181a20ffc1df83f910561dc40308c9a8ee31dc401e8c9a8ee315a41fb846b0b42326c2b0c05b06da141c0ec81e3014e0a4c010910303f103466938dc880f30a84534405b80b634bc12780790b9624ac6ce8dc907fe326a03cc7c90ee215846ba8d2f049e08a40ec8d790b4216940f681f300f203446dd810f19a50346083850709ea045408787cb08ae330c0688ce88f9727043e5846b19c127062358cf88f9700ac35f85db0ffe3dbc4e0842b198e03446764079845234bc1278d7503b235e42d28dc91b0a01e4819880319e6176a3e4c7710ac235d4697824f045207646cb8d7d1b4235e42d28dab0d7e176c401903300f2043c2358ce48ee334bc0ec87c88ac334bc0ec85610b4a35e22b0cd751a5e093c0ec85610ee2) (q (ReplayFast.packedGroup 6 0xc411833106151ffe00b800f019d19d633a81b68f971d8c7c9917a8f8f057490d479b8a3a02d493a417186ee210442287590ed605c40d54785891642523b3c4810aa506ce06f816303651cee2cb8f708dfb18e48074187894a061c27046e18d4e1a842be46d58a2a29aa359c53909c211a4278855e8d5f14bc84845d184ce17422edc2671efe174615a8f43196e0a3a2e6c41f1b7917261bb87cb081d16b60a293ce8b573c6c2aa4587891a41b22c1c7591e3e459479886e6896314640a784b08ac31f343b344618c661182144c28906e1141e88f863f0ede208434644c78a863f02241c311198a131a05ec699190501ce2dc902280a317f405e402580a20094039413982720c543c2874f02dd1126287854e811b45940468730866714d419944318eae20c420b43358a3e49d419a8054882f1cc43718335815218242d7433387363c6c41e87730dea0364312892285fb3b3c783831b1d6d0a161b48003061219da13dc543084a18b423b42438d66430c35741f98a7e1a5c37e41e7807e018420583f71faa02041f241e5808e43da05dc03d0e7501de289852d18f5016e0209128806300fc1f1402985fa000c69f8d8500b600c401481db0b9a1b5436d83691af220942cf85a31b9a0c2c2b08dd5066a2e345c58b890dc21b3c34f867b20fa3ddc5b98d25167633dc1ca831513fa2b8413d8c8680b700c401481db05fa000c69f8d851b3a090c6bc805b0f8e1ffc83f8dd108d211d46db8ced0226176c2418561086216746e6405b800634fc01b8d850486161c7c8804f03ca0cd42ce8ce4806300a417e805b105611a46c280310c9e15842c180031a7e36746e88243006e16b47ca911e80b70bf401480310c9e000c1b4830b03b634fc19a8d790b3e3734670828115d100c66c281db000634fc6ea8587006220ac6ce8d7908d200dc235859d1ba233b46e685ad0bee43444088f9100ed00c60018d3f0486161c0ed86df0dba168c84c857d1a1e16ac2e48fcb00b63e52014c2fd0b9a000c01881f904b617446598d631b0a00a464d800306da141c27e84f506d2140c1ff8d3f1baa36742d19099017611241848d0f1b9a0a544a582f7050a2942014c00306d2193c18585cd04b600c41b18029190a0be420b907d0666320418c8a7e8053000c1b4864f061600c469f8029066a447c0f3876f20fa1ec48318d248ba30bf42e6800303f2096c0188aac8ac333cc6c241f985fa376c0fc803f0006173412b86db00c202540e5856083f30d8c1b48ddb05fa066419980030b9a095c01886df06da07e43cd85d11056078c147929104fe297a3cdc6c51abd174636d8ab106c60da41998a8f09fa140c270879b155507e61b1836905fa066419980030b9a095c01884f50a060c2c25f85d1151e07e46c88d71063234aa2e8c00305fa173412b8031105601844c8803b0ba12646001836906160bec5434335999e36120f3c36906c60cd46c28d6303ce375a20bcca500063214646836306d2322419a81e7845a079a17ecdc905fa105a22fcd7d05f236aa20bc6dd1bb6117c20b80030dbe0db44c88c2918fa16541488003047a361469f8cd319cb0a046e64cd394a2333e17c8dd4847b000c11e8c8d0476321263ec6dd0dbe30a467e85750bdd08f6001823d048a34d2614d35319a526466968dda88bf000c36f86dd06d20c2c9b086cb08be15f42df82550be5117e2ba939685fb37246ed84fd06c60da4281819903360bf401c812b21560ccc66784e12111105e36592ce85fb000c1b483091bb61b7c1b6850709ea1b6c281828f132209fc22f8c29082e130463e859705f62b8457283c11b390bee00182fd1a6a353417d8d0098fb1b7400183690612140c27a84c10cee31f457482fd9a2e0be417e8d06985313d4281850706da000c14783690612376c36d827f08be105c58b8ae309824c84589445f88be11742cc803f07ce157491584c2983b30a45c693211839287651089fd26422872669c5e120dd333e3648cd29967326c2008db684ff000c13f8cb31a8d09fe140827f199d3386001836d051e415c4114cb3850632ca66ec12f01a5334e36e86db247d2e168f18b85171533361c683770a2a4e340d54ccb85260a4404e8f8a998f19041484063874a099c1708f2f20ce068c8c492c10042018c9504cc38746448265fc2410bdd031e2b5859f08b1030606080c6996f168431146418fea001221bc641264d10ce21984371c9a10c47254437886a10dc76b44339dda39542198edc996b0ddc0194cb18cfa472221ec51514d610f42074ca7a4060a8c8d04ca38a761bf2207c377081d327e1ce91188ee314b43b8483fa53a1fa2115c22b107d3246297920a98fb000c69f4c7b8e4e1ba259ed37b1d352aa674582311c092a561ca8cf48d732a5435c8f0b0d763b4235cc6b90d7e3b5254aced31e2a1af47844a8381b202a40994a7387364682534cee31db127060a280a9034d24ae1c082830355208e001836d052120769028b04901f10f41d94807875e0af2068c23f01a1201678d8d1e9007000c87a47cf874e3442258cb050f9e12c23fdcf2924691fde1c787f68ff30b841d4928a8fef0dcc985930e86870b741a1868120111f2e79c81a88f9307a418847bd873246823dbc38f10b11ed63f48f1f19b11e7638986cc8ee311fc2a847638cd6346239dc25303fd1cce7a387348e4b) (ReplayFast.packedGroup 6 0xe947bf8267056a1b747f985950bb604bc0959242825f0e9490a86dd0bb63dfc13382b510460cc43048811102a04bc05484fd05aa0bec0ca81bf0b262742097c3a50dba176c05488230dbe3dfc13382b51fe6167c2ca83310c121b6c90a8811043232043128815025e0b541b982fb028a065419b867b034a164c56741a5871a14d437b88410eb2069216ac593151104be36d8275053204bc5458a8915662a02097c003020e117c095812f05aa1e243c68f912066013c5478aa915563a6c1fd880a99030e9417382e92372176a63ec14f0b9130a629f8c2898f71a7c9724ab1874a0d94174926c862f0e9418b42858dba0a12144c003051121261c9884888bf117c5584c378a5a32c20f2c00303c907ee01a81fa9853060c96f4bcd874a4b325ddc00319d52e3600190f68acb14842b24b898a42161a0c3c541030d2dce2909184919b0d7c46640bd8e0a02f205dc59b0175076e0ed8d7895c3185c6a44ab1800634e2555c00319092aa60018d42951f000c69a4575870a3ee210ec575043929fe1ae8da894a30df45dd4317a3a20c5a4fec53d233127b61d6922e92974d444f6491386ce383a483c3a925d923f62ca8bcc91f3165499e48f7875244d2466c36d1ee523262458081034606841fa80c100420f6c7e948bf883e122c67f48b789022ab2459cf530f5522be55082d114bd22ae1d18707057909fe1f5827e914b12842604889a2f633143b1480f901e153a2bcc1d9111107762bc8e71053e3af20ecc8fd03ba076414780a9122618242c948a1816a164a44dc3ad06e10486090828e912f0ddc4a5488f99561dca1a7c2dd069d223628e9274910b0df4221487f86ee14740d44877870a0d141d94875875e1a5c7e3887388ea3562437c0a91f1d0b0632782c090d71c1415e4867a4ca0c2a42fc14525a9216e19f83791a821b9a42ac5130ff70de41a687fb0fb921467b493b2909f182462b484da50e0eca424c16b24e51b961bb856e8bf31dcc95691d88adf14bc28a83b324ea1eac3d780a91e361ea40dc855101b211e409945658a6e157a207c5130a9d0b060a2921a853b14b437a427f805202020efd28f081d006e00a85f911a622bc42f401583be076400d830904fe00541cf81c9053a1594160429d90ee21d4162884884ff066c9a9401f907a1d5414e86f4803700541cf839d07460e841c3801b111a241c45988731192228413186d906f60b743c787651b060724433401b803e00541cf839d07460e1c36b856f003622dc44788cd114a0dfc13182dd0f1e1d9435781c910d5006e2b7801f0a2600541cf8387003621fc0e4884f271a344a00dc56f04fe00541cf83a103b6006c8ec857903921b922bcc2a30542397200dc56f108a1dac6c18851108a1dac6c186d7002a0e7400d81c910a9006e422876b1b06210400a838705ba30dc00d456f802a0e84437427f876a005200fc89b002a0e7c1ce83a3070e221447c88bf112e22ac47b826305ba0dfc36c87550eae344c0e4885a803707244264015803622240e4856f0af2005400f80cd0c3a09fa20ac4150989006e4fe81dd0036077c1b88a510009295e2a78f6b0e61294600a801f025603324fec9fd26a6294443a81c90aca2132528d353002a007c43d828314a207240664a5183b607641408aa9045e38f24fec0271e8921460e4885093230f9426048c38a6e4bba457c2d1111117e6047935284cb17e4132489b839a23f446981cb10be22bc16882cb05a621ec1bf81db03be07649a981991112226c80f88c312970cfc85092da882f1d6478f8416905717a436747f5830613221adc53f06b51d0636485ec8ae31aac82a4565859e2222227c08903d6095216ccdf51bda37fc08a8e32844b15944a141c7838e46241cf826706ce08942278308838f071c1cf82671e8a3cb43fa882b073e0edc11287f5051a0c441338d870b3a071c79682d90a9249b44a590670e82032c93589911e5e186c386857126e6340c892905507d64aa24c8c59d073e0edc365861b1a0615c49b9494b813a0a34188859d04ce17f430f93311b9d0b663fa839f038e3cb47a2826705b220ae14881f70086295a16cc7f5073e099c0e3882b0186032c16c8dce905708943fa828d06221674327860901520e7c30d812d024220ac0e6818c9057073492d89b08feb071c797839f1e5a099c79b828f03ea1fd489180fb253d208683486008feb099c147839f038e3d0c2d08d871e8a1f8c80780650c01089613381c7073e08947f28303a3120dc2112c1c7073e099c112829106060dc4227c7f505b3019c03682b4844b071c30480271e5e0e7c133844f0ad2186416c82b5104208940e487fe9043113c2ca819b1a05115622a8821048e0914704482188aa3a541248e0488ab08ec961444f873e071c30480271e5a3d140208a56838f0e7c1db83690dba0db436f800300520c2c184882110460a3c2ce81c70cde1154365861b089e4bf20e3c36900060c241cf836d10420a3c960830b104616740a2864f076e1b7c36e86db0cd6055c3a08ff30e1a071c02880fd10e63c644834821839a0da4001830906161b7c1b686dd0db60e7c1db882100b60aec15a8ff30cd21c32410c36900060c2c32783090dbe1b6c1cf83b70e1a48ac948866904fe208400186df0dba095c98f82130af920860a288210336490a410c0fd14c5204617080630dba)))) (q (q (ReplayFast.packedGroup 6 0x1f5a683c7570fce20c439891a90aa121f629588ea90e321f44384cfd90fa070c438487d8fae145467e887c9a0b023c0994c47988e1fa440d4cfd8dae23fa481ccfd12053406047819c899f058c2674cfd8fae14541de83bb0db214b486e4cfba3b21dcc95c8c870c4a03640b1867b117133e632793b691db4ca447644c78746150c263861508be1bfa679c69b0d22076264cc48b20c12c5e24e8d8c92130ddc0b585330ce9241620f8d2891e30ea4351870291cf05f41ad44ed87b20f6c23084ed171a17346ac47c18a4a1f0244ac543112923960448d6100fe0082470c4871ac9236e34b887390e61022465c47b0aa1231e60a8550917313ec67f48b587ea0082458c3cf092a4f1c22c48a78eca347a259cfd70965228e1a3834d11964a0445a489f8db6227c3d787a90aa611fc3ec808111bd227e1bc83b10a7e00cc1d98387113e1aac462489f81ce225638b86fe90fb0ef41dd852f21b921461d78fc68faf039c47847a38a2621443ee44ed805e12845554447807e46c2160c061270e3f52073c1cd01ce2352086cf1f0eb245941608f2681cf039c46e810d0f45100e29b9038821b111c46f80e7005213b429184030f8223ac47f851f02191f0620f90ff093a068c0d083f50f2715f401083db0981100e3eb887c87730ccc218410d86f21b5c1dc83bd07760e34299810d0f821e943c987bf0eae1d942018731021206e243ec8fb10fa240c36c844711be0ef41dd88ff038a21c428f85350f4a10c243ec44711be21a6382892090c70f945b9444781ce2374276847d088d215e1f183e1001e4e1a3ecc8fb0faf23940ed88fe8963195c25847d3879e2c5c3278dc1278e18240fe8fc481cf039c3d1c1c510e11db61a389d28a1b1d646ae444787720eec8a7851d088d13b60e5886089c70de491a44d1883e18246b2410d877a0eec276876d0ec206e408681aa81cf039c1f588ea899f051425ec0910339076e1dc83bd0ca6145c7ec8734822f14ec382855e81cf138c29981cb01ce1f5c3ac83b9077a0eec3c986d706ae366c43481ab080e102c6da81171931039e0e681cb0a66132c1de83bb0eca1f4c68f84d1099e058c33d80e71196215c45c86d70a3e0e3427681b90ec2042c4df40e78eca0ce43d1850d0fb2024c41585e9033a1b442ab855d083601242d184bd01ce20b40ed841f1c211f660e681cb0a3e21a446c82d310f91e8e05e81cd03960ef41dd87a3121221a446c86d90ee6424427688a30ec2123488691ed137e22d443e810d06963b0a3d1c1cb077a0eec36b84ed0f461d8441c87d90bd2218c927819c90c7022c87347d9a3961b3a271c533077a0eec27189050dae1f6446388950eca1f4c26884cf02c619ec45384ed0ec2072c43190911aba4594398889f11c20514054910d09264ba44588b0511cd229e28f8904912b241436b851f188d1f6629983bd02d613443ec876d1a3d138e1de84e30d031a041c9816b1129138e2718533077a0eec46586d70396073442b88b90a3e33e43c987a3099e1eb441c8cf289c714cc1de88a70db219f426787d309c6311a453c533077a0eec3eb8cfb0dae1e4c3d187ad0fa620e426884cf02c6073433d87dd19e6236c45383a9223133ee3eb8909075214ec29983bd0396073443488d919f2133c33d8703059618e44514cf9871a0ee43e987d90eb2311c3b689bf1b3606e40868109080e102c70f47d78a3e23fa271c4e30fae4ed2679c379071a4ee2678c5c703cd33b6170929711a644620dfc0f7037d08d67688e2b046a3ae2675c3a5041e0adc1b282ac99d33c6c41e888e996f32dc7b5888499cb07a48f74ce18a361dc2623c3bb077a1e4a271c4e509c619f42674b178a4a03f47938145107248c48534b1380ce3e82571cb1315c64c8458b430186022e6c623865d18d1334e1168f028e7f17840f4829111f21cfc135866303b1333e1d291ea999714b42978a2e996f14443b84ca3a1e619ac89b429f8e0a328a103c29f00b2081a659c5bb0d9217aa464c59d0bfe076200ac0151191118600a84608dc300543704051802a0142031c01500c532c600a8cca81830054060402b802a00aa1a9c01506a532ae00a8cfc994b005499f4c9b802a4ce2644c015258d20ce00a8832830b00540c24c85802a434a483c015120d19c600a86708fc700543f14c83802a3552640c01525c5310600a8f4893fb00544fe4615802a18525c6c01524b123de00a88f6959f00548434aab802a3f3a07bc01501ed2aa600a8d0a951f00546a5432f802a0cba469c0151a0921ee00a8ff68afb00547c14579802a46e2283c015206d076600a857c80430054010401b8d76141a00ac01511a6006c1668578803721ec0ec801a802b076400a4a699db229a477a83ff1c492a0641e8f1b0a6a2a040db4a8b8a263dec66c484390864ed2544cf1b107a4ae4540d1af190d20460f68cf68977011c262448589760f7c242480b8422040415c48038886310202fc05f007a16944014327865a0c9c1b84719826a015c38c471f80ae026438f478d85ce477a3c4c06d17191bde2de808127251a4e04088248bb71a4c174833689fb127c017445f84824b62198c6cd00461b4a181c38f0a5a488a0d2c3a5242a099c15a8219190204bc0d2830285ab0a5c879845a834b0e9490a8267056a0864640812f237206841b840d181a23a6a097c8230dbe) (ReplayFast.packedGroup 6 0x29a449441a7830e1a4433d84a5222e201c28a8fc720520d741c3901d028619dc0a28331183a14b437988410eb2069a6e7c3f307ea37240c386911b260fac6e6845b08d6370a6e6d137052d37265558d789b8b0fcc06587ed0d22364c46d81cf1b8743c47e348db9b26032c235847508b60f7657083dd03b11fb6065853d1b3613843a984a307ba364c0ec909508d22b823c0c549080a1e0438b47bf83424a6a3c0c8db039d1d4e6cd84e123fa128c6c9400787d6001a202c54902fa073a003c549182a125c7798dc30a921c5400381830d5621cc0e740078a92370c38a8497182a132c0e781af222e05f443987ef0df2154c7408eef1d5e1fb42da87bf1b8a36dc76180070ea61e04106906300e210126e2cba71d85370e60a8549092e3bcc2a481cf02fa236e46d87129b8341440ce4dbf9222245c990891c9af335e46dec0c3004136ee89b91b1052936de75783191d8525c64b883c112e536d6135829291371b6c133889a9b5f0e3498642319c2a08c47534dab8a921c5c6d4c497182a3bca228c52f08a1369e1658b6a9b47152438b8ece867b20d419e4da188fe2faa6cec38f0fce438c3f94995934e267c4ca83c108f63b5a6cdc4f12211365e30381d8867b0b8419e4d938c32185c0ec4d799af20082125c24b04693646089810b1ca113fe22c84ff08b90c3e0fa830e9b1f000c91b4d8d814e13ec2148cf29b170e3c59cc3991671178e2ef85e303b106fe1d581be9b13128c2704d878c8a1b3a6c2c081120a00a26c0d21715c135f61ec93be9af33ff4815494f8902253a6bbc69f219135d6251864c9ae30b2c5ab4d6d85a627326b4c1832219359e0f4807f23f1358e1658b6e83170dcc0c54d478302351a6add2f71061355e1658b6c9aab0fac60a4d5397de2f9c66c8b7a9a9b483c5d94d4b84ce0a3a6a4c2cb13e51f9624e85250fc9351e0bb80209a830a3c14b859522dd1bbe33d86ef057134fe726810b1cc934d610793269a574a348624d2580320fda559cae103b1207e56782ba8ea305bc3a8800c8d131184209416982d2317a181d28f196905a64d58169060607346a08b1e860705a40e6830289a3147c0b88c8686070c0c0b489ab09a207143448bfd18ba28cc28f881f18c205c498b91ad1791207e1c6881f0c720cd495f83471791207e1c689ab04ce30cc05a879b0b260d3430491c1207e2e5a344c1c509a20a645fe837911d228cc28f88bd18c24c5c0b88bc9190e476487286850d12315c8cb85f70b12311a268c81f17f90c0e69f89aa82d3315418189ab156634946958d4702d2317426886531a69351e97c8a331a863182695c1c3060534965b082c5163d2ace62a8303135634940e38ab31a5604645cb8c5d25ce1cc2692c3031356070c6924d438a5e144c1cd938d0e620464085936886070c0c0e74ce186f24b4491a46498652192494149039aba3dac6704303935634fc1d58d41163e099c5fe82d318aa2afc44f8e8f0206318415d8ce10c4a18dc3188c330606240c5cb4d4185a22ff269fcb6105962ff269cc37d035534d68248b1e9a5f15b484f4d2d8b4640ba100c6cd04021b4a57ac60922551436286876495cf239490f489382f6224c34c91ec8e331c6482f4883898a13b636d8547005e128427e83af09d91f760ca8b8c8797186433741699356070c0b4852f146505a62898a330aa21fa41c28c5d240e1d6478f86e70fb21f7444191650c9e2b9c0a291b515ea0e4c2c0816502d202341e54d2ba2261fa42a945678f22159a694c7230acd2ace96581c30e0e28cc5598c609a4f12049034ced833e0b840bd83a7219644046528cec9a4b144c5b091951465346624387d29a2f4244688d0472419092e1258e129a1f07a412d86cb0621342e2308d5899fb0e0c3ec4ccda4ee3572397c52f0e5e1aba63ac5b30c7e311e31588130f85207e1698abe8cbf162432f881f0fb5240e1d5819f04ce361c7ab81d891ff1b747d448fb8eae453a404c1f703b11c6640487c28dff1bfc1f340e781ce1c6238fc0e70e3d0236073808c801b039c006400b81ce002a3e1c0e70f85159e07385668fb7039c3ed472381ce1c8a38dc0e70e3523b608c924891d716bc8d88f8e8dd7145c32e86ea91b316bc46c8f8e91bf148c24981168ed31dcc3b4811c91bb046471b48d9930246c246ac0eb09422b3a462c55d1dc122f6382867289a311e423f8481163e310c6198c1f09a2163245dc4790fa5228e666810b02324cba44fd1130fd121f61708c9c8557083c155487185d20a22155c2ab01b2390a30ac5430c291bfe00984a88c2b1bfc347861490cf07a4170886690c307a485047d9a3023da422447d7854e33da1dec7e7081d0c861cd86d91e3620f41908754855b0b8415643bb8a3e1d5c418892b0dc50d6628e839b111a31d44df435786be44c20edc7651082321c95c867b02c6327a073c0e710fa23ea073ccfd11aa1f5c1ab852b11d61f5c073890310fa33f443883af112a1aac0ed85530fe61cb465a88c483b71f5c0ed847b07d623720edc0e7120621f467e8871075e225435587d711fe076c36d819f11760d1c44f88610fb2005446f435781ce240c43e8cfd10e20ebc44a867b0fae14541de83bb21ba153c36b835906ae1f9c46c880f0fa2228c47648bb92061b6c438819f1176020445e487d920621c443a87d70a2a23fc36b8c4710fa)) (q (ReplayFast.packedGroup 6 0x45c414b458b8f7611cc12985e5000e152424b88ab011224f480244bf8bfe33fa239c7bb0bca1b243658549000e00a40e1847324e2260429e808507ca0ed453384bf0b1640e225fc981234e149c0b084bf0339299e0f48ecd1e6d12fe29e8981030606549138d471eee343c21386b10a1511ce3dd86c90d96152424b82d91aee1274533819d1b36010423984be94cf35dc2a4849705b21eec2f286cb005206545339149098935de2a48007092e0b643dd86c90d9600a4455852714ce067427d804120a2007429e847702c201e439b4a67800e0ed416c87ff030606547bb8d0f04aa113c3208287019e1ac405090528f77001c01481c30f7649c48d3808514ce3fb479b828f05261684126861b0fea346e2bb82ed076a4402533c0850386469c4008d0304ba0aa41da8a6706e11eee00385491002125c68d87bb1adf066c0cc8d6f0d3e1b149bb91ee9adf12743678d9b1323199c4c847bb800e0ed42a48007092e346c0cd87bb03d242d418482e11eed1eee0038549092e346c0cc880100fe00a445587bb20024c4c00e826906e235dc3678d6f0b3a3d523ddcd810ad207b42d0929506ca1eea6c0cd6f19e609ac4a54d6f8d9e13ec33b8573208635ba68dc8010052340c12f825d05b20a344928287019e0ed41b8801d14cf27240ce816118f63dda4e4c183044e361a4e1ca670e5e27244e18cd913a1299e5388a7b19b2299a392cfaf0e4930466088e03022a38da678ce29021e39b2608c10f021637e259cc22f1c1926ee2d28cf292e338341198e2092971684149893d80f2186c2bb89fc90a31b34368859710a123be1fa901490a31b441f5881d87e617ba2d0c2930b420a3a403c6cd0da213ec3f7cfcd25c11e0647f8d928ee3410c31d8d931b691c563f186008d63140c4778370886f1a7c367867707ea10dc2e785da8cf3128c477910103b1173e0c48ffd064d0f7666585510fce3c6c3578a2a831f11fc55a402b8a2a2072003c007127a1ac2003c679000e00ac4c440078d6214542a48007039e1c54428818f00561dc42e78b39000e440c42c867b07b9173e5fc8c110b9e304a38ac5490e2a073a3b8c48107d62f8238ac6b10ee2001a358c7811bb119e62a4914680a7014c42245f58f7e2b3a21fc4f11a3506460c881891af109060ae92a681ff0904369402b81fe10fc35886790cf61524003802b039e14540c787ef0e2a17d43db8f05135226ec32989bc8fdf152400381cf087e1dc68818ecb07ea201c6e446798a92073c003910307bb19e425183f507e60f746e446b18a92073c003843f005633c4428443f8d62001c2a481cf087e1dc21f0c3e10b46252a358c549039e4af488b83eb1b0215240e7817d01fe001c60a8ef31d02154c38a87f325021fbc39686b126c636dc4b88ed69b0315246788dd91afb15243894cf190ea073a652c6f91bad2e363368d7c89d301ac81c402b8a4a127401581ce81ff03fc274893d8a92073c0038525093a00ae0cf85411b0212740ae86791efa00ac83c486185960b4c53b44e989d21dc61f58daa89d315240e780ff000e10fe0cf849d02ba1d8c0be8d4f0cf242e40ce836919e103fe2a480ff039d0f2e1c78389141d0e9e2748448831f24f465282e1074e063c8ef93a5171903fe88b83cb0ee221841bb800701fe451421f87f30e5a0ecc1658da7068e2cfa21fc00701fe45141bb8515087e0ecc5358da7068e2f5a21fc0070f5620f421f8ddb01ff03fc49e443f8f5a3c7c6ee8735087e31ca6eecc710a5a03526edcbc3189e45dc62548618ee20f2c003885181fe21423b8c0070ee21fa416582d314ee21845b6477190ea14541658a6b16dd0f2e2a483cb0ee21c546ecc3eb11e51dc61e58377000e4a043b887e90fe61d64396914f1b4e00cc5de47719aaa154a1e5c3cb0fd21d648a78d70879721d428a82cb16ae1dc45b740ff81f203fc8818ca5004207d4065905b0612342417283ca9baf2b8437045cf8b9e45fa6eac6ab0671228e28a88a29ba3032c6bc4dcf8196116a5d2cba5160a314a6e2c59b0bd5370e0219002925311fc39748e78fd21fcc3968ce0880b10144d442d581964c5416a4007800e239c49483eb005236a63e088f2983b00fc7af4bc19366369c60448e7800e239c1f58549039e00a40cf808111e5239e2a480071f56239c3894a699fd626964d2896913734c844dc48f38a9236a20c0c1770302351c7fe88f29253152438b47ed960a2582358c985134a32d44ba440592da4c844de4007800e069e4b389a3264226d20c3c0d7075e4c72003c549039e0fac01483f507e6069c20280070f02107c29e91170fda37240c387bf0cf61ac42b690e10d42410c2f583e7178224a4235819b14d124a67e3902906be113422582928d63001c1fa87ed1b92061c33d83eb222e0fcc3c081a70d6211ac23a80d718391ac6428893d0d611fb688b819f07d600a41f98405000e1e0420f87ed0cf6137440386a1208624a42358c1d978212047794bc18a2a30747b088589253032c6e1844b2051201e06583f31b26236c6e143dd89e2364c0658dc322562f041ee41a78a92069c0e7425b984a4c845c341a78a92001c3c084051b8a0fac01483f507e6107c29e91171b92061c3df869f0d2240446e780a9089a114c0d38d9308ea2b840ec8241100e169412d8257219d096e534825b1251201e2d481ed2686) (q (ReplayFast.packedGroup 6 0x464c38644df81d60fd41f98f7709be14f423b84270a1223f42f589fd04ae36d414482eb0041137e1fa83f30a7a170414b829309be07ac1b292fb1ff917f61fa83f3182a00a4145853d000e0ed411480d1076229f42fe80a9007240040cd8515019e09a47fc88ff0c763a6c148807b00a2165480b8eeb1d8643f473c463b817607b48ae90170aa61fa43ac81ab06fa2e7a2fec0d10fe217f431d861b0b420d9467147f1852e0a4c0f686b506ca09ac0ec934f0fe129f61da90070f16170401c89250332033c80284e104d207a435845c1810a17023c5c8fd2135170614b829303d207ac0f68ffd0cf247c2145c3eb05b214f4068828b08ee0fcc66d878b0b1709746e28254851714f40688007137600a416c83b51eee060c53e819d05161704020858b1f5929f60c1819d00824144802801d03d205824ddc25d04aa166c87c494b9ffa32c2403c4272625184e14b828f0c320d946528d7508c2330a11bc527019e400484040d1800e034496582368ba33d0c2a5cdc3052108de1f58236846308c41228b38860f17a412d423781a2001c2a4823708f2125c1838613076e0e1c0e188ab0da21b4c7d7869b0c9e364c8c189bb15c2189428a8a7d059233d45b889f90a5e152a183c3b706c60d84040835f25e62f1c12d85e508d60fd42348d7915c233cc66f425b8da233946eb423781a2001c1db83631b52034400383b706be08dc12d86130da21b4c7d7869b1b26460c14992c500860c1c06191031a8e4114010425b846e034400383b706be096c76581e90eee0a4212dc00701a2070c2e891a701b20edc1af8237178e14f497988ab1bae05842f285e126620f9c80a9253214a364c278869104b613822e8c00701a208dc0e192f3115643a480e904300a2460c0f48dd7017638c40898daa846f034400383b706c60d841af835d0a92070c97988ab182a149c2e88f770c2608da2e8c5d124e226048d385a1051e3cdc0b0872501764e8c0ce45d19296201c76581e9052243b42e848078ffe14f46eb85e11f0e113c06784270a16136426e88069baf1b4436987250b4a47ba6b2c59d1279184e3098850997f33cc64486cc93771b444dd86d28c271a6c65f424b8a0a19e211cc4871b26359211ac2350496386411c8eaa846f3b1c7588613046e3bd26e7cd931e6537263028e0a9b6f019402e825c9b6b07ac12b4b3da3d207624fbc6e3148920860e180068c27063c4fb40d187d60342082c56921990346003810501a20e7c59e86131042099c34f818319be067456780411e55208623a88209aef15cc2f74b3d84ce49bc04a803d2459184e80784690c260e7c16c8b3d0d3e060c66f918b033a01047d64b3da0d2184a068c105000e22ac06880d9038648f46bb8dab08d62cf26d5c481184e287c29687731b0f3c6c6c0c7e710352cf68ac8f77167935de45b8d4b8a2a2734397936f08a12cf6705910716790346082854901a2125c6a586c919be0fd42de8d790bde408c06592ea9a97001c455810503864564068847914fa3ddc687ce0b166f4d241154a7d8a2a27343978a7b1a8629f2068c007115604140e180d1166e27bc8744b37800e22ac08281c301a245647bb8029166e22dc5378e0a966f001c4558105038603440148a6f2711034606889ef0d9230544fb91591eee2a5645c85bd033217bc2cd8b3c81a330544fb91591eee382c9a480d094df1f04874901d208601847ea80511b9e02524fbc515139a1cbc53d8a7d120629ba4f7d01d2105174603c89fc820b00a4003810504ce0e7c2e889ef1eae27dc06580c31a8e2b3c252853d23d213843f18ae119e527de7ab8f431a96185c0f58cf319be2b3a4f7c39f038e099c3dd87ff2006004c400844f1962179410786090c36009c2bb82ed16491eee1cf82671e8602146a585a10c360dc42bb85fd257e1804176813b02ef09340bb819c8ba30e7c1338029201e184c2e28211050e174406580c31af2351c2c591e9033a364c35a8cf68ba3099c6a585d1205607ac8f48020850f099c40a8613073e071c01484730f7617947d9828719ed1eee4009001019e0dc400e8645263111ce1cf82671e861684143c12d0c350416003802908e60a1c3dd805d0386469c7f69253020a40542d08f37051e185c0d18253049a33cc3fa86cf0c8a0ed41b847bb8f760a1c044847300fe35e400381c31156066c0bb84a502860b9c88181a1005214f420f8cdf0f82312433d844d205218944f48481184e287c9498b5293d3145474089c9036239924e4c515005627e454a89ea836314bc39781b10aa233d43f48b5d26462cda3ddc28703360a1c044847300fe35e40bb84a502860d9417582930eef0fcc6c943dd852e0a3c6c983651ae90a1e2398007005222ac14380d90386260429e87c1086e1b2c36485e50bc223bc1f38a670ea6096e0b183dd0902096c60c43dd8a2a4d6401589f713de4c844f4402b8a2a0f743bb852d005628023bbca052642293221bc1c31302469c681825f04ba058403282a9033a19041da89c906e10a1e239800711560a1c36484370196337c326c3f51af110de2f085e50d921b2c3b88ae119be07641fa84a30c9a0ba46bc8f77089d0a1e014825f04ba200421b80c3050e351c0ce83b50b1601b46bc458b83421dda21bc25f03da09746818029010a0ed404084371eed11ce3dd85e508e6094c2c592b1127b) (ReplayFast.packedGroup 6 0x22412b8d6f216a07b46df8405049632f210fc0890a7a22ac13d818f04a617ac47e9004831f095c85a81ed04961b84270412387d6001c2a48f77076a00a429e825504ba07b40f581e91f2632cc28486cb0bc2092c1fa84e1032a131466f8d471ffa08dc8eb40d1906a0a22015c0070056048c965402b8056001c11a80d107d61ac2068c3eb000e048c0c7802b046a00a422084790f8203442f992f3043e070c59b85b888830edc1d18a6e846b0fac4108441031e00a43e080d1005617cc003812325e647742268235116d11362f991dd046a16e2220c123031e304446e8ca90882113429e864c8b7314542a987e91e3e2734564872f0ba906c60cc819b00fe1dfa015c3eb031e001c091841f076e14f41af81c3036200ac0f48f372532460a015c18f0246001c20f83b706c214f41b18f9907460e1c0e187bb01b24bcc0688dab0a2a114401585b88363063c0038123083e0edc1b0853d06c63e641d1838706ba070c3dd80d925e603446d581b08f77063c1f5800702464bcc068858187ea3ddc1db8509089e0d743dd41b18a2a189467a901d208619bc8cd89c90e5e11440d8858116851eee0cc819b0eff477c6bc45b98aa611443f389f513f24e844f5418f87d6001c0e187bb01b2048c3bf85b91f7e0344358818e8f77048c2dc854913e2109c2a487bb26264af446e47bba57a1eea3bfc0070386048c1db835f0452132c53c9271051e3cdc4f481990336024c05d824d0a92125c60a8eb11d0a3bd482c877f1cf527a600381c3024629e493883eb0a92125c4f44a79800e152409183b706ba16e453c8199033601fc04491df0042109c4f84a798a9216e409188dd08c627c20c7c549092e30542f9818f1c4a092477a418f831e352a2dcc4750b7127a660a91f2939f3f2480a828e8b73001c09183b70746273c2dc80d1203a498a4e7c00702464bcc4e789e908d2048c3dd80390ffe29c61f5809493d3048c23488dc939f001c0918a710a7a070c31280d10a9240748218f4b139e42d412e80930332125c60a903913d1273e2e286231f0e1ffc4e74a71800e048c5c84a6d84d63fa24e7c29306be0eda492c39d11fd2376718811b0226380a3ddcd9111ba39a206dc0dd01b61c8a1aac2f906a9048e2a4800701a2048c3dd87eb073e24944e3c60115c2099c29e89c30e1a464c4f649c384ce3d5c5e38213167a2b3a492c54901a21c3431c81228f77048c06885490f7615c438647eb8dfa1c323ddc54901a21c3400381230f761faa41ad16905d91eee394889b0db6071c8d1905501f6432400980cf0f751fae00386fd02451d4e10d87528ba3099c2e84729804e0214360c609124918ee81a8c9e8bab29ec8bf8a708b17165497543f186ca050c7fe428b8baa3b0a091c3eb01a2152438680070c7620d423684790a7a0a2c358802901a2464c66185f3195e3ddc33d86a10d4e32947058d930a2a070c2c583f10246154c3f487eb1e3e1ca4360864f0f8248944e148358a9203443868007051618ec358828b0c7620d406885f3138e382c45b49c7851618ec41a80d1000e17cc0e182310a2a162c0918eea906b20d454c463b939e271c14580d10a9217cc536870d0c763ddc59b4a6d8516271c01489cf195e1f0423c819b000e070c28a85530fd23c7c4e181e383c64d2492349cf8516271c068860500c24d2404a80390be608ac45b8d3e938f03442a489c70e1919363df864c938f0a2c06885f3138e32bc41089cf1c1618ec7bb49cf80521f0423c85150aa61fa478f89c3220637dc326c0cb0c99271e14580d10be64e246e488b6900f397c0878e148fe338840878e668d63070c91e458b94da1cbc4e343f194f21cbc4e7412382461cbc53b428b800e03442a483b50516162c02e81c3012606648d38fed202a00a40428f3707e2130635884c08ea71ab419c45c19b26252a26fc18309be0ba680a82e90e19162e1f5828b01a215241f8850889bf01946db93010b150ba629e919319c618b41b282e90b42241a1f8c3f10e19130629e84e107ea432492f43f18a7a11d48c9428b87e2024c01484c107e20a2c044807f1af2068404044c189820a2c06885490ea51306003854901a20a2c26f83f0807700fc01d84c089bf14f404981992072125c80384df100e27c226fc3b500c20fcc1f58a7d09bd0fc614580d10a921d4c2e080d105160fc40428d8487e3032c0618d47033a15f41f885088b830a2c06885490b821d4e614870c8b830fac0688549092e170416c45fd830602242fe444b83221d4a145c44b051603442a487f08f1b338c3c68365178d1fc6386863b8a7a11a48c9444b9672024c59c87f10516001c1da8029011201fc0cc819b1af20684252853d083e142c1f9844b089a18ea59cc3eb01a214224ddc36504d60cdc35281d88fe30fac657828a8ea70ce43a983368f1b14fc8c98ce313761d4e17382151af114267bb85088cf30ce419b824f230d17063ff83f30b8117f603f85fc8b5307b42d4418983121e3231dc297052607a40f683651ffa19e40a145c19f0e162a284ccd50b150a2e00383b501a2152429e83eb07e60fd414590610a1217040c180890bfb066c3c68d788b83401c2e080391af212948f845c1a00e00a404285c111fa079c0cc87528a130b642c580cb1eee35e41738ce30e190a2e145853d000e0ed406885490bfa11dc213931309be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17461f98c888b9f374c0ec45c5874a3fe22e0c2cd150d16e67c6858f870a1444683458b8d8645da2c0c385277a1cc40a280a9061a4c94149457798362c145c54509936a139c4a144fd948a139c4f044ed96e2139c56d44df8b8a40f2264c1e90af2458c6b28a66898311ec61344bb9942250a24bc47f136d08e620f823888e70684624445f872624220d3c525116100d601a906a8247069c0838122889b067c276424d874a34d202fc24d00bd112e36e84fc87970e341e54441800e05a2160c40b058110de133881488531b1c39d43dd905a1e220fdc58f03f50f560838728876f0ddc42643a1871a19d210ecacf04390e1e1c48876865314e4448430781b203ac65e42e987160e3c1c689f885530e2c1c689f285171d7c8bb425b8a26096a143cce90fcd096e1bc880e849714541bb880e846f0f343d6423590821d9467d421f99422c32057cf270c7e1cc437180b9015e182c3068d28842f1d2c00641e39f2612ea0d8c5791e6d069e5a582c5160d06469c08b5082ef3b2c33481d8827710a49c5412399ce00ae1688ad680474dc40d54007800e008c1cf83b70276152429e802b0e1901e609189168057001c01180790306071c015869f2072069a09dc0230ae201e601580070276008c0e383eb005201e209dc13b0a921c3429e80070046071c1cf82670056069c24e83f3032217443048177004e0dc427a8fdc82ef040407d857d0ba2071c0bb914d200619149b54177838e0e7c13385a1051e186c2bb863105da18040bb8d9883230e7c133847307d61ffc143929e8277001c45580230a9204ec3f588ab073e18e44e3413b800e008c0e38267238218e482a91a30ba218043508609004e226c176813b027e4534147824d0339063e01386c12311034688287e880d70e143ec405d99923be2011c0230c0a01ac02e802301a206441f580290f82063a068c06b00ba008c1f9885108be32fc36f87c11bb101ae01186050a9201ac38683eb00ba0fcc00381910a92070c29e806b004600a43e080d1182a125c36489ef204613a49298a94832300ac011892e831f15242f98c15092e3bd41198eb080d7001c455805d004618141d1806b01a300ac497822b1c1600f40308a70817745647bb405d804618141f5805d004600ac2f98d0f125d01761f5802b000e008c49780bb034e034402e819b03c5034601480d11c1623e440e40d191561ac453740bb8a92305424b828a80d714fc2f992550bda166c2c5859507aa165c14884c5081a09a4828405d9c16381c2cd881c804701740038023076e0e8c015851525e601aa02ec0070046070c1db838706c60d84015851500ba036405d80811aaa114448c40bb800e008c01592f304b60c1c2f088f3034e3b2c6c9873e80d725e44db920f136501761f5805c80cb1b7c8aa405d800e008c979805d0b02008c02e8007076e0d741af8bc70362001c01183b706be2f1c1d08361005622ac01492f301020fd47bb8d79236e034466f405d91e6008e1f5806b0046001c2a480bb00ca070c0c7805d05d1063e0e184df00cb0e740c787f500ca085c9299015139e364c8c48870831f1a7c0dd91c50672176c1b282e700ca085c5e385c0817701ac05d805d0052001c1da81990386469c7e4901523123cdc26040bb9eee00a4011802b04aa07a403cc7c1034d01ae1f58023000e152403580790bfa0e7410b80bb031e1a7c386418f8896032c0f5825f224a0f7205dc8ab0f1901e67bb806b804601ac2fe825504ba07b40f58cb303220ce2035c3f30a92001c01183b500d601e40f481ed0a7a00a4015824b0176070c3e0819909c2034633d8515080a36fc1cd885881770ed4035807903d202ec0f6853d194a330c3168199031d01e612b83f3224a034438686c907ba032c03f807881a3449445586130bd6032c30c9187036101ae1f9825d04aa07b465981e903d614f412584e100d601e666f8d7880470fac4108079000e008c1ce85490052034403282a924a640544e786410b4223fc1948623049a093c661870d25ca10da03cc079012601e4011854901a2085c1268251043e08d411b89f1084e4c4c49e423794da49a211ac56d203a27c42139313052e2324386869f0d9d087e03c80d1049a008c10b8549092e001c1ce86ab04f6060c10f89bb0c360a4210fc24d0a92125c003839d0056060c19b836505220a3c304859f01524b942c9899481a3008c003854901a207b410f818309921c3210fc53d23264d3c23040d18a7a095c0689077046e32ca068c39d24aa08d203cc3eb0a92125c01180d1042e001c1ce821f046a08dc65981830cf201e445c42378bca1c3211ac39d11561aac2f58595030619e210fc029182a152424b802301a2085410b8007073a2084015825f1a0607b40f586410b9e26ec492832913fa19c4312939d0a2a154497287e70fd2268c41e875902464764582896c82472c1448840d18046095412e81ed07d632cc83b40239042001c01191a701a201941549253202a273c7c386411e6e15cc17683b505110346068802310423fb402e90151e6e494c47e8007139e190492991a71a36186a068c25503d207b44108023000e23bc8c491a700ce494c1da80d080473ddc0918093000e0ed460a8549092e048c410802b07e6066428a821f273a264c2a887e70e1a0ed40cc821f011214f411a8253004640143c588b8846b) (ReplayFast.packedGroup 6 0x2cd212dc7590ea1035601580d504b607244f98b6f129a13ec22089f910fa076a4fccf79167d253627d851516e227cc0e4844107363de4900885902c619ec64f8b408f1b072422044fb96da27cc0e4894d15ad096e06a90ad167103565b680d519ca096c0158b6d01aa27e42968cda86af0d1422f425b96722db401589f316960d5c12d8b3e86af1fe40b1855510fa1d9212dc38d0a26096c9a58b6084b71a5c12d4279811e46da12dc313071a14bc289920104b60c7418c8f771d69035627d8b3916da00ac13c8b4b0a261bbc06a8b6112a21fa43ac8f1f0f1a24ac56b40d58a5e440c06a935d15ae0e342bf83bb059a2dbc5ab8f1b256e29dc2aa8b3f011e058c1ab815903393106297851300ee153c3f387e906421d6413e873089f700ac4f9427993e62d2c1c6851304f22d84620845da6b61fe213ccb4b25020e341bc852f0dae2b5c59f83bb01aa4d7478d8555062a1d5413c82770b25115e34b86cf09f6366c22e8457254a389a0a6c515071a14bc3f387e91e361d642aa81b91e2e05344df4c41a40205ac59f4b39988207245b68cf3167211024a6c3830a5e144c36b854f24161fa43ac8f1f193a06ac37482db05c209f44a683930f1d33ce01589f30a5e33cc56b4cfb811a06e2679d20b12ad31066208b6a99cb14bc66dc51301a2153a620c02b16da27cc297851311322d2c1c68379182b0ef43ec8f1b0aaa06e4555c08d0eb21fa4207408d80ae02340d441858a5e3c6c95b8555037249d42e481650309054601681508ea30e049d380ad035200b43a844df8a86137a3b1c1830d5b1ab42e583388c47193c3114185805a1c7a015c1850056070c5a54185830a00ac0e18b7e861f14ac9058ae8830b07040e18cdb005630544c48cf319ca15243b186b702ba061485b83af112a1c5c6bd80d719f6118455582e50cca0c3a3b1ccf3181242dc0ae83af033e353c33587632172416c172888308c21f2c2038c4099f7449c6784cf3a6be33940b4852b0a9e1fa48828c0a99cb001c66dc1c30ddd3356334846097b707c45ed4af58e621b8c0548af4999f112c11c4ca98d32137a60ac1c1005632a40e18c0d0a2a0e646048c15197f11043774cbb8a5a1454905920f161132ce9058aee9953070c0158c0d0dde001c0b48ced0a2a2ebc34593ae994b06444c746b1833e09fa241cf1f0eb20e1439891650dd202a40a28609090504de1cc86d904c60e0428a895123424ebc03b87e70fd21fcc313868b0c1e1d543ac854d0d6204dc0d4402b838200aa624c7591e3e31220abd0bf02ae050483c4185830a436a2c5c3470b151af67838ecf0d7a3bf264cc4950fa531f61618b2a98b72f5c1a28acc84d309a48154c4992561e3260ac67d10b130469068b2e979b1b146854bc78d16216259bcb33241a26f2015cb3700562cd25c8c759023226fa015c02b08822ce45b64b8b8fd22542015c02b12ad2cde59b82cb12cd2cde59b844105962ce44da4b43858e24ba59ec66b1a9e4edc36986cd05ca4b5a59cc0d112a12cde1d886ee9627424c8984ab78a3e1b5c1dd8055260a49d23c9c5250f252aa67d3844b1b252a6669784a8952b0ea434c8a8f82ea43ea540c609214529f6009800f032529ee70d8e1e842f085c6004295a6a20a5253cc17f02ea15e2538c2150af129be04792f08e7b039c39e43579e360d5c5408773042a0364060902b0041223e4208765111d0b9e1738155233d29b628c8c7c8d3b1a747a7445987b611620a6c135029a1c7a533c53518b51d460a48750949f150c07a8639193127d616389ca93e309b464248b391660eca4f7c1c113fd27ae0798020836306c40a991c293d33ecc9be4217842e2d8a101c203236d0d5e1b2835683db17940f6825e84d709ac8ad473f811e1cfa17fc3a905fd1cfe39f8d02849b01f401041f38d324b240478a85041e358412a824d199e03b40f980208363099c0d844df87523e7c88c84df0e05273e0a98159004127260b192328363359c0d849c79906479a4e0c08f13773ddc8db499583d246f24b9c269239d24f68a8802092130d1c22f48f3893612c210bc2c71581054610b815083af07540eb875491df19541bf88428e4307d4010400d8e420032399c38f0e664672338c6990ce122e65898476916f2adc271474b8e96347a2c1c3850b0522c60f48f3714ce40948d9489199d21d5a428d23910a121de19f845e90e314744df4851a5721dcc643813501c619fc3a843038cfe0c0a426c7e325550a5689e8294907f18dc2e5883588d60ae2046c1350119208632a834d076d1ace38286970d660a7a40ec70523e90a7e34b829e8fd70e3c42391d919c21d949cc47db82c6100a3ddc0b506b11e362898c568cbf17dc32f46b18db20e649d787a70d061a1c358478b92e602cc578478984da00823bfc67316691d2e3b5884519751cee16589b48e5f278416689cc8e530b0c4f046ef82463542364ca451d1e2db2363c66b0f911b0e1d182ab25950cf69e28c4c83e707cc641418583d21b6c690826907520b840cf910103ee07d454781851ab20cf420445c584da1712360c36506191ac639087da8cf3099c5e64675994224e2326c6251f0118c610786ef1509188e0f48a6713820c42309c549149d17f61dd837921ca0c8413c86e28bdb2aa41b7806285170a2c01945db933647fc58a45d5907e154a1ebc3d70835)) (q (ReplayFast.packedGroup 6 0x1542074c1c30756067c2a4810902062cec8c781990e2607ec8b080e90fc6198c7d783110d823eec5dd82b483f72cec0bc8173231e040c1d5819f111201a43c4836506da09b413791b30d824b0494b8f9b25220c1441f845a806b04d40fd87b9006904b65e28c7f18a50426096802584522cec0cc91170206070c0d78299004903a659d8179222e151408183ab20c2121c4128fa11e4227c415f402582d214ac2a48711046639b4714810901d20092119c5150a9e1fa43ac899d11d104b61d584ff0386152438883ab0c9e040c59d918f02e605e40968789253e00441b291b325823314895845b0f2611e4119858a8f8714543e1855084674ccc7678233045e08ec77e8eb71d3e166c827492797e231fc5d444ff82062cec0b981791555087e0b4852b0a2a153c3f387e90f8613fc41e875908fe087c63f920d15e119d63f487590fce20f429584ff043e31fc1698cb2843f0b4c10f8bf089ff1fa43ac87e7107a14ac33a892709fe2682493cc7f186e25ea3e1c7f30e5a1fa43ac87e7107a24a490687c28ceb19d44c147c394aa294c65a8a608b17154c3f487590fce20f42c5920d126224cc8bb89268b1729545328a530b1629823c5c0b50f1510762a787e71e361fa41cd91a110b21dcc95c854d0bee16cc34184cd0f86437404d841c923f247c8ff89e696832ff4598cf7918192afe10981d8849311a415c42338466092475b91db1c51238624a8fc491b718d43538cc28dc3107c4704273875a1b6c4ad8b2506e21b841398cc28beb14f420f85f48d8b4b543f440d78cd21b1464180d6860b198c182474389e246aa074c74301d11b1633486630d8a236a555d29f0f120d9495d4305860a36b23c4c789253d292e1b28bdb1199267e1c08515035106f60cf81bc933b1fa43ac87e7107a14548ff873115fa31fc5994999a0aa3db48fb495b86ca0b9464182b69253249c63f893291d31cc49d3894691b7320c6ac412d825a4a4222cc54912b50306292841f01e603bc0608459004122fe36d854320e51f7e312874a8f1b17a412f42c581021e3427d808102de2c7c16281c913551dc6597920f15f901ae599806b166114262bf8ca1054e269a27fc511129212ee9048ca084833c7c11a416f89f605bc2888241125202040e480070a123d4425d4225885608943ac8f1f19421b8c4a34241810213ec01581c9000e246416289e080d701ac58d416f8102072427f84fb02de1454003824113351a6e04681b6848314bc84887650eb2176a0b7c4fb010213fc34d8241000e14bc3b88007072e14bc3a789b5128621744db8d87037206dc071816e8e9f14bc6c390908d37001c29784fb0db622ac3e085150d361d3c3b8c9a31a2e2c623a7c3850a5e361c3ec86af13651a6e8ca89b489ff020427d802b09fe072434d424d8106093234dc0071156132452344ff839213fa2b7d049241614b46658653149513fe27f8007099113fe00384ff122a0b144ed44ff948e1b6c0038a450f82278448c84e9a092290c3298a2a899314b448c920b13c1115e609857f161911264cf899d0fb2266221ac007131a15fc49c42fd870a1d3a153cf6b0891096e49c8cfd130905be29783850a26153c620825b0fd104e604e8020817733542bd408182de13ec015808102d22ff4519838b0a5e02ec6198c5f0dae0de41618b1f0b1e3c6c67491050372155463087ad0536058c3fc935d0eaa0c545e440bb98be0b0c58f80c911620b1c55f408182de13ec01584350716020405d852f0272110416382a722b22ad45498acb06ee1b5c2c791051e361eb40dc855526ba0a6c93d42a7a2060fd42644139805613ec0b78081086a145405d852f07160ddc7d582c7058631f458a8a5f0dae163c0478f1b19d21ebc2b781b90aaa2cb462b933501c60a6c0b1835b278a194409c875484f3329c59640bb8586115c4f08a45058e273439f82a71161020601584fb02de10d476585490fbe13a422080c92206020438984ff058e09e43b880bb22b22a4c34d82fc89d30e2c881851519ce0b0c1f58ca709d22cb213cc08f0e7e09e468185bf1b251f7e21a8a4508ae1d440408cdb0e5314b45234457800e1ca221aca170a5e10d45f58511181615fc58383eb17c211ec0688550886b285c1cb852f0a2a10d46c381b901b20fac45f86250f7a303488184e8886b001c21a8b0683030fac3e540819d96440c040848b09fe18cc316846102ee364c0fb905b0302115a27fc0c912e622fc1fa802107e6236a274c6970db6107c245853d1d964804926816301b20fcc6cd84e1117e0fd413d81770a0a118406086cf09fe3652040c6970db614f4765866b093a0fcc04087df09d22e3449d81d88f5f20c441c8f1b0e5606dc4e49164886b14bc68b898882df13ec21a852f072e05bc5fe8c5d11d214541bb8c1518bd05be27d843502de1eba120c24113f300a43e0416f872e14bc28a83770496480c900854f194e0a6c07080e30fd21fcc3ac89bf1e2e00b409a816f068e0c5463786d70f4d1ebe27d852f181630241c287d9070a144c46883970e9f14bc9008aab24990dbe13f836f002905be0b7874f0e3623049408900886b00ac519802b09f632fc2a48717142e0e2c5218a450a2a11c45238fc314160d1c65a89d319de49d43d78a2b0f5202a43048553086a28942928784929b09fc1b787c08ea31ca450b44fb81aa) (q (ReplayFast.packedGroup 6 0x2c27f41498292042215fc5e51a29002e15f800b0a2a0a64177830508930e341c286d70a5e153c90192010fd21d642a6814d01190c16058800b1286072458342bf965602c60588515004a0c1422482bf0fd229ac5234449804a02c4182800b123200942bf8a4f14490c16058802514890036297854f0fd21f9c900924d0a9a1d5402b800c81630c1428a800b136a31340e4852f0a9e1fa43ac93a7016e4e0c3f38f1b0532052422484e50162120a272c52f0a9e1fcc39687e71e36480c2aa82cd01b2058c6378acb196a404c5ea44498a5e153c3f48759274e0e043f3844904ee31cc7a9832117a9120e60988d702111126297854f0fd21d649c1814519421f9c78d8177089215540b18c5f0ff2347c5ea44498392293c5f741779d961a5c6ef86350c5e320c0bb8d950d9d0c1628a852f0a9e1fa415fcf1f07061ba43ac892a84cb293c51141ef81221e743d791ca82cb023495c40b183921162005c44903de14bc28a854f0fd21f9c08388a3057e002c0b480b105c205941d2913116190596170839f01b721f48988b32816314bc2a787e71e36347c57c406b8b121072005c2bf03de112429785150a9e1f9c78d810700d61adc012829909963b2c1428305073e002c5998a730ee6189406c83f307ea0aec9088365119a273c94b400b8a5e153c3f48f1f0eb21f9c78d86d71e4e1b8c1c28731193a162405880ab05b6036c57f8af3073621648d087732572194406e800a81b714bc2a787e90fce0e4c900924d0a9a1d540b280db04c90afe0f788a3089214bc28a854f0fce3c6c083806b0a920afc0b48d1f25f235145774449992207ba20cc0250a921c3496581ce860b041c7d542bf9156184a0f7c10703dd0a1634f8d6883df01ac01281ef09fe482c29692f9148d09ce2b3921280d709cc297920b00d509be1079364843b273c184406b8a2a09cc297854f0fd23c7c3ac87e7107a3c6c137839f015a0c140b4910300d62cbc1c28c9d0e62459479386e906ca0b9405481450c9e18247dd83111ba608740f881d880d71454139852f0a9e1fa478f80ad050a01ac156920f057e1dc2142c26f04e61454297854f0fce3c6c41e87e91e3e0c140b49103015a0e7c1428393249a036431c880b22fa48441b2893c881314bc2a787e90dae0e143ec854d05f90c1629780ad1a3e0a1403582ad276a2bea142c52f0d860afc5ea4273804a27842748a4484df1454137852f0a9e1fa478f827305a20a1420442738a2a14bc2a787e91e3e228c139840884df0094137852d04fa11642b78a4c84fb11644f3426f8a2a153c3f487591e3e09bc13e920b13c509f6905917f13c909be5168d1313b9042695c871f0ee503a690687571e36317468f8bd281cf0fac0b440ad860a042401282ef0a2a03a4255815d04de14bc2a787e90eb24acc170827d10ca251c4be88e9133e0e4c05680b7240249340b280e70e9109f6177815d25660b8428a852f0a9e1fa478f84ab0b16145449b884b07260bf2137c15d0a2a2474486857f122a4acc1b481fb0fd225442ef41fb9e3e472c24140e9860a1454084829904de14bc2a787e90fe61d6447480e910ca251c4d3899f016e05240a292b305c225f41c992010e3e4932074c52f0a2a1d6447480a91e3e1b5c1c28c9d22ca1b8c16d82e1028a18240fd84190a1209f422487a708b60e4c23c80e8883324fc8bf8944860b0c140ae825b0212009427292b305c2149c2978419241617122efc7c102d117162978b2f14c62bf428a920f06920e4c2a78b33249a1f9c06c879720aa18e433d8a7e8b17093c9d444198a5e144c2a787e902ba4acc1708365073e10641c9924d01b2486220ccf1f0eb21cc479384190f15149e012852713a20b3c4f24527860a057427f8ff50c9e412227fc02513c1139628a890b0a5e1024905852f0a9e1fa478f87591aba3c9c58084198c9e120a1b6caef161246b4586430584de14bc9058109256a096c137852f060a10241cf81090a2a153c3f38f1b107a1fa43ac8c1108320d941708afd0ee20e4c59b924d11b603641b644198a5e05a468f93b5166e1b6c20c920b15f9106617081bd256510269058b0a860b09bc29785150a9e1fa478f825b02120a1418292b50a2a0e4c92680d906260e7c1b2921886db476c3cf4305873e14bc28a854f0fd23c7c3f3920b0a5e0afc1709131256601ac36d81bc857f2bcc8bf8afa850b482c139cb0322fe2c22137c109004a242c1cf819b25660d94170921920d2227212dc3b103dd093e3278ff4846732ec754421f872605ac34084e5240104262a481091ffe07ba0fdccc51a5a0c420f7c549004a073a0dec2e1239a01a44e74109821206f431c8c9b255506f622c8109004a0eb40ce863920aa3db44cc82b706ca0dac94b90d504e629f2084c2e1239a1b6c03489cf252e436c82a86411b6103a64bd841912e9035e9b085f080d3068c2e2404d9316096c4c6402583820134012810300d2224c1d5840902f2065418886c1253e458415d82b50c5e093c19786ce80d3198c06b404d83861164012cffb01d2034c0348b3b231e49740cc8c851f7607bc02680250cd6097c2f49362804b0094034d18f02121b04034410983862cec6be8179231e445c2a480e90212222429386690cc60a140de842503b207ec2ef8fa083f7171c368410981d214540e1911702d214ac10f87c30cea) (ReplayFast.packedGroup 6 0xe5c13c8b0681b70bbc00582c512a20e7417087e701b61fa2026c2ef0016035402682c4815b42b4012404d872e0132012c0ad05de002c015802501aa0b0c50b81c905de002c0158025058a0aec056c0e9004b1454177800b058a14ac2a787e90eb203541cb920102ce1f9c92680e301c202b401284ab02ae0b0c0a8d3710ace4e0c9d388d702a1055e1cb82ef26e2159c0d481ab11160542094c2c30b8902b628a81c905de002c162852b0a9e1fa478f80d5072e465401284ab015a4edc3278129275226d2094c94710960bf2056c397240205ac8ca897d10a60bf2012c2ef001600ac01280d502521d42012c0ad07020bbc00580d5004a145416289510fd21d6478f82c3039224ac3748c0a8253072401240b18d060032056c2ef004a002c16280d5072e14549008163039225443f48759160e3c5c16381451a02297a026d20102d62be2012c2ef00160b14295802b004a03a41c0920b1236245c3ec891c804b1454177800b058a14ac06a8397004a0b8405680b112a248043f481630eb24e0c16181450c760132058cd11209902b628a8951232a1fa449f894523ca251a012c3970a2a009428a84cb015a02c4078c40917a903a6177800b00562782058c0e912f502b628a934a804b0e5c8ca920102d624da005c00b015a22248bd81f102ba19ac9c286c1004a152405881290392106407680f10326055c3e585e9227e3e94389856b065e1a3c6418606825300942a48129004a002c05688890302057c50b40b182ee0ed2056c00b049e0604012851504b609f407680b1015a292451a857f144e07ec5c540ad8016093c13e80b101da096c28a80ad03020094522857f08e228940fd87e92766099451c427d83020094521825b015a06040128515141632d43d687591e3e24ac4fb425b815a0ec40c0802513ca278c238827c849f096c056c181004a02b40838320815b093c0c0802502d202b415dc52b24162462056c24f02d214540568181001600944f289e313b224341c293b3073e1fa43ac8f1f193a357437386e905c20b944ed864f0c12275c8b3920f03e2247c4ad8d23157d093e00580ad030200942a48a1725960c3438641778cd607240ae87e502ee1f2c389913e8303002c1b6824f111203c420c80ed004a06040c982e31a9d03c60ae866b0d8203c410882b506ba353a0c0c7e5030102c605882ba8833023c90e43bd924e2fa21c3c83110723c6c39585de87071d642b3421f97fe303c10f8bb2849f002c177850907060e1c1278377095614541de85f12766317a1dec3770fd21fcc3ac872d0b564d7463783511595093e28a8377071a14bc177815d09560ef47fa864f08321b9c127854d106110669d98b20877b14541bb87e70fd21fcc78d87590e5a15541de935d165e0d4453143bd871a14bc2b383bc870f14bc28a854f06da07241c382e1074a1f9c898845908310e1e1c1836d0392176a1c1c50905de002c1b684ab05760e0c1bb838709ce17c612785ab8a260e3429783bb0a9b159c2d5424f82ba1d8441d824f2669139e1668aca870f0ddc1c6852f095614542a6855503722cac57c888714be023479c83868577440c0ae82e1074a47340c18d690ea63fd40ce86a50cda04ac0418125119a076401082bb0c06029a1c1c2ef00160db40e48515093a14bc0ae84ab160e302c1c184e7106220e478d872b175e0e4c2efc1b70acf3c6c36b81b903ae0232273d3a909ce193c83c8bea8a13002c1b681c902ba023c28480ed0bb617c42b3819d02c6155478d83ba8acf159c3d58f1b0bbd17c6297854d0bbf3fc42aa40ed85c2083c6b091cd231a0084076826d1029176e28a852f0a9e17163f38f1b0b172ebc68f8bfc8adf2ffc0b58bb28a130db4047800b0a5e0574058819d02c614242aa8f1b0f5615341dd856797aa32d4637454d9e361eac1de8b2f196a2bf2284c36d0392002c2a48717093a14bc0ae8515160e302c1c1850922ce131483c83eb1f251426327866d0cca1b9c4188f1b036e4ae41c98bb50a7e271a1b6c549004a002c1b68889039e057e8bd81f102ba19ac360815f073e353c17282e30a110ed68bd81f102ba19ac360815f22061f9476587cb227e073c1da85088a4f1454463436d86da14bc40d430d861a15342b5436d804a152409487e71e3602b429780250a920db415684190d86073a20cc5490e1a4b2c606436d86da1f9c78d87e90016106436d85671a3e05a43e085268acf1d6490689788a4f1fa43ac85151942176a1b6c7e71e3602b4297836d055a149c36184588a4f152438692cb16190db629387e7107a02b4005836d08b20eb43f48f1f0fce3c6c2a681691a3e2bf47938c9d0dc6193c172860922ce348c0f881d90426256a2a6c6db02ba127429f830d1efa182401383c68a4f1fa43ac87e71e3602b429785490a4e4b2c2a686c30e1915363f487590a4e15ac3f3883d1e3602b4005836d061a05a468f8afd126e35745784527961624e46ae8b00861b057446d85270a9a459c186938503e20b946418d968a9b19b433285ce8a4f292c33286c086db152438692cb06d914263f1881e89ff28345268c7f146d13f627e8a2489d3353460744e598fe282a241cca10eb2291c3f486d48643285c0e4891883ab1fa42a6814c830b1454451838d030a0754190430598e22b341a3901317ad09be2f186ce81630e94137400b8162)))) (q (q (ReplayFast.packedGroup 6 0x4ec40a58147021105f60268015142d04de0d1813682bf1f0458f40b190aa309200ac01502fa057c28a838d0a5e153c900824b0fd2058c3ac8f17030a02c20bec01502ae14540be838d0a5e153c90087e90fe6058c3ac872d26ba02c40c5834b03762be48098a5e8163002c058417d809a002c50089e1144a120c65087590f5a1fa40c58951141630a451940158a2a00541c6852f0a9e48043f4817d02c61d641b9880f1e2e06161a58145033a06ec0478a5e802b00540afc04d02f1005600a851502bd06061f7857c82bf0e34297854f24021f9c3f487f302c620f4396817d06e6062c986880f19c20d2c0c081bb165a2be43188a5e802b055c00a804d143e32645224015809a002c1fc8029140214545278015148e28cc1c78859004a19ec3978a851415055e0ab804d0a2a002c0af8bf50a5e153c3f4875900162c145bf400986ee14541c6852f160a053c3ab87591122172478d81850fd20d2c2aa81b912a20b5c02b80090f0d02b61bb82dd015906ee1bb8515071a14bc005824b2402153c0b187e70fd21d640d481ab028a0bc417b8277033a1d5404790eb1a79055e0ab813e83030604564901317a5060656581f317a90026838874d001105f61bb851500161f9c3f48f1b0eb215540d48163028a34040be415786ee14541c6852f001648042a781630fd21d640d48145033a023c0ab817d8b822ba209fc04d027e28ac0269321148905e63a889f282e72f9c0a78b7a816302c4574415f93f6284c9908a1882af0e3429785150496153c3f4875925a22c14626413f80162802071c16103424232026c1c303821524005804d01c6057c37790550ce6463c59d80d3027e05e40b9925d00421c5c1d786db033e055c3478695098a0f7c6d6415782ae32046ac415f8386057a0bbc19f0a8e112c1d781770cce2f3430a4177833e149445f84a1075e220c05b87dc82bf038c95781c10ddd055e64085d682a3149426184c509420f6c0df41378a4a142c211879281c7070c0a8813701c6070402681690a8205f481c911707d600ac0ab815f090211fc4a782d1161d057e28a867b0a5a15448c888190fd20e646c587591e3e2d3c34f91e117d9055e0a8804d01c607040b4854102fa40e428a867b026e1edc21a8982826f070c09b80e3038205a488b8157161a0b2c56d415782a2038c0e08169222e04dc90687611076055c22b82cb09d9055e1688bf082a3038c0e0804d033e09fc0b441378382002c4a4896d0386054409b89a082a301340e080e30d6226aa09bc98f19420b0c3ac895d0f5a3fec081c18b12fd038e071852b0382002c08181c3026e054465b847f240e2ba20a8cb1505a22faa09bcc3f165a125c90341038382002c0e189b712ce250c4c48025058625e47fd895681c7070c071813702062be41688bae8207070408141378386038c0e0897902073fec37740e38a5607040e1813701c6040c119837d0a2a14ac1c4833f101d040e28a81032765038e09b81c103860134189800b0a92038a09bc1c100160c3c4b341038fce1fcc41e872d18fe062c4c740e38dde067c2a2844b03860eac0818b3b231e05cc1768713164a04dc33380e325221f8c1ed86e10b9a49e437b86d0826f343426282fb0da608041ec85e11b59038e8fd83ab033e06ec0bc817303323214322826d164a4a7c64485e104bd02de0ad83db098902c66508b8e815b0cfc55b404d809a02c402681c113460b4458c404d809a070405681c301c602dc094911710ea2d32071c1c1015a0134071802b10ea2c143ac87ad0252369c09b895882532c143ac87e9025104de1c582c3261a2512094c3a70961038e88b80ad815a07040b4852b12a21fa43ac8b052416036e0058ae8815b07044d589510fd21d640058b0512cd013602680ad038604a409b80db0a5a038c581920709020fac5ee40db81b62fe209bc129038601340e0895302ae24fa094d117015b02b402680b183862fd2056c04d038205a405680b101c70b441658ad481b72c6c1618b5c816302b402681c112a60b0c49f40ad809a002c05680b105a22b940128ffb15e502c61688b1a815b01340e0800b1352258c0128ffb12e901360e0804d015a14b405882a7160902c605880ac816f445c01540b18a5a070c005896124162b7a056c0ad03863292056d117001602b43ac87e912a205a2026c1c107621bbc0e08ffb009a002c4a887e70fd220f43ac8b05015a31fc4af82d115b902b6582896d18f22bb2026d11702d1009663f875f031500360d084a1117d002e28a82ef00160094006802b009900960e48025215a0bbc00582c50a56153c3f48759001a00ac264891e809b1d4406a400d8a2a02b4006804d05de002c06a8397004a0b1429584cb2402153c0b187f9025102b6056800d809a0bbc00580d5058a036c09b83130019008e03b860f08390036295854f05861fa478f87590fce0e5c9008167249a038c070826326e2008c0a880b70162304c36b8f270ca20032058c3972402059c92680e10db202c49d741578586261209bc2ef00160b1406a804d01b60e5c900816b05862ed409b8bb281b7002c06d839d05c20bbc06a82c50a5646542a787e70fd244c40e4887d1379036e02682ef001603541cb82c5232a48040b581c912fa04dc4bf404d85de002c06a8397004a013422e80da81d3193c41540db809a036c177800b01aa) (ReplayFast.packedGroup 6 0xb1615482c486db0e4c1c68bb0855303c400a91bf05510c165bf8cb516ed0aa60e4801501020aa41828ce518dd0c160408c09055202045cf8b6b18de239c990830d12a2312c1c0836f18b90aa604082698382290a040c51505520bbc040826912a21fa43ac8305072e1024605851505de0e5c2048015137e3c5c16380a9028a265456543058382285c00a81c10a2a26fc78b82c7015205144ca89cc85530704154830516fe1454297854f0fd23c7c1f043058a2a14bc2a787f30e5a0ddc91a838d069a10245d042a9942e2914154836d14010b160e08a1e81e307240788c71049703c416281c10a2a303452392030a5e0e3490080d90496058c1a8830481e30724078427d8a5a145413e40f1858a03c400a81c10a5a14546048a4306ee153c3f38d9d1f1a2f4a078c2c50a5a00540e08515241e153c3f387e90fe63c7c396837b074e0e6c7c680f0874f285c2388a44858b07241628c71058a00540e08c0d0a2a0ba41fc83a7081231ca1fcc2e9069a0db4125852f14890b1616281c11812290c28a80db16d50b1629685150a9e1f9c1fc81c109f633a416243f98a2a14b42a787f30e5a1fa478f927d07c33cf4605438188f630ea162c52d0a9e1fcc39687e7107a285c1c08c37058a28021d3ca05074e14ac0b343df8a2a036a1dad11314990dee0e08f3d06f6304c6d78a4c86f700540e0851524fa0dec7c68a18874f293466d8a0487030ba4986437ba4fa13a21b6d30d1e52478200fc3990db2007a190c7cb07c10c3e05f89ea84df1a6417f862d0c66322486b826e861b144c36b838d0a5e0dcc997855105361fa43f9878f1e3e1cb48cb82f324690bee1a588b285af2a5401042bb8ff232a40bf8a79139e2652155c0f50bda099c06482ab0b423cdc09987e30122198c10042ab81ea099c0648f37255504de09b8792852b450414a4277898230fa0c8d37f032102be6b580ae801b149400641bf871a06fa0b7c4cb02dd09a61778b38844b14bc533402384ea008a0b3c2ef0589057e061826881ab0bbc06a40bf817e25ca017c03f08163c9425a806110f6168c01783e482af0eb415540db8716329a057c3650c91013623f92051ab9005602680230576002c4f0852f002a09dc3f48759044a357405740158046005458a40af910a2baa035c167015d005600a80db00462c4424387d31655005600a83f90052036c011815e802b005428a8023001625443f48f1f165645cc594401587f200a415d85150856013400a80db0046002c3e082ed02d24e7c4a887e91e3e055c59586d7070a1ba4373806b1659055e78f87590a4a27544f281570b06294416b8e9282af275496889e48047055c297920b02ae036c01182bb05f615fc68c899a85f714bc90589b485db1c1c263402382ae324401142d799822bd2011c2bb1326055c15d852f00160b5c0118d270a2a259c4d987271e79008e16b81570576036c00a800b0a5e15fc69383810a2a259c4cd89f902d2008c4a889b70fd21c1c9688ece85af055c2978d27057626d20abc1570576013448c85150619055e15d804d0a2a24641768a1e81b7055c06d8b18827f11fc90240db82ae04fc06d837d05f5055e0ab82bb009a268c6488a2a82af055c29782bb24160b5a0abc2bb02ae0b5c287804d061b47fc3ac87e912a20bde1f58a3285af0134005891912ce0dec17d4157809a002c0ab82d71922287216bc2f702af0b5c15d804d00160e040ab852f05f625a43ec896a82af055c48842fb8a1e053c15342f78a1e0bb624085d485af013416b837b0a1e053c99082a714890b764a893230fd10b5e15d8015009a002c16b88ab05b90b9e17382830e010b9e2e98e9c85bb259c5008ba31a862e8216bc00b02d214ac90589668577072400a42a78a5e1b142a7427d9b96437a131c26317e909e63088c0a84ef14442a8847f128505e6296817884cb2914515817d1401098e0be8c0a84832f745f28b790482336212dc5fb0c561e4440b424f841e1bba119c7ab031507ee19f83a082fb1ed44a84179871e203a0a3cbf70252303a077cc1317f24c845c1401582f2005406c804d01de05f407a8a170a5e2d2c1cb81b90eca1d640a340ef82f20054026800b160e285c5bf8c0b0a5e4c845fa80ef1312481c23c84810fa62f82077c52501de03040148175001a1f045a08bae8183122c06041f38a5e14542288551072e1fa43ac80f2837f0e6c1cb8b5081e713ec5828b4681df122c07780f3018215f41e784a11ef905e60268549039e00540bc852f01b20e340dc876501ea06fc07a838d0a5e03640dc8f1b0f561d9406d8ce118fa2b620dfc1bf05862db20bac17505cd06fe28a8c4882f3005402680f502f106168ec862519d505f65838a170a5e26246d09206802b01342a48015039d055e09489b8815b0e2405641438eae20c42ba40238db2008a084c5151e2e26fc0a280a91a0a04cc03e80830332008417384a102860d741b2929e802b00540be852f02122c1c5f58515097504260ab8525085604240be852f002a041c28a854f0fd21d6478f8185274e02a43c2860903771b8c60541858a5e14542a787e90eb2002c4408adf15a234e49d88397005a4934900814b81c21cf2084c51502fa14bc00a854f0fd21d640848147960e32845f54109949e041c00a817d05321454297854f0fd21d643f38f1b00162dfc4688c0d1a72)) (q (ReplayFast.packedGroup 6 0x429404782ab21e60a3a058c01501ea02fc28a80b10122123c09980a9137e1d5c78d855502c6060425e40b1853214bc28a810703da042461e847b1849026612581fb0162005404c848b083e0324125838d0a5e03a411e826904de150c1458d87264206e406c82c708ee04cc319808f00fa0fdc0b78a8685170054064848b010203a405f852f0a2a238c145816718862e4c34b83f519be0084041838d05aa0dec427428b871a14544a888e705f909be627932119ca2e8a134c24b002a026405880c901d20f7c11ec4fb26422d62074c3770a2a00545b682a7058e0ba2058c01501020264245824b095603047d38609071a0ddc297851501621b5c371805510620e1c1a582f11e360dec3aa81b9011e0a6c53b40b196da036c63940998496005404c80b101d207ee048838d06ee0e02074c0e9187a30ac9908ce5171d03a6297847b04d2336c61240b18496026404081fb07d602c4074838d0a5e005461e8c33187e08dc5de816b08be21dc1a293bd171e2ad40a286c6846f150c13740e98a2a0a2a058c081049602640fd83eb08f214bc28a8015046e03a4058823d079a20a211ecba118be057433593b70f922f541ab8aca81630fac048838d06ee14bc040823d0dae0f342c787650dca02c40dc423d98e6317c2a1887704de2f52074c091071a14bc040851509f62dbc5b68b6110ee2cfc1bd823d0d323c9c0748a76846f092c04c8107010207ec04883770a2a15243768713046e22444df8f1707f205141638acb0bd24bfc3688227097908de297851516da07b60f6854e83f71f2c11b827704d22e3c1c683770a5e30f41d38951186631ec1ad8bbd02c607ea134c38d06ee14bc23d8c25170e2d4c36b83cd04d108de28a82370517036c5ab423788f630945c38b53046e1faa134c58f0eca1eb40dc935d01630a6c17887548133005405f838d06ee14bc28a8107265e15443f387e90fe63c6c3ac8f1f0e5a15544df8f1726ba015c09a80a9005a026405882d705360b1c17486d7061a3c9c2b381d70eaa1944391831505bd02c6040852f0a2a154413487e90eb23c5c0a287e71e3615540b1838d0f960a2c0ce808f00fa020c010817501622e8217bcc4f029e2e8a179cba306962b32174c145189a2b2c0a7899517410b5e3f487591e2e13ec0f6814f16b50aa63928d770ced09a63f387e91e361d642aa84cf1e2d07b61c68515074e1122098c1ed0f1a3d940f583e88213005413380810a5e1454997855101b21f9c3f48f1b0eb215544df8f1702c602a40a2819d097a020c0988269014e0422134c50109e626449c240c18a86032424585251f4e003452c861701820cbc830863308c22aa41b3875a834f12541e781a711c2116c1f686611191092e0e08a17002a020412580f5237e099c2a4826904ff0324245871302660aac047808301220804887828e84d3092c00a91bf038209a413f83eb273d09fe28a809101ea123c09980a9241226fa134c015049646fc0e08729002a020412581c106da03d48df82670a2a15242a887e90eb226fc0548713076a0e3c67a88190c4a19ec15c828f1f661b42125c1c1142e005412581c104d214ac0b38a4505520704515426984d22912125c015049603248c481c11f4e09fc30482d70a5628ca16bc515148a315c41c87a9081d092e0e08a17002a07041e5824b04d214ac0b38a2b05534c84500426994564c84134424b8796070404082f3049614ac17b424b810200540e083cb05e6024405f82a913e6092c00a8a0102ba19ac3e482c71399092e00a824b144a0f3416387ad139a062c97f85e91002282c10a82d6855302040e083cb05e60fac2a4871305d22cf415442e985d20e9c20742f38a2a0a2c3e5836d0f5a1fa42a8852b05e6062c50042f3946631ec50542f185e20bcc07e43cb838229121b6ca2508f6287a145c0150eb23c7c8508f171e4e3e4c69b426999b62802125c5150aa2092c52280d181a22802125c38b0a2a15441d38a448433302c5458bf481e31fa43f983a70eb21cb4582818b178902c61bb87f3074e1cb40c583b306962a5a040c1c9043230240788219039202041b6852f0a2a02c42a74081802a020407a81a4847b0e341a586e4816303c43f38f1b0a5e06dc0b187e90eb202c404892331e2d08660e48015010246fc1254129974604865bf830316ed03c60e481c11486005404091bf002a02040e080f1143204a44fd80b10122286c0908a0722ee444c4204121838219e44e2823d00c503c600a8081237e04a400a8081038203c410c826700c6000c090812e8433086465a8a0f08e2283210cc7ab0f5a20f488983b522ee2832094c1c1142e020400a91bf0252005404081c104ce02c4048826905160e940ba848f01ea04cc15a82190af10a2e1be83cb104229341458a0c84d328bc2388a2c810307240408c0904d214bc04083e1002a2e7c66d8c6e87c309a41f080b1091e02040488419187631bc3e99321189510661bb83970a5e145463786d70b1e3c6c372837b03723c9c14d82f30ea90fe665691a887c302045b54269810209a21d3c37d0fd234ec3f94081839202021c1c2e1252d0e0628a82a7139248021bdc83110723c6c39581b9150634e2162c3eb17f90aa60e08a0081e3280c2388a048163005407891bf0552308c16282a9039202c427d83970a2a102461240b181622f821b7c3830f59) (q (ReplayFast.packedGroup 6 0x2402b913b17e2145409f8d3880a7015c02940ab815621f450340ab93f605f4509405381aa036c4f9814700a6291428985250856002452383990a5a21b400a844102ce154440c80ab0fd21a2c500887d1415059e23c84810fa6287a055c3850a260e64296855119ea20643f486290c4e1a0c3ac8f1f0b0606ac79384990156196c139405381aa0024523852d148a0054220895104ca014c3f4887d09c9051e06a8009148e036c51289031489036e48c80d581b603540b381470d5e3c6c3f38950828f036c0b38009136e0354143895081b7036c0a3819f1a862db20cfc15f028f1d3c06dc95712ce03ac0a38f79136a144c1bf897901b626241ce86d9072e14bc2a787bd249a1f9c1528b1281b7144c06d41778bee311a0afc00916dd052e34186870c4e1b9c374865b0e31051e00489b6818332d44d940af8c720eb48ab4009801203040058e8f029501a603481bd05c2436c8e687208013015c00a80c10012259c05788a31d1e280207bc0f702be3212057c009015e2dfa098d1bb1951030602b8009005604c2004c14b028e02bc0048015088214ac0608e8f0a2a067c0d38177037601346b841bb802a03040578009088214ac4cd895707160e9c2a88527079a08dc3d6818b12f1069e0578009002a11040cf817d1d1e268c165823c833f00540578009035e1cec3644147829602bc0048015088203040a3817704c5051e0578009028d061e16889e08303355c4da417fa29e2d5a0a3c1471b42154c3f48759110a2faa0b7c8851751052e02b8130828f02bc4c44131815e3eaa079c007002903a63f68984818303040578458818303cc06080af00120054003816902620b2c07441318f4614ac289895907160e9c2a740f3815e00240608015000e05a43d18c088183005463780c1015e0d346d140c1815e03045a78e8f015e00240038a19043e03045a785491a89030605785150012001c0b480af001226348ca8a19075e067c9d987e90eb21f9c3e8852b0a920df40d58147110a02a45f78525112a22fc226867b09321c5c85284d302c6061a057c057002a030474780c1002a001c97c90550c7203cc300818f015e226a084c2671e8646243c040f384ce0e8c36d85430dfa415431c81010c022b844e189ed06a6427430c8cc681d7110400a40d188960fb411c40c18386005406080d1215a015c003816909f603a63d18b6a81a303a40608057002a001c0b490ad01d6144c52187a301a24eca075c513232903a6060801500ae001c0b48919072e03a407590ad136503ae289840881d3015c3d1817d13660bb44d140c196da015c522874f136902c62df8338813302d4580408186fa0bbc0f090f327920202048c6970da1020696993b080af0724004c081002a152402b8267237e03d413f801500ae03d48df80990012092c29785150a921c4c0588091091e04cc0548a57181502c600a8267021202c45fb8bef17ca0a549e040b18a5e145444f85508133005402b8009049646fc07a80990122123c09980a901621cc460687571e363e340b740b18012302a04cc0150102015c07a91bf04ce152407480ea80af015c04c842b0012092c29785150046041c605854f070a1b5c29787e70fd23c6c3ac80f322ca1cc41cb802d03ae06dc0a581b88133005402b80c90012092c04081a700521f0424580c11f4e1824606852f0a2a0264058854e8133026441881ba80d70cc4327866719123c9c46988310da216fc54440578012015c1f581ef002a020402b81d504960024048806b037e06042a1848f017e024434c8a9505fe0aec098862d0c6607cc0bf903d00424d3c48385e307ad07ce19c84bd2612088a0dfc1bf18260e141c041ef92a22ff20f6c6051511075604080570012092c297851500d6303411b81810aa2302c0b78765079a2faa0c0c7e71e3605be162814d9a3e2eba035c0570012302c125839b0dda0204297854903de19ec8138c8702c621042d684bc80af0024125852f01d6015c2658167021201aa02bc0090212092c29780091b023c6c2c5805701d60054040824b001214bc05f8c0d0432150c15d8b7e80af03ac004824b00ae132c0b3814d08f208d41208f1f08f6354a0a6c4cb02ce14bc035c21916fd015e3768009049614bc02b8d811e3620f495c80990ade0ef423d83cd17162f7a02bc24b073603ac004852f0a2a15440f9881919ea1f9c3f485b31e361d6478f92b900ae302c5f588d100d62ff2084cbeb08f62f82075c081049600243e5852f0a2a2fac6058be116fe11ec2a887e90eb23c7c96891651e4e29440a2864f098a3e4c74940b187361f9c3f48f1b107a06e40db91d901b215bc312902901d6160a04cc825151100261258081002a152404c91bf01ea02c400480c9091604cc389808f0106024415582011e4a0aa430c845a8013005404080f5237e0e3428a80090122123c3728133015204c44df8757107a04242f68f8d05e50426955904b18b5002600a8081237e14bc08485ed029a002413b8c7315162e8a004c015010217b42978023020e00247c68ba10b1e2e3a0a6c52f002a30ac62785b91899042600a91bf05320ddc2978515020e04240b78277120205342a8416f853214bc28a81070db2153c1c6837703a904262978bc3185630646278d9d119502c600a8081013203d48df82670496152405880e98192122c29281330e26) (ReplayFast.packedGroup 6 0x28ec43b8bcb0d32007c2a18d4505fe18b43198c890d9e435c33885e5042d007e003801f1731002600381cb18ca001c0e58b99000e072c004801fa642311200ac0070012072c6328c551732319c62286d70a3614c400a4009800e072c6328007039607049838009027e28ec62a8b99186a1c4c63382251ef232644238bcb18421bd4035862515c22c8c161809a8013001c0e58c65000e319c00381c1003e4c1c28e83770afe059c0af832b0b920ecc1db82f50f5a193c04090a113be002458e415f800e0704983837702be28ec56082fb16c5057e0e0800713ea0a643f581ed0f55007e0038c67000e007c0af8c55000e00945e5401f800e4c1c0b3816d18aa001c423808f0a62472433d85c3003e2d8a0b6c0071475007e29883770f5e22443f58f2722ca1eac17a801e82bf001c5ca89ff1ef22dd204dc5310db2147c1dd857f1e3620f495c8773190e476434384cd0f4a026c12d415186ee28045d0851f070e1b8a09fc00702be001c09f81cb172a31641a68150827f04fc0e581c1000e059c0b6816f000e3694410416d800e059c0b6834d02f228fc0038533071a0dd49ae83a10f56058c78d8d3301b2404c1668ac482f3001c1a68f3d10761cb49ae8a3a82df28fc1a18bce82db001c0b682c316cd05b60038fef1041059e0038b98827f001c09f815f8396318a0a8cf3d10761cb49ae81c1146104fe003813f0396319209fc14b027e072c0e08007069a3cf441d872d26ba277c5208821237e3fba0a7c9d3028d052e00381cb1731051e1c6851f06ee4d741d0836f0f5504fe00381cb027e318c003838f0fee208462c413f800e0e3c5ca88a917362e7433e8531233a1ccc42088450eb21dac4f783850a3e0e3c34d8738802b053c24d8cd9106220e43d2872b002a06b2032c0650ba104b61d68639159e484202ec05d0c9e1f846648efa8213404c377410381b6302207bca7b01ee3bac1fe8eda81ef10049b640f3900e044c08d8dfc81e3001c4b28987069a26ba075c0071f7903a6003816c81b70b4459440d58a72142a004c00715ee29740048b2681570e3c8ce4079800e300203bc0070319015e00389ac809b001c5b493b516c9008e0039228802b145c32e842d085e12cc375400b800e2d8a004c341069d001e00a800b004601340048079071e001c88988410c9a0a72003c00900f20e3c0758515028e001c63f868b10822e4440c4007802a002c011826700ae001c02683ab00ee2f5203cc00901d601e428980ab072a2f1a055c0150016008c0e3826700ae001c02683ab00ee2eba03cc0150016008c0e38c0a80130054075852b0016336c0048c7280ef33b4690817b0f9e35ac930404d802a015c0058023038e3eaa00ac04d00ee1454296854f0fce20f40758c7f16ee00540118ffb1402008c1d2826704f901de02680091745013602b804d00ee008c004801501d6001c13389510fce20f405580d5073e01e46e5813e81ab03ac4a887e7107a02ac63f85150fd21d649d881451e3e0054011854901aa4b44793843d0c9e25bc262816f07b6073c83c84f9094203a206ac0eb12a21f9c41e80ab18fe2f52055c0eb12a21f9c41e8f1b002a001c00480ab00f22f6468f813e8157145407589510fd21d649d881450fe61cb478f837d0a560054011854901563c9c32780db0886035483c80b709f212840e780e981ee054206ac00901aa062c5df40db8012040c4c740ab8012304c0c58bd880f3008c220889f12a101de06d8023074a005407582670a56070c28a837d12a21f9c3f48f1b0eb2444c69c80a923121684492807904fa247465b8a2900ee042203cc0231e86099c2d083a5051e46241448ab101b24b2c0048549149a26f440181b502121c340b1869c80ef086c38a404d8046002428a804d00f214b42a787e70fd220f43ac837d01d634e458280a9025a00547a68076809b145403c852d0a9e1fa43ac8b0506fa008c00a80ab009a0e3c0bc91a1074e0d2c31292bf157502ae011801504ce1454296854f0fd20e9413e9113038628b2026c51500f214b42a787e90eb203ac582837d1e3e1b640118313009a10ac5fb80771e4e162420e8ffb015501e600480eb05ba313a026c02301e614540b4852b0a9e1fa43ac804d002a01e41b9838f02f246841a5862501d24afc07840e985ba0e9c55d40798046145407981690a56153c3f48759009a005413387e7107a0024074839f00f2372c889813f838613fa074c0f302d2013407482dd037901e607981690eb2013401180151ea6070c03c9113196e0b74617404d80122e940be804c81b7008c2a4911480a7107c829402b85a62ae2011c0db027e052c0298023020e03cc0b4802b02be0e3c0b38b6c82bf008c5a5414b8046015c4ab40eb80ae03aa09fc15f0047036c0cf82cb033e06ec029813f0056069c0df842b0a26041c00a8441004614b4468814b0ece154445d8be0837f067c029802b020e0054131844082970dfc1cc87e70fd220f478f86f502961bca0deccb717cd06ee1658c0a834f04fc029802b196e2faa0cfc14700a600ac09f839900ae26241d386d4828f015c4da413f80a6070c029802b027e051c1c58057002a11040b3c3a712a1051e0048c0c81ab002402b80d5131d0136004805701e605a4295851318620134202413f80ae04fc1658009137904fe06d80091825036e0e1805281ab))))) (q (q (q (ReplayFast.packedGroup 6 0x147c17e81c90e220bbc05f8535009a0d94170808305ea0edc93a85c903be051c32784ad0152008c25583eb20b636ec7604083817e0b8c12682e11375013664e88410eca1eb48ec877309c60a8c10f804d06a208d4137910307ea24f2016c01501ea06c445b82f5025e018a00fc2df0252070417e81eb02da01d428f8377002a07240048145003e22440d580a9058e2654125401f802a072403a8009028a054485c851f05de041c00f860900161cfc07a85ed1099007e29a86d706ee315c2c98831070e00b478d81d7029100560e4801500d60b7c03c800b0716048441081fb00ea147c0e0816d017e0024990814504320fac63d80830402067442d88971a8e193c0f14015839246fc07a81c100ea09d40b682df043601e409081eb07360e1400a88472642007c10c8b1704660802099cfb31a810316062934c8257041481140c984e609a411e82651212098a041c0bf049a020c6a384a5010601f40cd812b23be0fc49228a6f052501d605f81330106093403a82eb0192351c0cd91de819304cc03a817700fa15cc1fb407582ee032424580751b2644440b34075817e04cc126808f010605dc0a980c90ad207fc0cf92f507ce0554250924500e9067e099807d02ee122c1f99085024a40a2099c17702a60724035853d02660fcc0b3c0c92312122c5548d930192059c22d413382a6122c06481c900d614f40bb91890ada15cc22581330c421c5c18085eb1e123bdc7178401037d04ce0a9848b0192072409980f500d61b748c484a300a602fc3488d9b0306351c7bb844f042d05de0a983eb039201aa0a9c0bf019205dc07a848b0392054c0c6c995042d05de2458133033209348819337217e13c416092f482a702fc0ac8153049a0c3c0994167a26e3bfa0a8c2e52175052e03e808f0445002616f851f22ca03f41e487590c9e182413087ad10464d740a582170e6e002409093210ff6062c10c81fb18f608020a5c14b024206c4031824b068a08020a5c18b0696080433c824a828721fc16b4129839201e200dc1c102d9000618d863f00361a3400088270f06334a090c121037a2802090c167035a2dfc094814302422e5c5cf870517463de45bb81511726052c4b3818d05960b448ec8b3515d2189495f819e82a30544094c14b12ce06b45bf81bb035a05dc0a581290ce62e8a094c6ed025105de0b3814b12ce06b45bf81770eca1d648a7830482ef059c0d38b97035a2dfc0d98ba3174206940bb8b92836706b45bf814b12ce069c5cb838d02ce207435981b31669069e0a58967035a2dfc1c6830d17460c4c6c18d331a3e03645bb81a7166a10dc0cf4313835a2dfc0a589670eca1d648a78b8f1242059a186c5330296259c0d68b7f02ce14ec18687650eb2453c5c783130a46157a189c7650eb2453c5c7848902cd0c360a5896721221dfa182c921171d001e0038fee842f001c10b4301800e0c0217fc00725b90bf6003930684c3001c13042fb800e2df217ac00720310bce00388f485e3001c4bb42ed800e2552174c00716cd0b7e0038c6485bb001c63442d7800e30e216ac007130d0b160038bac8577001c5e742ab800e2f42154c00717e50a9e0038a30854b001c5fd429d800e315214dc00718b10a560038a088517001c50a4289800e28f2143c007119d09fe0038c0284fb001c4a04277800e2c8a139c007157909be0038a7484d3001c4e54265800e2a42131c007153d096e0038ac484b3001c563424b800e2b02120c007125908f60038ac28473001c4d74237800e26c211ac00716bd08960038b48843f001c5b2421b800e30d210cc007188908060038bca83f7001c63141f3800e28fa0f7c007180d07b60038a4083d7001c63341e1800e31b20eac00718d5071e0038b68837f001c61041ad800e07345cc406580ca3c8a0d2c39b0a6a04344208765190e06dc33d87da8287001c5cc853716fe04845cf870517422e8c0bb8b930a42127465e814282ef147c1bb88ad0296259c26882cb02e247642d981a516ee43943428f270dc619640bb41518296001c2558b99115a259c0de8a01035a05a429981bf16fe04841c68377173e1c145d081511746147c268838702e21a1c3418f270cbe47620dfc0070a662e6445687090e162e845d18b9f070a147c1cd867d233a1ce442088450eb21dac34d41ad800e06f45008b990a4212ac4568537093a06b45bf870917422e8c1c2851f0a6a0e6c2c18cbd0eca1d5c67d81b6835b001c24e8b990a6e06f4500852109560ec41c68121173e0ddc3828ba11746147c29a81ac837b001c0e28b98835b0e1c65e87570ae904860a58b7f02422e8c5d0896705a22ba41698a87035a1e540ddc2cb166906b60038b7f071a2e645bb830512120d1c3d68b9713a604345c941a785a22ba2090c12116fe06944b3412996fe2e8c5cf89670252069616582d1166a2ba498b819f85a62a1a0c6cb7f12ce14640b8417d8d9e1c3a0bdc17b086e3584567417ba57e05ec10781eb052e426c2ca808904b1047e04e811f262505ee95f8437041e099c07a809d0ffe45348019313196207ac84d859504b1005e00b8427090905e63538fb682df165484d415f800e072c602413f9dae4504726409b8dba1b7c0ec40819f261a4c89b406b800e0024600401f800e22cc0c2834b034a2972004c007039631940038009039604fc0e08c551732) (ReplayFast.packedGroup 6 0x3045f540fd839a086a060c21b187a030400482d105962c545ab81c5116e289207ac1cb001103c65f58bbd187603c40908389104230f2078cbbd17d630ec1a38389043603040e28a25187a0edc484864f0f8e05a2076c1c5144903060e5821a8037072c00d838d04320b7c42488f313a6471c100812106a2051412580ed2376002c16182768037072c00d40bb871e44e2004c0091232071402b4009801226d205cc0bb053d0236765829f0d2e1b44366859708c100260048989039a015a004c009071a0ec40788057264220844d189b301fa26dc29d91d312f2062c43b87ad021a05a2004c51f070a048400487591e3e1cc48b28f270dd202a414181450c9e18244a18f431ae62d0c4ab400982420e341d880f100ae1d943d6808d26ba268c00481b70372058c06c80c1136e02e485480bd13660d448e3892f028a46ec08440c18eca0e3407887ad001206dc0b18841076204a444786f30182255c33d910d12f102e60b180571f8625e435980c080130ec429a8533136e05a47e1867312f21bbc00480c0811b04840788057011a14d429989b702d23f0c2b2848d124225e43e580c0811b04841c68057036e058c0468169034a100c4db8697250203044bc408d871a06dc0b181b900ae1484255812101e2147c1c2885d099642a41c3808d02ba3c9c3ab80b9033a193c07f855f22ce26dc20a86b526a903c628f838500ae03d44db87050e1226cc4c487fb024204bc3b287ad00664d744bc835105c224bc67189ab0a66055c37780f1237605744d1412f80ae03d44db87051366147c38489890ff604841c287591e3e1cc43748283220a250a07ac05701ea1c2c094c0fd13464c8409089890252250c2b186ef0bfa0ab44bc41298252138c45b87ab19d2255a094c39b0a6a44144208765111e1bcc95c8957063a17b44bc40fd9312147c02b81a513563de44bc80fd024203fc3ab87ab10624ec43cc935c81ff33a47a9895681fb015c0d289ab1ef225e41708d4e81eb1bb44da851f070a015c38789b301ea268c0d289ab108623bc7bc864f035a4edc4bc40f5870a4c848c0812110623c7c41e81db235a25e2078d3210242015c3828709136626248e3838d13a605141a88347125e46ec4bc40e185be302c3858c6e819307345f540c593262d4c1658be0817f4d446e640b98a3e12ac27c852909860e1c8e5408384ee020c0e289e08107020c5838b1f04ee072c4a180bf01722be205fc37704ee347c3b2875908862c547bc8869165902e613b80bd165a2cac4a18b070a3e0b2c0b88ad7030a0b4c52f4083839a09da03ec4890a4634ac2d74075a7224212026c569063d00b629190c4800b0014320836b004e1824406402386d2000c184401f80460bec00f80770471007e00f802305f60d1c03b82f08047008c07480f0804701dc00f823906a2090417081cf032e0bb4161827d03d2466c86d864f028a03f411b401f81d20b5200ac66901fe1b32004cecb03f20af4048846106ba4902003c0150382072403a801f0a8646fc0038009028a04c4016802302da013403e829c809b013410d407d9a3e0802026c7650eb221c4054818c80470a2c16282a50046229a016c0bf22060fac1268321033a03146a3400980f200240b640078382007c8df8083000e00540e4807506ee00b441c883b0e561cb41d9804d028a01f486d81f701c101f68df801513820bd2026d165028500b60e0801f237e020c0038015005a013403e8f270c9e03d203ec04d00fa00b40418377002a01d405f82d705ba0aec14d851d196a440c3d687590352051418481f5116901360168083003e46fc00a81c9017e0b6c1ae82e3112a093433d804d05ba0ba415d8cb5068e1eac3cb83910646080c12d404d803e0054016808306ee07048df80071e4e1b8c32786090e6e0bd402683b280fb00b40e0801f237e020c0038543002a072405f84cb01723c9c371864f0c12416c07a873722460d741b2836705ca032403e88950442090c2dd8e0a81eb0ddc64e87ad23360bd41d940b983e60b7448482ba805b020c1bb81c1003e00540e48075017e0b841d488950d461aa405c82d705ba03840f9802d0a3a4a5c42f87ac81c31c5c47b40b99e4e1b8c3278609061609ac4044083803e46fc00a81c103920a2c0af827f044a0e5c011876501064a041d482a5112a14cc35481b702c64d540a587af22fe3c9c67c82a88107072400a80230eca057c1c2851f003e46fc112827f03820a2c1628d1f054a020c41c872b035606a40548145132a098c7bb8349040a1c5c7554083839201d40af801522fe3c9c37182a90c9e18240ae83eb26f1008e882815e803f005417781c1039202fc00f8023050e0a2c0af81ef04fe147c1c2853501060b148bc867f1082211439c87591e3e1dac8bf816481070e6c1708c9d10821d94643919d257219ec15281631ad20ce4881860500da24f2011c01f002a070403a80bf06ee008c17981f305ae078416e851d06060aec01687ab0f5a3c6c41e8f8d0eb21dcc17481ab10fe038405c8850805b0b8491a835101ea096a011c1c1002a007c1bb82fd017e008c14481ed01060a541708c9d10821eb48ce83b3054e0d448818269049a46dc53888b08047005400f80bf005a008c0e381d501060aac17082c704b203d604781e9236e085410e4083996a013688287ac8047007c0e08015005a)) (q (ReplayFast.packedGroup 6 0x172c0f38081080e054416c815f1eee05d47fe84b7064e06720afc82d05662354091c46f014714840034077803e169c02583e9000620b42e581e70102101c0a882d907ba330490e8077201a14e42af81cd01460acc86c815d11aa130a051c0a3044e3e9423a87030e1d028e157832d1eed007e001804b105a007c660807701aa000c025882d0b4e172c0f380a301f3050409e40a38006169c025882d0b96079c040840702a20b64036802101f2000c2d3804b105a172c0f38081080e054416c806d0042028c00f8cc100ee403429c83cf039a057c6c782af0245057e2808003033a13640c9908f2369007e001804b105a02042d385cb03ce101c0a8811505b2041c1ee815f014602940aa84f109f21d0c30b8d931066190c32583710d9e11d470b82af003e3ddc07a88f102f9057e41685cb03ce101c16c806d0042057c0aac0d5000d0546083804b105a172c03685a70006054404e802102aa114c6cf846f02bf129c23a8ab282ab041c80141539246001a0a8c04b105a000c2d385cb03ce0204203932c829f14e40034115822a37ca0a5c14108dd052616982c9169503de07b841b0049045608d81151c8d051e1e08024821b149428f83850eb23c7c2c181ab0dc6140454041098a3e0e143299181093620dc41c87cd0e5612bc0d583bf10dd00960128be1018b07340034069883e122429c863920aa11dc0808ad2804b009409783b101890096097802505a20022012cb110262287c0038025075a051c083838d021a05a403481090f563c6c68f8bb7017a308c6128821170d01a6014906700d21d948898c2480d300a468f8069176d04360038029103a308c0a581490f5a05443ac810d229e053a0a4c029196a05220a8c0070296207461180290f5a1d6478f914f029e1cd460c414f8a7605e41338c170a4618e482a89230d42373c2fa414b800e207461181090f5a1d6478f814b170a3c9c2bb4109821204820a5c007103a308c1c683b10ae22edc5d38cb50f361eb4086894d182d00960128c26828f009400381470396265a0a4c063176d0426003818b1b5e04220a3c009237e2c42084cc23017a2eda012c14305a22c446128109004a04bc1d8812103d203143eb88b08213050c1698aac804b050c0978147026200945db8a1f05962d4c98b8f3f155900969908007004a062c08487ac828f051c0988a20828f050c1658b55028e2edc98b82d3155d051e0978007067e21dc0c58a6d02d21eac4618c1a828704bc0044075891201f484a8075124504c60e28006825f072c00341298d9a1fbc3684109983e30640868c2481ff02d405c40fd9a3a49fc69940f589e24f0a074d137275502b61f2859107c501e679285a30a0e12e421083e480d7099c0574057841e113c56740338dc20fb43048027199d006e5828f510dd5002e09080f518de1974625400781d200240e082df0a3e01ac09082ff00f20de400d82010712002c00381fb0066015493a87ad0506441413b400780160bfc0b682df00f2001c02b824b059a22dc13b405780ae001c0b6806b0242023c15f80ac800f0bfc003807880170bfc0b6806b024201e402b801b04020d1c1a281fb0496023c15f80ad000f002c1618006815b0b7c00d8201036209dc1dd8f1b1a3e0a746ef8ecb190501ae17f80790036080416f80ad000d015e0f580fd05fe0b7c03c81c102da006c10085fd000f001c13b401b85fe015c0e782df00ae05b417f8079071a006c0909321104201ac10c8c7b03f503f6074800880af3fec0e080090016070c1658078803701dc00481c900f20b8402b816d071a03f407f801b03d614d495c8773190e1bd40b1867b221a0a8c005405780ee015a07fc2df193a210207ec0fd05bd006e03b8009039201e416f82e103824a040b6829d071a006c3fc81631a3a03f664e8764803701dc00482df0a3e07040b69281053a14cc0e48079071a0de417781fb0e2e006c2558147070e0d44793824b0c9e459c0f888f681eb195432b8c4c81ab148c20f80d48093012443140b38b6a422a04cc0b3013101265b98049243503c629090fe800316dc00040eda6263702075c1c50386445c02b80eb00f103261fa809481831c7422283e280af07140e080568177169439240078396001a05cc21b01fa072c00480c902422fac05c8c330176030407f8bbc8183086c00480b918662fac07680c9024203041a28ab5071230f428f83771a3e14cc0b58765277a1d6478f814523fe1cc458a80a903d21f249928d0881772fac61d80bb043603240e28a25071a14cc0a78c3c81770d1c1a882d105962ef455a8b1502f62d5a05cc00904362fac05c8c3b01e230fc07680c902420ddc1818535177a0b2c0c182e116ae4434647867b156a0d4405d40f1987603240908beb25022ef40788389068e30ac4e98c3c8173086c00480c902423b2c07a8c3f0e0a02e207ac21b0192048406080f5177a0d1455a8c3d0a3e0ddc1688b15038a289495b90e50eae188c37340c985de0424064821a8213048410d81cb001204a40848d7082532ef419f80c082130b440608b15069605ec55a40ff85960b445ab85ed162903d610d80bd187e071451280f5024203f41428c3d17d62d5c0e582cb025103d60c1821b0a6e1a7c81c8c2b0fea071451280bd187e2c143ab8f1b0ee6032410d81c5144a0d2c55a820f16ae037c07a40c181fa) (q (ReplayFast.packedGroup 6 0x2e2000c115005a039c2cd85990b2a165c11480011dca3c3c7518037223e1dbc3ba87b1206601642358e6e80b308a42348f0d00b23aec128907b1c59000601680e7022a16542cb85e70b32166c235846900020944003849101f733c400440018452095415c81dd2112132c08d80011d223afc17c8281021e2b5a000c0fb000216d402c8119041241f418d8e7280033c447528e710002081c789831920fa3a2207dc77b0efa3e4440983c501f63a9208dcead1cc63b9c07d87a100b104662da8059041a396a08ac0e71d9d044e188800a81cf001c2ae802d8bce165c2ca85990b36039c003802d1d363b0c77882f9021f1cdc090402d805a043c05c8eed1dae051c19e410f96e613140cd882504a9041e2ae800681f717dc15085b50c5503ce16c800881cf179c07380ed8172059c0a140018d760002073c5950b3211e406bc02d000d03566d9812d1b8d033e2ae80f68183068c01040bf9dfa04b477940af9dc23bcc0b28e28814f001c0e580070a4213c40c184ef09c2156429180c1015e03dc214819d05c213dc053806d03ca0c2a053c0070a4213c40c184ef09c2156429180c1015e03dc214819d0d3e073433d87632502071417084f326ca407c1af80d72336034c48780bf0e72036405383f5139d02be0038521030613c427784e10d3e0b840cd903481430224045c191001101c692e86ee80df3c749ae406b83fa22c2021c5371e360c1c3b940418292010403581908083010c050810101f601c433d81310082041c04583eb032205a403980cf04ce14cc1698baf18160e4c68f816b064a147c3b281210eb23c7c8918580808701041f5810702d2010c8348131019e01bc11840a18262010408383eb02d206440a491c1019e0b4c0c8814900e62ebc95591c10c4a1d2c6064071800e0284020848d00e2041c0cc906900de08c41f581690262033a038c00700821234050810707d605a4098814900e601c406780d905a64aac60687df175d028682a814880e304c403980cf05a62ebc6068c0b02d635fc345876511da3a0a037c4790232046c02080a1015e021408a8c77000e148c83490a501aa37c41e9847900de046408d814900e22b3c0a08dee815f001c050852308f201bc04e811b0082041c09880e7019602bc6468c8b00ce00840a5813d01a902be057814881cf408402d9391002641940ce40af81ce04c408980af0321039e09880a10082041c46f807307d605a406782d316622eba050c11308f2028407380ed023e3982076c0a102323922073c1310082041c0378115229a1ffc04e906501d902860988113014206440a480af82f2099c07380af021d039e1698349175d028602080070262044c083814900e622f41f58169019e0b4c05c8baf181614346bf40739ada285a038c22f06322a4a037c14920d2064413382b5075a04c4037810700e603cc0b480711bf608bc067407182620524834819104ce0ad41d68041022608c4038407387d60102037d06900de03cc12280c502920644133804102620ad41d68071820e033c0734041a0d2010402180c5032201c416c84750292099c15b835d075a0a3c05080f700e61c3c82e40a1818a05240c882670082010c03882d908ea0adc8789023020a03140a4819104ce0104021807105b211d415b835d051e17cc03980779f1e001a039d0f3226e328c88e4071818a05240c882670082041c9a4828e808703140a4846b033d010600380c50262041c054807301b201dc1ea80d320061ffc93880411f9202bc050847900e2043c2ac804300ca033c0b4410f821e27145468aa724962a8a087cacd152627341818ac88087001c050855d018a041c03b80d3021e04c4054807301b211e493887ff1f9202bc038846d08ca400c02080430a720f5404e812b019e041401481691b32142c251835d0252136c0764129861204a47f1805d1591043e0988073020e01dc06987ff1f92152a050c107026201cc03b80a101a6400c02180450ffe3f2407b812b052101de06280770196064203bc10700e6001c033807680e30b4c0388a170ed23032067cacd15263de44e6407781420274010802901f201da050c039219d01ce0838073007243ba039c0c50292067c0628007034e06440a491c10226043c0838c93192a4aac0508523124241a43878e0d0d6e01cc3f880f712e233442d890570f62388c3fe882e80e7335c03990c481434aac31b80a101ee04ac2f788f924a102863ff80452282033c0c980a101e1069e0628e0102360524732819fa0d209220cbc62107063dc20c9c539210a42ba066c26d04ce03320a4c10710c205220c8c8af05a60b3c583402b80562fd20c6d105108106164c089fc82fb4a2446c4179959203141698c0882ef00fc056416d807e0f8c093c521024d05265508149001100961ff802480e301c4012416788fa00920b2c3fd0049057e1fd802482a30f0c012412d88020092068c54301a100061168000817f064474640b3a28202fa048c0110259016602c80b2811b001c0e58007011a0a7c382847508d22374004408d800e21ac1b08705011a14fc34b81d1012215ec2788501093a1fba046c0070e0a0232091c6911b1102062dd874080ef068406a40038006050a025d097003f148c00340038006012c4168081080e169c2e581e702a20b6400f83e9024601dc036804b003e169c1f48003105a) (ReplayFast.packedGroup 6 0x24c0b38089045205440a38a2b1cca037406f80791d5e074c2d8820b0ef63e4438d804f1d3607a40b08e79026a176203cd3130d6a027a035c09302ce3baa016c09302b201ac0498167011e10ac989802c80d7059c215842708ee047c016c0b51c99005e0ac894d005a066c0ca815b2072171c1f58029036201e407b804907ea005c2be402d87d612740d6894d025e028c01481b102ee049c06480e880370564008802d0036015424e840d277e05e401481b1078e066c064405582b200b400f813d00220314097870f00d616542cf861901ee015452c83eb00d221e401d88fc80d700b4035805509461dda035c0c502b200b400f813d00221c3c30e802d026204bc02a827b07d601a40be4065803e068c7a0402d825e00b40044043871a453c3cd875718e24adc5e9402d8036010c008856b00ca0fac9a8802d01ee066c05c81b9016a3934146811280cb04141f580b280ab107c00f812f02b20fd41f58029000a142a021c0a3093a0fac8b6401b802205642ce801b00f6028c24e83f50ad645ac30d8fdd02ba24ec1b393a4803716740088159003e107c4a693331ee219bc2518fcd07d6074405980c8802b20f48ec8625008500460a1808d0262031430481bd01de00540c38a4700e6164c1c7806b01fe01540909321067e28ac50587d3002100560de81430c12042c077814305a20b4c0de8609004e02345968acd002a04cc1e4806b028a019417b4015828603bc168808d165a0b2c5b78267037a0b4c566812f0c1205640cf813d189e007c00d80ff0242496c7658f37002a193c3f19375031d042e2c986e30216356a077c1bd0286023409880c50c1200f402081bf01de15ac50b858d03562c32077c08d0c1205cc4a680ef0356285a077c06b01dd05ce5f88a11034a0f240358172837f050c0de8609114106f60628c0b028604bc0c082d305a22b2c595826702b204c4522808d18e6050c98b8bd5037a099c1bb87570f56110c0c580b90242185c30c91031e6e359c30f8dbc837b3c6c41e8cbd1b961dcc2fc850101b20ac423b41bb893a06b20dccef11df2057c76f41b784ba000c12f41b3808200220d8c5bd0165029661688a118a1027e069809f0521001e0528006814f029c003417782ee001a093c127000d05b60b68006835b430400341938326001a021c043000d05f60be800680d301a400341098212001a03ac075000d03d607a8006815b02b400340498092001a03ec07d000d06960d2800683570ee400341a9917a001a0d3c8eb000d068620b8006822f045c003419f8aca001a0c8cb89000d02f605e8006831f0ca40034189866a001a0c2c431000d060e199800682f3486c003416b9242001a0b2c5af000d056629b80068297124c00341498912001a0a0c705000d04f62af80068267156c003412d8ab2001a08dc557000d04661b18f84822b11a441a40f39022173a071c5951955033e7f09220818f161c00340b38be600042f540b19f42003c859403d87d600f2052c0a5013a3dd2053c5af117e122420f8f8f11d634bc06380691eba061437f40a187d600ea02fc48d000d00ee0c18007002200f405881cd091204bc01d83a500be099c7c2405f99ba022c92e8ae6807704bc00381cd00760524004403b800e00f40e6812f0dde2f040c18007002200f4058803b091202cc0978caf022a066c0c4818f0052156403f880123760084310842709ba1ae201ec00700221564244812f195e060c356803b039a14f43fa869f19be048c98d83f508d2118c27086cd0a0a165c0ec85ef23da09440ce803d0042058409d86090ad601ac0c08c0a808f496c605403d82b21fba008c183019e402c00880070a7a060c053869f09c21414067846702461fd4356803b1f1e011c09986cf01ee017c0504011800e033c0078011139e00f2050c6cf1fc60a5a023c183000e033c2338f8f007602840ce8159008e15ac07140a1800e033c0e6812f014103c6016800881c70b9c2198ae2814f033c00381cd01c60224053870f03061aac6ea90550c09029e06780e3007e001c01c8f8f007604bc29e855f014e0462074c46f008a03ca071c1830162033c0c1846701ed033e1fa800701e203d401d80e305c2046c3fa8935007a03a40cd80cf0d9627a208dc007030602c408d819b0079046e170800701ea00ec07480ce81c703c4278803b0a06140429e80e3000e129425181cd025e060c08d80bd0fea1a7c0ce8095215647b43678fe30cee407467f894b0ddd046e0c180b1007603c427885030a0214f407184a50042001c0e6812f0306046c47580c309ae067419c824f0129046e01d862101e213c428185010a7a038c09783e30236135c02e89a4823703dc01d8621025e060c08d8dd5005a1ad474d8ef106aa048208dc007177203d2078c3f5023603c4095c1a302530684010411b800e14f40c184e10d3e00ec097855f014e248408cc6211e0a29a40168ef281e3001c29e818309c21a7c1fa803b0ab600a402984dd07c6109c010818903360354067403b800e05d41fa8029007600840d1842701e100ee0038521030612740ad803b033902c62f980010161045671488c5004a3bf2058c0d5016217aa06ac5f300023d6203cc0f700f2032606a8c96807b0b840c1874521b6072c0e686b5203e00f406491bb0ddd039e1c4876c80b3051c77440378be6000487c402d82ce)))) (q (q (ReplayFast.packedGroup 6 0x10c51581470876012a021c7cb024205ec0c58a0a806304bc1338a45076217b4505818d18fe05a40089103009602e479980030062359c4e64019871e1bd44208847220a0482002c14300da290c0028c7105962dac00c804501720b4c0219317159101161d8870f02d5006606d8142800b050c03683b1020631bc0a1806d0762001405c8da705a6228431c8ac90c124afc0234005828604bc0a783b1003e0524001841f02d62b2402282cb0df61be45b58019257e00146dc406d818a04bc0a18c09142e025c05c8099181a023405e8169175e347c3b2875900d902663768054812f285c00f8c09029205ac08b80e10356303200ac3eb002902560a48016809710ac02540558286302c6068055142d02466b1814280ab3334028c143114235744688c0d142e182c30687570ec214d41cd883d10761bd43798c751e4d012e0a1914f0ec220ec3ac87ad00e629140bd8f271416193c0c5810e808f050c097914f0eb21eb46d3810314862f4c13380430316470481f8120808b050c38790551b4d00e60a581d91b260f4421f4031804235e404e804a8033099c10882b6802704bc0a480310026111c03b803900c204c402a8193012a40548108cb907ed004e0978149003e045c0d880f70192415c8d880870026136400c84a307e621cc6c980a6806304bc0a486db009205945a2804507ce15a401880c9010e011c03484a507ea01446bc86ee811f053c0978149083e021c22580690d11022605e819680270f4c009404f8292013a00cc4d70031007600e8090810f007c45f408182922962004c12f0132002203fcf1b0f561d946709257024101660398187257e352200ac059002901ee472819c80f32f543088af880e32a743e98a9a80db002c2214059820e00ba009c013001e0f6c99d4051808a04e2005c377001500fe0978001005e102c2088ee11dfa161401f867b0b8e06440cd81311d9e016402886b70d7e3c140cb934080b3016476740519d9e00bc0498e871592014475b91db017a01c2028c5b10632033c816403f805e104477e80931d9e1b4435e910a805f0144097802f00da031400080792062045436886bd178100be01f802f00db01ec028403f80a200fc0cd80f502d605b201fc14900a2000401f83e50ad20cea028c051015e01b405f8e2880db01b40ac819f027a007c7da406d82d602c2028c46b025e03ea01ac12f0ddd002e1c28c0a800f167c0284003800e08a466b800b0006382a003c0030452022411582290112012400185bd2046104470340038452000c66b8229000641a430283a500da05240a7801f009242942ca80e3010e055409e8081209e006c54786cb000e0c5c05b80cb1531001e7ef84751ba1000e114800320d218141d2806d0292107c0a7801f085611540058049214a021c01c812f012a006c0cd8199000e04f4066807f0f6600d4749823f1d9100d611d82471d2e39fc73a80351d41002e097800a8007000c044c04914b601da003c01f25461314452849f09f210fc010859d000e0144830407f866e2a3c47f8369247501ee000908880332b4c00c91d480f3017c4124071818a00244e68acb159a1344550406b825e05a202cc2471df9014e09787ff07ee3e842b48e3501ee047c01c8192808f011c42b404f883e053c45c4049803e0524862404782ca055402283e70ada15a469284a8805f3bf4770815f1de500b60a7813c8047011c017802d0046046c0998107019203dc9a884b51fb9011e083801a805f0184017402d8046041c01685690b3e03dc018c06100020fda016c023020e00b407b93511ebe0124007802f820a0fda016c107005e03c40168001206100be0308125020a0fdc30d909b097d00b660e80230d9e041c80b81b9033613146258e79095a3b5a011c11b020e165430d816f0bfe006c45c400b807e01842058094800300041f5803b025e03140d940018002008c0a4800a804700040a480930002007c0ac802900fe21ec072801b01120314097804f02ca00bc25284d700421b3c02e80c302060022005c01b01ae0006011807f011200b4018802104da041c00580010da204640354023801600b408380010da6066c0498089015a06ec01d80c5025e3ddc377825703d202ea000c19902b2002c091802d025a041c044807f018a04bc00082510bc2026c0ec84250f7e0084138846b08d201ac08a8d8d0c0e1b3405486090c9e496c0c080468017024c0d88023005a041c0cd8093011202b40dd812f0c4202e4029860900e2002c4d98059014901c60cd8093011202b40dd80230c4200b401d805d1abe01ae096807f011200c423180c109b9014e0cd8093011202b40dd80230c4200b409680930112066c056807f018a04bc0ac8469006200840d1813b08c60fcc01480530a16128c2d481d8806304b40cc819b02b2118c2394023811201fc062812f2206008c010803100a5008e03f8089220600840d1819b004600b40968093015a06ec062812f02b2109c28584a300a607a4188859d0cdd014e0698070805b04bc004819b0126022405681bb005a02e2027c15900ca04a4029403183d23ff4148402d8856023c00d802d04a600c402782968063024c00d808f085600c40698432809f027c989402d812610ac018801b0866024c016842b006201ac075801b08ea013c04981671dad013e047842b01a609d49898097229a) (ReplayFast.packedGroup 6 0x4001800f00220114006927d0de22784090818d1489003e0078011871e0032007c0030f5620f43788a46801b000c523400b8cfa291a004c0090016005c05c80410065002e001800901da04c451580b90082051c09f4009817a031400f802d0e1e03140008003026200245158a17005229148e380e70ca64c840a28a0b0106048400689e0801303140008003003e00b40988029142e0024522810d0f5a32d40028a0b13e605d420f80690c7200ac0184009817a2f8a003c0c5129a004a001c003001600240628011000e007c03a8067009a0fda003c01f00ea05240a99085001e02640308077034e01240528006802302f40b58149002e004c3874009818a0044004838d017a0004004803501160114058801d20aa02e4595888d01aa02bc1a38ae700f1002600480ed0032395c011804b016a393a008c011003202c472b4011817a1c3a005c003017a0314005801902d61c3c008807d02a618e401a4011817a002c30480c5003205ac3878027011602f4043849900be006c03585332036107c00f81af012603dc7ef815300ae036404e805b20aa01fc03d867b02c613543ea81b480170fac00080bd018a01ac299800b120a0644010870e801701ac06293710016059401280b900da1d5c78d8165018a004400a4025800202f438785330043005448480211e36011401a808b02ae2be200ac0b9181602d4057400b817a34bc2b5816b00ee1c3c1e983ef081604ac04380f90951000e0628015000600bc00580b918162d2c04287571e3601cc01c400b8002000c00a805f005e06bc605800b0172015404286db0eae1d8478d883b1e7a46040908bf5002e01ac031814c802b02f400180c501da00bc0d780b90a3a010460580850eae1d743b08f1b0e8e1f1441d80371696010c051801509d610e40d88025016e023473540378002302c05c829900a202bc79e86090242099c01f403381da014c726402f805e0e34019803d00d6011c01b403d806600bc1c6803d008f19cc011800104ce02e404f834d024200fe04b91c0807b00bc0028001071a00f428f87fb02424a0400080b9167e0d1c04f4017817a005a019c03300730fac0354033805e00cc1c68d3301b2470401bc0010066347c1d8803d0a3e1fec05d80ad10ce0482008c05f071a0fac03585331a62004468e40339e360082017c0bd00020ec43878021107a00cc9da806b07d600ba019c0bd0762008478d870f071a00cc02f80c709ea0fac0358d1d00de00460b18ef3002200fc7144033817a0ec4387802e80431d5c04d80b8800705ac0628002801b219c8da80630112137a001c0bd0e1e000c0598013001a008431c806902a600ae03281010f25008605e8001000602cc3878013012a00340d7802100ee00ac0a9804f00ce02a456984b500b900ae009801f0102118402380a4804302f4006841f0292032c0618057004200dc03080c901ee0f64047400387d602f4000870f006602cc0358003000a242401c810900562d643ca8bc2807300140488071010e2db431c905515c2191c1f680388123032c1e9807680e30fbc095403381a24d9c3704003883e000c00f8071154a00cc0008bf70a3223cc4248b811766024403191bb23362d3c0a2864f00e6158479a4071800214cc00181490856061468c81091e3601c40518d1f168e1e545d5406f800214cc002806f069a24245eb812100c62dba05ec6b7000102ee59f8005175d02de0128e52800304c400040b5817209e458340b38db61c3a02cc059028501960a78064811704bc045402b8056050a058c0ff028501d60978074815f22840a14033829e00ca03ec12f00f902b643081428153053c09b40a785a6050a052c14f0895028e8488142813f1e6c0a1409ba29e050a04cc12f2721025e097903e8123053c489408d825e49c2042cd5d0285020e824814280ff053c6dc4073a09a050a036c4430285015e097814f0825012e0978cae809317740a14047810a050a022c2d10285010e06f8142808302d40a14031829e11da00cc12f01a5005608e8142802304440a140058596050a000c06d000a0004083805f005d00060978143006200040a0808d017a06a40b581690172453c1658757100a2cfa000c0310022000400a80b900062b340d58aca802b00540a183b100823d4c47d401582860b4c5664011806200f400880b9002a02440a180b90a6a0b2c00c889902fe228426887610c1618342d9883b188e18fc793403d9aae050a008c1ab012100060a180310086000400881ab05a22cb2008c14305a22caa000c12f008600c40088c7303064c5c3d58bd500024d72008c043006206ac01e40019ef20cfc0b481210002253400883eb1ec6340c5a28048807b04bc1c6818900fe01145eb803d01fa05a2022c12f067e347c090816903d2004467b4043828600c41c680b9002a099c0bd8043008a2f5c3cd88a1067e18243bc8120808b05ec05c81430a6a146c14c80b5114201fc1ac84d1003205c4304860b0c1a17e446085b30426311c31e80f28087050c63987bb17a900560a1803105a2050c5968083229e00543ab40318286010c0a48a45003e045c5238003139a068416887ad13c20b2c4f980310242062c9908a0b145605d402b84368087050c1d880730086017c2f48093036e106a021c14301720b2c4f9914f0eb21eb43ae87c5076201cc0c380b502ce)) (q (ReplayFast.packedGroup 2 0x405080070172282c0208389068e2232003c00b07d6001a005c0030002003c005805f001a19fc33e806b0076282a005c00b002601aa005c0010006002c007c003018a285c00680010006003c312837700221eac3d6883d0eb202ac0368a3301720524009c3eb0011004600080c5000632d402c8a0a801f) (q (ReplayFast.packedGroup 1 0x1c0358005029200245228d19021228aa002c003001602e404d87590ec21eb441d800d1416001405389f3139a18e495f84fc801b32d400040078006) (ReplayFast.packedGroup 0 0x1310006031450b80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34484 : (runProg 6 (evenMask 217) (s34484,get4 s34484 0) p34484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h56 h64 h76 h80 h92 h94 h99 h103 h108 h120 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s34484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,(R (R Z5243 u56 56) u120 120),Z934,Z934⟩,⟨Z1837,(R (R Z5743 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4325,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1108 24),Z5341,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2048,Z5968,Z2048,Z2048⟩,⟨Z3009,(R (R Z7370 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4717 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1329,Z5455,Z1329,Z1329⟩,⟨(R u109 Z2322 109),Z6180,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u76 Z547 76),Z4849,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5606 u126 126),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2523 49),(R Z6504 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3505⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3850,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z984,(R Z5275 u126 126),Z984,Z984⟩,⟨(R u109 Z1905 109),(R (R Z5779 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6857,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4414 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1155 24),(R (R Z5369 u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3037,Z7554,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z381 80),Z4784,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1376,(R Z5497 u126 126),Z1376,Z1376⟩,⟨(R u109 Z2356 109),Z6262,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3323⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4875,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),(R (R (R Z5648 u56 56) u120 120) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),Z6548,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,Z5306,Z1003,Z1003⟩,⟨Z1954,(R Z5816 u126 126),Z1954,Z1954⟩,⟨(R u113 Z2921 113),(R Z6958 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z277,(R (R Z4497 u56 56) u120 120),Z277,Z277⟩,⟨(R u24 Z1202 24),(R (R Z5408 u56 56) u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2184 u108 108),Z6070,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7696 u64 64) u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4808,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1415,(R Z5530 u126 126),Z1415,Z1415⟩,⟨(R u109 Z2421 109),Z6378,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3375⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5194,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1723,Z5688,Z1723,Z1723⟩,⟨(R u113 Z2612 113),Z6618,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4035 u56 56) u120 120),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1042,Z5324,Z1042,Z1042⟩,⟨Z1976,(R (R Z5859 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2975,(R (R (R Z7121 u44 44) u92 92) u108 108),Z2975,Z2975⟩⟩,⟨⟨Z314,Z4611,Z314,Z314⟩,⟨(R u93 Z1281 93),Z5433,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2238 u108 108),(R Z6128 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3176,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3176,Z3176⟩⟩,⟨⟨(R Z510 u78 78),Z4827,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1491 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R (R Z6422 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3458⟩,⟨⟨Z883,(R (R Z5218 u56 56) u120 120),Z883,Z883⟩,⟨(R Z1759 u97 97),(R (R Z5713 u56 56) u120 120),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2663,Z6660,Z2663,Z2663⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,Z5253,Z958,Z958⟩,⟨(R u99 Z1847 99),(R (R Z5747 u56 56) u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2734,Z6800,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4354 u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1128,(R Z5350 u126 126),Z1128,Z1128⟩,⟨(R u103 Z2058 103),Z5980,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3017,(R Z7394 u64 64),Z3017,Z3017⟩⟩,⟨⟨Z354,(R Z4731 u126 126),Z354,Z354⟩,⟨(R (R Z1354 u92 92) u94 94),Z5461,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2326 109),Z6194,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3300,(R Z7841 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z554,(R (R Z4855 u56 56) u120 120),Z554,Z554⟩,⟨(R u29 Z1554 29),Z5614,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2527 49),(R Z6512 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R Z5283 u126 126),Z989,Z989⟩,⟨(R u109 Z1917 109),(R Z5788 u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2805,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2805,Z2805⟩⟩,⟨⟨Z247,Z4449,Z247,Z247⟩,⟨Z1186,Z5375,Z1186,Z1186⟩,⟨(R Z2133 u97 97),(R Z6028 u64 64),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3043,(R Z7582 u92 92),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z388 80),Z4789,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1401,(R (R Z5503 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2382,Z6278,Z2382,Z2382⟩,Z3333⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4888,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1592 93),Z5654,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2574,Z6558,Z2574,Z2574⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3986,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1008 24),(R Z5310 u126 126),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1963,(R Z5845 u126 126),Z1963,Z1963⟩,⟨(R u113 Z2934 113),(R (R (R Z6985 u44 44) u92 92) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z289,(R Z4506 u126 126),Z289,Z289⟩,⟨(R u24 Z1207 24),(R (R Z5412 u56 56) u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2188 u108 108),Z6078,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3083,(R (R (R Z7712 u44 44) u92 92) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u14 Z466 14),Z4812,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1422,Z5537,Z1422,Z1422⟩,⟨Z2435,Z6386,Z2435,Z2435⟩,Z3412⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5201,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1735,(R (R Z5694 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2616 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4043 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z5328,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z5866 u126 126),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2987,(R Z7151 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R Z324 u39 39),(R (R Z4677 u56 56) u120 120),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1293 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2302 45),Z6140,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3182 u64 64),(R Z7767 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z529,Z4835,Z529,Z529⟩,⟨(R u93 Z1495 93),Z5580,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),Z6432,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩,⟨⟨Z920,Z5222,Z920,Z920⟩,⟨(R Z1763 u97 97),Z5719,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2674,Z6696,Z2674,Z2674⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z968,Z5259,Z968,Z968⟩,⟨(R u99 Z1854 99),Z5751,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2754,Z6812,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z185 76),Z4381,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5358,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u103 Z2065 103),Z5992,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3028,(R Z7500 u64 64),Z3028,Z3028⟩⟩,⟨⟨Z360,Z4771,Z360,Z360⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5469 u56 56) u120 120),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2331 45),Z6210,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3313 u126 126),(R Z7850 u64 64),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨Z558,Z4859,Z558,Z558⟩,⟨(R u29 Z1564 29),Z5633,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),(R Z6524 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z995 24),Z5298,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1936,Z5801,Z1936,Z1936⟩,⟨(R u103 Z2829 103),(R Z6883 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u14 Z258 14),Z4459,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1192,Z5381,Z1192,Z1192⟩,⟨(R Z2159 u44 44),Z6046,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3047,(R Z7611 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u80 Z397 80),Z4796,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1406,Z5507,Z1406,Z1406⟩,⟨(R u45 Z2394 45),Z6350,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3351⟩,⟨⟨Z741,(R Z4896 u126 126),Z741,Z741⟩,⟨Z1606,Z5660,Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R Z6566 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3998,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,Z5314,Z1025,Z1025⟩,⟨Z1967,(R Z5850 u126 126),Z1967,Z1967⟩,⟨Z2952,(R Z7015 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z296,(R (R Z4537 u56 56) u120 120),Z296,Z296⟩,⟨(R u24 Z1215 24),Z5420,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R Z2211 u35 35) u44 44),Z6086,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7722 u64 64) u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R Z483 u12 12),Z4817,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1431,Z5541,Z1431,Z1431⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6398 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3427⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5206 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,Z5701,Z1750,Z1750⟩,⟨Z2644,(R (R Z6640 u44 44) u108 108),Z2644,Z2644⟩,Z3716⟩⟩,⟨⟨⟨Z160,(R (R Z4239 u56 56) u120 120),Z160,Z160⟩,⟨(R u93 Z1088 93),Z5333,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z5870 u56 56) u120 120),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2994 u126 126),(R Z7169 u64 64),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z332,(R (R Z4695 u56 56) u120 120),Z332,Z332⟩,⟨Z1310,Z5445,Z1310,Z1310⟩,⟨(R u109 Z2314 109),Z6148,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3233 u64 64),(R (R Z7800 u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4839,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R u93 Z1499 93) u94 94),(R Z5586 u126 126),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u113 Z2511 113),Z6440,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩,⟨⟨Z924,Z5230,Z924,Z924⟩,⟨(R u99 Z1800 99),Z5724,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2678,Z6718,Z2678,Z2678⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R Z5266 u126 126),Z979,Z979⟩,⟨Z1863,(R (R Z5770 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2779,(R (R Z6838 u64 64) u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4405 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z5363,Z1148,Z1148⟩,⟨Z2083,(R (R Z6003 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3032,(R Z7530 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4780 u56 56) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1368,(R (R Z5490 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6226,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3317⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4869,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2551 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z5302,Z999,Z999⟩,⟨Z1946,(R Z5809 u126 126),Z1946,Z1946⟩,⟨(R u103 Z2833 103),(R Z6916 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u14 Z265 14),Z4471,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1197 u88 88),(R (R Z5399 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2179,(R Z6058 u92 92),Z2179,Z2179⟩,⟨Z3054,(R Z7622 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u1 Z420 1),Z4802,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1410 u92 92),Z5521,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6364,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3357⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4901 u126 126),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5669,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6606,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4013,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),Z5318,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1972,(R Z5855 u126 126),Z1972,Z1972⟩,⟨Z2963,(R Z7035 u64 64),Z2963,Z2963⟩⟩,⟨⟨Z300,(R Z4547 u126 126),Z300,Z300⟩,⟨(R (R u24 Z1227 24) u56 56),(R Z5429 u126 126),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨(R u99 Z2230 99),Z6114,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7747 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z499 76),Z4823,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1476 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2476 80),Z6410,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5211,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R Z5707 u126 126),Z1755,Z1755⟩,⟨Z2652,(R (R (R Z6650 u44 44) u64 64) u108 108),Z2652,Z2652⟩,Z3724⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4278,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1099 24),Z5337,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨(R Z2998 u126 126),(R (R Z7265 u44 44) u108 108),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u103 Z341 103),Z4706,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1322,(R (R Z5450 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u109 Z2318 109),Z6160,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R (R Z7820 u44 44) u108 108),Z3242,Z3242⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4845 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1504 29),Z5598,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),(R Z6448 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3498⟩,⟨⟨Z930,Z5234,Z930,Z930⟩,⟨Z1818,Z5737,Z1818,Z1818⟩,⟨(R u49 Z2688 49),(R Z6730 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z936,(R Z5245 u126 126),Z936,Z936⟩,⟨(R (R Z1840 u35 35) u44 44),Z5744,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R u113 Z2719 113),(R Z6747 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4345,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 Z1111 24),Z5342,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5974,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3011,Z7375,Z3011,Z3011⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4719 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1341,Z5457,Z1341,Z1341⟩,⟨(R u109 Z2323 109),Z6182,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R (R Z7830 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u76 Z548 76),Z4850,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1509 29),Z5607,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3852,Z35,Z35⟩,⟨Z985,Z5279,Z985,Z985⟩,⟨(R u109 Z1906 109),(R (R Z5783 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6858,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4415 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1158 24),Z5370,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3038,(R Z7560 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z383,Z4785,Z383,Z383⟩,⟨Z1382,(R (R Z5499 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u109 Z2357 109),(R (R Z6266 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4885 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2556 113),Z6552,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,(R (R Z5307 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1956,(R (R Z5839 u56 56) u120 120),Z1956,Z1956⟩,⟨(R u113 Z2927 113),(R Z6960 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z283,(R (R Z4498 u56 56) u120 120),Z283,Z283⟩,⟨(R u24 Z1203 24),Z5409,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2185 u108 108),Z6072,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R (R Z7705 u44 44) u92 92) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4809 u56 56) u120 120),Z455,Z455⟩,⟨Z1417,Z5531,Z1417,Z1417⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6380,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3382⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5195,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1725,(R (R Z5689 u56 56) u120 120),Z1725,Z1725⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6620,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),(R Z5325 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u99 Z2004 99) 103),(R (R Z5863 u56 56) u120 120),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2976,(R Z7136 u64 64),Z2976,Z2976⟩⟩,⟨⟨Z317,(R (R Z4657 u56 56) u120 120),Z317,Z317⟩,⟨(R u93 Z1286 93),Z5434,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2297 45),Z6130,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3179 u64 64),(R Z7758 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z512,Z4831,Z512,Z512⟩,⟨(R u93 Z1492 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2494 49),(R (R Z6424 u44 44) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3460⟩,⟨⟨Z906,Z5219,Z906,Z906⟩,⟨(R Z1760 u97 97),Z5714,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2668,Z6676,Z2668,Z2668⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z959,(R (R Z5254 u56 56) u120 120),Z959,Z959⟩,⟨(R u99 Z1848 99),(R (R (R Z5748 u56 56) u120 120) u126 126),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2742,(R Z6807 u92 92),Z2742,Z2742⟩⟩,⟨⟨(R u76 Z182 76),(R Z4361 u126 126),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1131,Z5351,Z1131,Z1131⟩,⟨(R u103 Z2060 103),(R Z5986 u92 92),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3018,(R Z7490 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u24 Z356 24),Z4768,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5462 u126 126),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2328 109),Z6202,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3309,(R Z7842 u64 64),Z3309,Z3309⟩⟩,⟨⟨Z555,Z4856,Z555,Z555⟩,⟨(R u29 Z1555 29),(R Z5615 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),(R Z6516 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z990 24),(R (R Z5294 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1924,(R (R Z5798 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6873 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u14 Z249 14),Z4450,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1187,Z5376,Z1187,Z1187⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨Z3044,(R (R Z7587 u64 64) u92 92),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z390 80),Z4790,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1402,(R (R (R Z5504 u56 56) u120 120) u126 126),Z1402,Z1402⟩,⟨(R u45 Z2383 45),Z6284,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3337⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4890 u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),Z5656,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,Z6560,Z2575,Z2575⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3989,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z5311,Z1009,Z1009⟩,⟨Z1964,(R (R Z5847 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u113 Z2939 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z292,(R Z4507 u126 126),Z292,Z292⟩,⟨(R u24 Z1209 24),(R (R (R Z5413 u56 56) u120 120) u126 126),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨Z3089,(R (R (R Z7715 u44 44) u92 92) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u14 Z476 14),Z4813,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1424,(R (R Z5538 u56 56) u120 120),Z1424,Z1424⟩,⟨(R (R Z2456 u44 44) u64 64),Z6390,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3417⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5203,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1736,(R (R Z5698 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z6634 u44 44) u108 108),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4046,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1077 93),Z5329,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5867,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2988,(R (R Z7152 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4679 u56 56) u120 120),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1299 93),(R Z5441 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2303 45),(R (R Z6142 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3183,(R (R Z7797 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z531,(R Z4836 u126 126),Z531,Z531⟩,⟨(R u93 Z1496 93),(R (R Z5581 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),Z6434,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨Z921,Z5223,Z921,Z921⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5721 u56 56) u120 120),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R Z2675 u120 120),(R Z6700 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5261,Z969,Z969⟩,⟨Z1856,(R Z5752 u126 126),Z1856,Z1856⟩,⟨(R Z2757 u56 56),(R Z6817 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z187 76),Z4382,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5359 u56 56) u120 120),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2067,Z5998,Z2067,Z2067⟩,⟨Z3029,(R (R (R Z7515 u44 44) u92 92) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u24 Z363 24),Z4773,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1360,Z5474,Z1360,Z1360⟩,⟨(R u45 Z2332 45),Z6218,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7851 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z564,(R (R Z4864 u56 56) u120 120),Z564,Z564⟩,⟨(R u29 Z1565 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),(R Z6528 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z996 24),(R (R Z5299 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1937,(R (R Z5803 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u103 Z2830 103),Z6893,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4462 u126 126),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1193,Z5385,Z1193,Z1193⟩,⟨Z2161,Z6048,Z2161,Z2161⟩,⟨Z3049,(R (R Z7612 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨(R Z402 u88 88),Z4798,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1407 u92 92),(R Z5508 u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2395 45),(R Z6358 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3352⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4898 u56 56) u120 120),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5661 u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2586 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4001,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1031,Z5315,Z1031,Z1031⟩,⟨Z1968,(R Z5852 u126 126),Z1968,Z1968⟩,⟨Z2958,(R (R Z7016 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4538 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1218 24),Z5422,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2212 u44 44),(R Z6098 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z7731 u64 64) u92 92),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z488 76),Z4819,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1437 u12 12),(R (R Z5547 u56 56) u120 120),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6400 u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3428⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5208,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,(R (R Z5702 u56 56) u120 120),Z1751,Z1751⟩,⟨Z2648,(R (R Z6642 u44 44) u108 108),Z2648,Z2648⟩,Z3718⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4246 u126 126),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1091,Z5334,Z1091,Z1091⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R (R Z5871 u56 56) u120 120) u126 126),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R Z2995 u126 126),(R Z7172 u64 64),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R u103 Z333 103),Z4698,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1311,Z5447,Z1311,Z1311⟩,⟨(R u109 Z2315 109),Z6152,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z7802 u44 44) u64 64) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z539 76),Z4840,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1501 29),Z5588,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),Z6442,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩,⟨⟨Z925,(R (R Z5231 u56 56) u120 120),Z925,Z925⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5733,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R Z2679 u120 120),(R Z6720 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z5267,Z980,Z980⟩,⟨(R Z1870 u108 108),(R Z5772 u126 126),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6841 u44 44) u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4406 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1151 24),Z5364,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z2084 45),(R (R Z6004 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3033,(R (R Z7539 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u24 Z372 24),Z4781,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1369,Z5493,Z1369,Z1369⟩,⟨(R u45 Z2337 45),Z6238,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3319⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4872 u56 56) u120 120),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1569 29),Z5644,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2552 113),(R (R Z6543 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1000 24),(R (R Z5303 u56 56) u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1947,(R (R Z5811 u56 56) u120 120),Z1947,Z1947⟩,⟨(R Z2835 u120 120),(R Z6931 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4479,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1198 u88 88),(R Z5401 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2180,(R Z6060 u92 92),Z2180,Z2180⟩,⟨Z3056,(R Z7626 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u65 Z440 65),Z4803,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),Z5522,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2411 109),(R (R Z6374 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3359⟩,⟨⟨(R u80 Z755 80),Z4902,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5675,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),Z6608,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1039 u92 92),Z5320,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1973,Z5856,Z1973,Z1973⟩,⟨Z2964,(R Z7067 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z302,Z4551,Z302,Z302⟩,⟨Z1254,Z5430,Z1254,Z1254⟩,⟨Z2231,Z6118,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7748 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4824 u126 126),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5570 u126 126),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2477 80),Z6412,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5213,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z5708,Z1756,Z1756⟩,⟨(R Z2653 u56 56),(R (R (R Z6652 u44 44) u64 64) u108 108),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4298 u56 56) u120 120),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1102,(R Z5338 u126 126),Z1102,Z1102⟩,⟨Z2041,Z5960,Z2041,Z2041⟩,⟨Z2999,(R Z7271 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4711 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1323,Z5451,Z1323,Z1323⟩,⟨(R u109 Z2319 109),(R Z6166 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3244,(R (R Z7821 u44 44) u108 108),Z3244,Z3244⟩⟩,⟨⟨(R u76 Z544 76),Z4846,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1505 29),Z5599,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R Z6494 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩,⟨⟨Z931,Z5236,Z931,Z931⟩,⟨Z1830,Z5738,Z1830,Z1830⟩,⟨(R u49 Z2693 49),Z6735,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z941,Z5246,Z941,Z941⟩,⟨(R (R Z1843 u35 35) u44 44),(R Z5745 u126 126),(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨(R u113 Z2720 113),(R Z6795 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z179,Z4350,Z179,Z179⟩,⟨Z1114,Z5347,Z1114,Z1114⟩,⟨(R (R Z2054 u39 39) u56 56),Z5976,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z3012,(R Z7376 u64 64),Z3012,Z3012⟩⟩,⟨⟨Z347,(R Z4723 u126 126),Z347,Z347⟩,⟨Z1342,Z5459,Z1342,Z1342⟩,⟨(R u109 Z2324 109),(R Z6190 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3296,(R (R (R Z7831 u44 44) u64 64) u108 108),Z3296,Z3296⟩⟩,⟨⟨Z550,Z4852,Z550,Z550⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5610,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R (R Z5281 u56 56) u120 120),Z986,Z986⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5784 u56 56) u120 120) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,(R Z6862 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),Z4418,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1164,(R Z5371 u126 126),Z1164,Z1164⟩,⟨(R u109 Z2122 109),Z6024,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3041,(R Z7563 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z384 80),Z4786,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1383,(R Z5501 u126 126),Z1383,Z1383⟩,⟨(R u109 Z2360 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3328⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4886,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1590 93),(R Z5652 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),Z6554,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1006 24),(R (R (R Z5308 u56 56) u120 120) u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1961,(R (R Z5843 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u113 Z2928 113),(R Z6970 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z285,(R (R Z4499 u56 56) u120 120),Z285,Z285⟩,⟨(R u24 Z1204 24),(R Z5410 u126 126),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2186 u108 108),(R (R Z6074 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3079,(R Z7706 u92 92),Z3079,Z3079⟩⟩,⟨⟨Z459,Z4810,Z459,Z459⟩,⟨Z1418,Z5532,Z1418,Z1418⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6382,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3385⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5197,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1727,(R Z5691 u126 126),Z1727,Z1727⟩,⟨(R u113 Z2614 113),Z6624,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4041 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,Z5326,Z1065,Z1065⟩,⟨(R u103 Z2007 103),(R (R (R Z5864 u56 56) u120 120) u126 126),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2982,(R (R Z7145 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨Z321,(R (R Z4659 u56 56) u120 120),Z321,Z321⟩,⟨(R u93 Z1287 93),Z5436,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2298 45),Z6132,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3180 u64 64),(R Z7762 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z524,Z4833,Z524,Z524⟩,⟨(R u93 Z1493 93),Z5578,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2496 49),Z6426,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3462⟩,⟨⟨Z907,(R Z5220 u126 126),Z907,Z907⟩,⟨(R Z1761 u97 97),(R Z5715 u126 126),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2669,Z6680,Z2669,Z2669⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,(R Z5256 u126 126),Z960,Z960⟩,⟨(R u99 Z1850 99),(R (R Z5749 u56 56) u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2751,Z6810,Z2751,Z2751⟩⟩,⟨⟨Z183,(R Z4362 u126 126),Z183,Z183⟩,⟨Z1140,Z5352,Z1140,Z1140⟩,⟨(R u103 Z2061 103),(R Z5988 u92 92),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3023,(R (R Z7494 u44 44) u108 108),Z3023,Z3023⟩⟩,⟨⟨Z357,Z4769,Z357,Z357⟩,⟨(R (R Z1356 u92 92) u94 94),Z5463,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2329,(R (R Z6206 u44 44) u108 108),Z2329,Z2329⟩,⟨(R (R Z3311 u120 120) u126 126),(R Z7845 u64 64),(R (R Z3311 u120 120) u126 126),(R (R Z3311 u120 120) u126 126)⟩⟩,⟨⟨Z556,(R Z4857 u126 126),Z556,Z556⟩,⟨(R u29 Z1556 29),Z5616,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),(R Z6518 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,(R Z5296 u126 126),Z991,Z991⟩,⟨Z1931,Z5799,Z1931,Z1931⟩,⟨(R u103 Z2827 103),(R Z6877 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4453 u56 56) u120 120),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1190,(R (R Z5378 u56 56) u120 120),Z1190,Z1190⟩,⟨Z2156,Z6034,Z2156,Z2156⟩,⟨Z3045,(R Z7596 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z392,Z4794,Z392,Z392⟩,⟨Z1403,(R (R Z5505 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u45 Z2385 45),Z6288,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3339⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4894 u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1594 93),Z5658,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z6562,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩⟩,⟨⟨⟨Z87,Z3990,Z87,Z87⟩,⟨Z1018,(R Z5312 u126 126),Z1018,Z1018⟩,⟨Z1965,(R (R (R Z5848 u56 56) u120 120) u126 126),Z1965,Z1965⟩,⟨Z2942,(R (R Z7009 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z294 u78 78),Z4510,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1212 24),(R (R Z5414 u56 56) u120 120),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2205,Z6082,Z2205,Z2205⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R (R Z7716 u44 44) u92 92) u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z477 14),Z4814,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1426,Z5539,Z1426,Z1426⟩,⟨(R (R Z2457 u16 16) u44 44),Z6392,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5204 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1737,Z5699,Z1737,Z1737⟩,⟨Z2628,(R (R Z6636 u44 44) u108 108),Z2628,Z2628⟩,Z3710⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4237 u56 56) u120 120),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1082 93),Z5330,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2013 103),(R Z5868 u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2992,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z329,(R Z4687 u126 126),Z329,Z329⟩,⟨Z1304,Z5442,Z1304,Z1304⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6144 u44 44) u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3211,(R (R Z7798 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z535 u12 12),Z4837,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1497 93),(R (R (R Z5582 u56 56) u120 120) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),Z6436,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨Z922,Z5224,Z922,Z922⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5722,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R Z2676 u120 120),Z6713,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z5263,Z970,Z970⟩,⟨Z1857,(R (R Z5757 u56 56) u120 120),Z1857,Z1857⟩,⟨(R Z2758 u56 56),(R Z6831 u92 92),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z190,Z4383,Z190,Z190⟩,⟨(R Z1146 u94 94),Z5360,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2069,Z6000,Z2069,Z2069⟩,⟨Z3030,(R Z7516 u92 92),Z3030,Z3030⟩⟩,⟨⟨(R u24 Z365 24),Z4775,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1363,(R (R Z5477 u56 56) u120 120),Z1363,Z1363⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6222,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3315 u120 120),(R Z7852 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4866 u126 126),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1566 29),Z5638,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),Z6538,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,Z5300,Z997,Z997⟩,⟨Z1940,(R (R Z5807 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2831,(R (R Z6894 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u14 Z262 14),(R Z4463 u126 126),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1195 u88 88),(R (R Z5386 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2170,Z6050,Z2170,Z2170⟩,⟨Z3051,(R (R Z7616 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u1 Z408 1),Z4799,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1408 u92 92),(R (R Z5517 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2398 45),(R Z6360 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3353⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R Z4899 u56 56) u120 120) u126 126),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u80 Z1642 80),Z5662,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2588 49),(R (R Z6603 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5316,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1969,(R (R Z5853 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2959,(R (R Z7017 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4539 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u24 Z1222 24),Z5424,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R Z2215 u35 35),(R Z6100 u64 64),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3105,(R (R Z7732 u64 64) u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z489 76),Z4821,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1439 u12 12),(R Z5549 u126 126),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6406 u92 92),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3430⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5209,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1752,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1752,Z1752⟩,⟨(R Z2650 u56 56),(R (R Z6644 u44 44) u108 108),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨Z164,Z4254,Z164,Z164⟩,⟨Z1095,Z5335,Z1095,Z1095⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5954,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2996,Z7209,Z2996,Z2996⟩⟩,⟨⟨(R u103 Z336 103),(R Z4701 u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1317,Z5448,Z1317,Z1317⟩,⟨(R u109 Z2316 109),Z6154,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R Z7807 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4842,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z6444,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩,⟨⟨Z926,Z5232,Z926,Z926⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5734 u56 56) u120 120),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R Z2680 u120 120),Z6723,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3843,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z981,Z5270,Z981,Z981⟩,⟨(R Z1894 u39 39),Z5773,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6847 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4407 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1152 24),Z5366,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2110 109),Z6006,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3034,(R (R Z7547 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R Z375 u16 16),(R Z4782 u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1370,Z5494,Z1370,Z1370⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6242,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3320⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4873,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1580 93),(R Z5645 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1001 24),Z5304,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1950,(R (R (R Z5812 u56 56) u120 120) u126 126),Z1950,Z1950⟩,⟨Z2893,Z6946,Z2893,Z2893⟩⟩,⟨⟨Z270,Z4487,Z270,Z270⟩,⟨(R Z1199 u88 88),Z5403,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2182,Z6062,Z2182,Z2182⟩,⟨Z3061,(R Z7629 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z441 65),Z4804,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z5527,Z1412,Z1412⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6375 u44 44) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3372⟩,⟨⟨(R u80 Z757 80),(R Z4903 u126 126),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5676 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6614,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4033 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5322,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1974,(R (R Z5857 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2965,(R Z7106 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z305,(R (R Z4575 u56 56) u120 120),Z305,Z305⟩,⟨(R u29 Z1255 29),Z5431,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2232 99),Z6120,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7749 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z501 76),Z4825,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1489 93),Z5571,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2481 80),Z6418,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5215,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1757,Z5710,Z1757,Z1757⟩,⟨(R Z2654 u56 56),Z6656,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4307 u126 126),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1105,Z5339,Z1105,Z1105⟩,⟨Z2043,Z5962,Z2043,Z2043⟩,⟨Z3005,(R (R (R Z7277 u44 44) u64 64) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z343,(R (R (R Z4714 u56 56) u120 120) u126 126),Z343,Z343⟩,⟨Z1327,(R Z5452 u126 126),Z1327,Z1327⟩,⟨(R u109 Z2320 109),(R Z6168 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u76 Z545 76),(R Z4847 u126 126),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5603,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6496 u92 92),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3501⟩,⟨⟨Z932,Z5237,Z932,Z932⟩,⟨Z1831,(R (R Z5739 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R Z6737 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z957,Z5247,Z957,Z957⟩,⟨(R u99 Z1845 99),Z5746,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2731,(R (R Z6799 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z180,(R (R Z4353 u56 56) u120 120),Z180,Z180⟩,⟨Z1127,(R (R Z5348 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u103 Z2057 103),Z5978,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3016,(R (R (R Z7382 u44 44) u64 64) u108 108),Z3016,Z3016⟩⟩,⟨⟨Z353,(R Z4730 u126 126),Z353,Z353⟩,⟨Z1353,(R (R Z5460 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2325 109),(R Z6192 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3297,(R (R (R Z7832 u44 44) u64 64) u108 108),Z3297,Z3297⟩⟩,⟨⟨Z551,Z4854,Z551,Z551⟩,⟨Z1553,(R (R Z5613 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2526 49),(R Z6510 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3857,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,Z5282,Z988,Z988⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5785 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2802,(R (R Z6863 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z244,Z4427,Z244,Z244⟩,⟨Z1167,Z5372,Z1167,Z1167⟩,⟨(R u109 Z2128 109),(R Z6026 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3042,(R Z7580 u92 92),Z3042,Z3042⟩⟩,⟨⟨Z386,Z4787,Z386,Z386⟩,⟨Z1400,Z5502,Z1400,Z1400⟩,⟨(R (R Z2381 u78 78) u126 126),Z6272,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3331⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4887 u126 126),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1591 93),Z5653,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),Z6556,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1007 24),(R (R Z5309 u56 56) u120 120),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1962,Z5844,Z1962,Z1962⟩,⟨(R u113 Z2933 113),(R Z6984 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z286,Z4503,Z286,Z286⟩,⟨(R u24 Z1206 24),Z5411,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2187,(R (R Z6076 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3080,(R (R Z7711 u64 64) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u14 Z465 14),(R Z4811 u126 126),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1420,Z5535,Z1420,Z1420⟩,⟨(R u109 Z2424 109),Z6384,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3395⟩,⟨⟨(R u80 Z813 80),Z5198,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1734,Z5693,Z1734,Z1734⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z6630 u44 44) u108 108),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4042 u126 126),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u93 Z1070 93),Z5327,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R Z5865 u56 56) u120 120),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2986,Z7146,Z2986,Z2986⟩⟩,⟨⟨(R Z323 u39 39),Z4663,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),Z5437,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2299 45),Z6138,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3181 u64 64),(R Z7765 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z525,(R (R Z4834 u56 56) u120 120),Z525,Z525⟩,⟨(R u93 Z1494 93),(R Z5579 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),Z6428,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3463⟩,⟨⟨Z908,Z5221,Z908,Z908⟩,⟨(R Z1762 u97 97),Z5718,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2670,(R Z6688 u64 64),Z2670,Z2670⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,Z5257,Z967,Z967⟩,⟨(R u99 Z1851 99),(R Z5750 u126 126),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2752,(R (R Z6811 u44 44) u108 108),Z2752,Z2752⟩⟩,⟨⟨(R u76 Z184 76),Z4366,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5353,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u103 Z2063 103),Z5990,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3026,Z7495,Z3026,Z3026⟩⟩,⟨⟨(R u24 Z359 24),Z4770,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1358 u94 94),Z5464,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z6208 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3312 u120 120) u126 126),(R Z7847 u64 64),(R (R Z3312 u120 120) u126 126),(R (R Z3312 u120 120) u126 126)⟩⟩,⟨⟨Z557,Z4858,Z557,Z557⟩,⟨(R u29 Z1557 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),(R Z6520 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z994 24),Z5297,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1934,(R Z5800 u126 126),Z1934,Z1934⟩,⟨Z2828,(R Z6882 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4454 u56 56) u120 120),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1191,(R Z5380 u126 126),Z1191,Z1191⟩,⟨(R Z2157 u44 44),Z6038,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3046,(R (R Z7605 u44 44) u108 108),Z3046,Z3046⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4795 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1404,(R Z5506 u126 126),Z1404,Z1404⟩,⟨(R u45 Z2386 45),(R Z6290 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3341⟩,⟨⟨Z724,Z4895,Z724,Z724⟩,⟨(R u93 Z1595 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),Z6564,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3994,Z88,Z88⟩,⟨Z1019,Z5313,Z1019,Z1019⟩,⟨Z1966,(R (R Z5849 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2946,Z7011,Z2946,Z2946⟩⟩,⟨⟨(R Z295 u78 78),Z4533,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 Z1213 24),(R Z5417 u126 126),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R Z2210 u35 35) u44 44),Z6084,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z478 14),Z4816,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1428,(R Z5540 u126 126),Z1428,Z1428⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6394,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3424⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5205,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1749,(R Z5700 u126 126),Z1749,Z1749⟩,⟨Z2642,(R (R Z6638 u44 44) u108 108),Z2642,Z2642⟩,Z3715⟩⟩,⟨⟨⟨Z141,(R (R Z4238 u56 56) u120 120),Z141,Z141⟩,⟨(R u93 Z1083 93),Z5331,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R (R Z5869 u56 56) u120 120) u126 126),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R Z2993 u126 126),(R Z7166 u64 64),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4694 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1307,Z5443,Z1307,Z1307⟩,⟨(R u109 Z2313 109),Z6146,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R (R Z7799 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4838,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),Z6438,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩,⟨⟨Z923,Z5228,Z923,Z923⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5723 u126 126),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R Z2677 u120 120),Z6715,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,(R (R Z5264 u56 56) u120 120),Z971,Z971⟩,⟨Z1860,(R Z5759 u126 126),Z1860,Z1860⟩,⟨Z2770,(R Z6833 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z194,Z4402,Z194,Z194⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5361 u126 126),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2082 u120 120),(R (R Z6002 u44 44) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3031,Z7525,Z3031,Z3031⟩⟩,⟨⟨Z366,Z4777,Z366,Z366⟩,⟨Z1364,(R Z5479 u126 126),Z1364,Z1364⟩,⟨(R u45 Z2335 45),Z6224,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3316 u120 120) u126 126)⟩,⟨⟨(R u76 Z593 76),Z4867,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1567 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),Z6540,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z998,(R Z5301 u126 126),Z998,Z998⟩,⟨Z1943,Z5808,Z1943,Z1943⟩,⟨(R u103 Z2832 103),(R Z6900 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u14 Z264 14),Z4466,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1196 u88 88),Z5398,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨Z3052,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z414 1),Z4801,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1409 u92 92),Z5520,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2409 109),Z6362,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3355⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4900 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R Z5668 u56 56) u120 120),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2590 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4003,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5317,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1971,Z5854,Z1971,Z1971⟩,⟨Z2962,(R (R (R Z7021 u44 44) u64 64) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R Z299 u78 78),(R Z4545 u126 126),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R Z5427 u56 56) u120 120),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u99 Z2229 99),Z6106,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7741 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z495,(R (R Z4822 u56 56) u120 120),Z495,Z495⟩,⟨(R u29 Z1472 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2471 80),(R Z6408 u92 92),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5210,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,(R (R Z5704 u56 56) u120 120),Z1754,Z1754⟩,⟨(R Z2651 u56 56),(R (R Z6648 u44 44) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3722⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4258,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1098 24),(R (R Z5336 u56 56) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 Z2027 103),Z5956,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2997 u126 126),(R Z7240 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z340,(R Z4702 u126 126),Z340,Z340⟩,⟨Z1321,Z5449,Z1321,Z1321⟩,⟨(R u109 Z2317 109),Z6156,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R Z7816 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u76 Z542 76),Z4844,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5594 u56 56) u120 120),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2515 113),(R Z6446 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩,⟨⟨Z927,(R Z5233 u126 126),Z927,Z927⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z5736 u126 126),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2682 49),(R (R Z6724 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R (R Z5273 u56 56) u120 120),Z983,Z983⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5775 u56 56) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2783 u120 120),(R (R Z6856 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4411,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1154 24),Z5368,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2115 109),Z6008,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3035,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3035,Z3035⟩⟩,⟨⟨Z380,Z4783,Z380,Z380⟩,⟨Z1375,(R (R Z5495 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6254,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3321⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4874 u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z5647 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),Z6546,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1002 24),(R Z5305 u126 126),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1951,(R (R Z5813 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u49 Z2895 49),(R (R Z6952 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z276,Z4494,Z276,Z276⟩,⟨Z1200,(R (R Z5404 u56 56) u120 120),Z1200,Z1200⟩,⟨(R Z2183 u108 108),Z6064,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3067,(R Z7631 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u65 Z446 65),Z4806,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R (R Z5528 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2420 109),(R (R Z6376 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3373⟩,⟨⟨Z776,Z5193,Z776,Z776⟩,⟨Z1712,Z5679,Z1712,Z1712⟩,⟨(R u113 Z2605 113),Z6616,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4034 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5323 u56 56) u120 120),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1975,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1975,Z1975⟩,⟨Z2970,(R Z7120 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z308,(R (R Z4607 u56 56) u120 120),Z308,Z308⟩,⟨Z1278,Z5432,Z1278,Z1278⟩,⟨(R u99 Z2235 99),(R Z6126 u92 92),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7751 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z505,Z4826,Z505,Z505⟩,⟨(R u93 Z1490 93),Z5572,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u108 108),Z6420,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5217,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1758,Z5711,Z1758,Z1758⟩,⟨Z2662,Z6658,Z2662,Z2662⟩,Z3738⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4314,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1107 24),Z5340,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2045,Z5966,Z2045,Z2045⟩,⟨Z3006,Z7314,Z3006,Z3006⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4715 u56 56) u120 120) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1328,Z5453,Z1328,Z1328⟩,⟨(R u109 Z2321 109),Z6178,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u76 Z546 76),Z4848,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1507 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,(R Z6502 u92 92),Z2522,Z2522⟩,Z3503⟩,⟨⟨Z933,Z5242,Z933,Z933⟩,⟨Z1834,(R Z5741 u126 126),Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z6740,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34484 ok34484)
