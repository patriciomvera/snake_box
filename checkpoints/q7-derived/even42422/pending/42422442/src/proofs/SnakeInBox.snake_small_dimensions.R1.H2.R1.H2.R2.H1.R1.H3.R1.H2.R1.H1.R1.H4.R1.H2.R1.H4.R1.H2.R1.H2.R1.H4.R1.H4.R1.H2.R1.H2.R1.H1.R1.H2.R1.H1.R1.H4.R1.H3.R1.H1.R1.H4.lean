import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s39460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 135805122822326) (lf 1153012773601722382) (lf 57349)) (node (lf 33537319477261) (lf 711654507528044572) (lf 9076870070726705397868) (lf 33537319477261)) (node (lf 31339638497305) (lf 7084306415907579953182) (lf 31339638497305) (lf 31339638497305)) (node (lf 7986667591) (lf 17181138976) (lf 7986667591) (lf 7986667591))) (node (node (lf 1122313) (lf 3162391) (lf 6789140491931134230550) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1135019267223158860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9298023808193998979228) (lf 7896161319033439420456) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369885) (lf 1130538759554515012) (lf 8389369885) (lf 8389369885))) (node (node (lf 783713206178758790) (lf 3342663) (lf 1099005860212703264) (lf 783713206178758790)) (node (lf 90673421238057828838834188) (lf 112161729380396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1035945575462789314) (lf 8265096218100487585864) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9003074085041038983332) (lf 8781325793804024987656) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87421443301523) (lf 13087473688) (lf 1153055656166457382) (lf 87421443301523)) (node (lf 101716973740181) (lf 6641584554839210524696) (lf 101716973740181) (lf 101716973740181)) (node (lf 130306155323589) (lf 1130504671069667342) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248936173) (lf 9002686724887965515788) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 1335435) (lf 1711436585663037500) (lf 9003056021156922195982) (lf 1335435)) (node (lf 10551816850933027127318) (lf 878301993499017246) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 106115288604825) (lf 7379508364282998194206) (lf 106115288604825) (lf 106115288604825)) (node (lf 1108007568553853078) (lf 1098968479434702884) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 900803497552822404) (lf 3309861) (lf 8560181045397803286550) (lf 900803497552822404)) (node (lf 57728185999399) (lf 105563317338136) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292319) (lf 8265096202707324796972) (lf 12819292319) (lf 12819292319)) (node (lf 6510223393) (lf 1130533262801600592) (lf 6510223393) (lf 6510223393))) (node (node (lf 15944596496389) (lf 3277145) (lf 1153012775078117412) (lf 15944596496389)) (node (lf 34637770711055) (lf 109963242962996) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436416069) (lf 1130485978969063432) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 8707601867903835865096) (lf 16040911047) (lf 16040911047))) (node (node (lf 6715326495144419672198) (lf 12080930868) (lf 9076734934150581715000) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 6715425574329711493144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7449665551) (lf 140754333843470) (lf 7449665551) (lf 7449665551)) (node (lf 1908945) (lf 9002758782482003574796) (lf 1908945) (lf 1908945)))) (node (node (node (lf 9463472261) (lf 17249050849) (lf 7305649324896429572116) (lf 9463472261)) (node (lf 35736342732825) (lf 963864884028997667) (lf 35736342732825) (lf 35736342732825)) (node (lf 2056381) (lf 7527172388865490616350) (lf 2056381) (lf 2056381)) (node (lf 6510157849) (lf 1071947981182058534) (lf 6510157849) (lf 6510157849))) (node (node (lf 24740957888523) (lf 3506479) (lf 140748494503968) (lf 24740957888523)) (node (lf 128104447402121) (lf 116558702215196) (lf 128104447402121) (lf 128104447402121)) (node (lf 581699) (lf 9297978767246163886132) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1130534364192292972) (lf 1876131) (lf 1876131))) (node (node (lf 117108525670547) (lf 3228003) (lf 9002902910864219226148) (lf 117108525670547)) (node (lf 11745468585) (lf 117660629778496) (lf 11745468585) (lf 11745468585)) (node (lf 128107132035269) (lf 1130533257969762312) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 7674728314962298044424) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825410071) (lf 14227767363) (lf 8707908145663846449220) (lf 3825410071)) (node (lf 93696104730989123407757334) (lf 7896125281440327368728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 1107970730417373204) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 9003056020057410568204) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 8560181044298291658772) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 918839888039215168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389140541) (lf 7822230227550390878248) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 1071957876786708536) (lf 1728715) (lf 1728715))) (node (node (lf 918820095354028164) (lf 3375425) (lf 1044942872669356064) (lf 918820095354028164)) (node (lf 11611234443) (lf 94569274638376) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 8265006136212335362102) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 9002641686692668473352) (lf 7852630117) (lf 7852630117))) (node (node (lf 7822230220957683957892) (lf 3375485) (lf 1153056755543883812) (lf 7822230220957683957892)) (node (lf 16308936883) (lf 138552827412566) (lf 16308936883) (lf 16308936883)) (node (lf 42336231399437) (lf 1130517865075179532) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 8781713103371979554824) (lf 15906676941) (lf 15906676941))) (node (node (lf 101165338640532) (lf 711652308504789016) (lf 8781695128555888640080) (lf 101165338640532)) (node (lf 9076653869361651826838) (lf 6641602571436743295004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 1130538756467507222) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 891790796242812942) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 155659) (lf 7986913337) (lf 8781478919489890746382) (lf 155659)) (node (lf 85837127663781805736280076) (lf 900827138327379996) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362543145) (lf 8264898036627138740254) (lf 4362543145) (lf 4362543145)) (node (lf 65426780905495) (lf 828752501791981604) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 9740205152082650513412) (lf 3391773) (lf 9076536757075279380502) (lf 9740205152082650513412)) (node (lf 100617059360903) (lf 963886874261880899) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 7822230229749414133804) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 1130531063107223622) (lf 15101304989) (lf 15101304989))) (node (node (lf 5570207763) (lf 3490125) (lf 1108015258624950304) (lf 5570207763)) (node (lf 95119232770189) (lf 138550008840236) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 9298167929425630068808) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 828737101985218568) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615985504407) (lf 10940039198) (lf 8707746009480191049784) (lf 100615985504407)) (node (lf 103916265447589) (lf 8264898033328603856920) (lf 103916265447589) (lf 103916265447589)) (node (lf 121509793800333) (lf 1130512367651176462) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927441) (lf 140746883858444) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 7158066364012550996100) (lf 141304224719085) (lf 1153052356020912142) (lf 7158066364012550996100)) (node (lf 122606218043535) (lf 954852741804097566) (lf 122606218043535) (lf 122606218043535)) (node (lf 864792845361676440) (lf 9297969747952281223198) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5839167513) (lf 828753601303609382) (lf 5839167513) (lf 5839167513))) (node (node (lf 900812294652502148) (lf 3309863) (lf 9076861016248450646038) (lf 900812294652502148)) (node (lf 57727112224777) (lf 117657945423896) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806208975238779568160) (lf 7822284274044454305838) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564942032) (lf 1130538760359821392) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 29139004465157) (lf 3473755) (lf 8707691955289546227748) (lf 29139004465157)) (node (lf 11142328842320922066958) (lf 123157382692916) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 4899512329) (lf 1130494775062216712) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 7305658325498614562824) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026205551489900678) (lf 12886237248) (lf 1153049060304551992) (lf 7896026205551489900678)) (node (lf 31339772796967) (lf 7527091320773662916632) (lf 31339772796967) (lf 31339772796967)) (node (lf 1504262754050555918) (lf 1130494775867523092) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7852679251) (lf 8560117989505461846028) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 10000375941) (lf 141304157438144) (lf 8560036929110215540756) (lf 10000375941)) (node (lf 303139) (lf 954862087988478004) (lf 303139) (lf 303139)) (node (lf 2056383) (lf 9298059819944828796958) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 1130538757541249062) (lf 761931) (lf 761931))) (node (node (lf 42334217805837) (lf 3375413) (lf 1044926379994693664) (lf 42334217805837)) (node (lf 101716168319113) (lf 92369580261406) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 9298023803242437673012) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1130538762238869612) (lf 1892515) (lf 1892515))) (node (node (lf 117108525703317) (lf 3211625) (lf 8781587017975575740452) (lf 117108525703317)) (node (lf 1433769) (lf 116561655005256) (lf 1433769) (lf 1433769)) (node (lf 1044949476249747652) (lf 1130537656016338952) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 1153029265873731592) (lf 1941613) (lf 1941613))) (node (node (lf 1677893641) (lf 14362001475) (lf 9076861041537218084932) (lf 1677893641)) (node (lf 105015777091735) (lf 9298113859841822457880) (lf 105015777091735) (lf 105015777091735)) (node (lf 16309199059) (lf 747682760361295894) (lf 16309199059) (lf 16309199059)) (node (lf 68727329300533) (lf 9076861010750892507148) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 4765048839) (lf 3293449) (lf 9003074038853966594068) (lf 4765048839)) (node (lf 99517145063557) (lf 1135012667535679552) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094009373) (lf 7896026211044618059816) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 140754334187576) (lf 1663131) (lf 1663131))) (node (node (lf 1171471) (lf 3522881) (lf 936857579513495584) (lf 1171471)) (node (lf 15771984011) (lf 105564391079976) (lf 15771984011) (lf 15771984011)) (node (lf 117111747289221) (lf 8265042170506912530496) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 8781289765007005958152) (lf 7852564517) (lf 7852564517))) (node (node (lf 30238650343447) (lf 3473789) (lf 9076626837863919976486) (lf 30238650343447)) (node (lf 1482805) (lf 7084252369413516525592) (lf 1482805) (lf 1482805)) (node (lf 59928551661581) (lf 1130533258238197772) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 1153055654153191432) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 819738699561877528) (lf 9003074071839315427408) (lf 1269787)) (node (lf 31339772813353) (lf 9297942725255005323292) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007206597) (lf 137999849668640) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896983) (lf 1107963581577822222) (lf 7986896983) (lf 7986896983))))) (node (node (node (node (lf 1204357) (lf 958569) (lf 8560172033800502018062) (lf 1204357)) (node (lf 846763051944411276) (lf 954848888547205148) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101717107974313) (lf 7379472335485979164702) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164759) (lf 1130512369127571492) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 92919001325703) (lf 3522845) (lf 1153012774138593302) (lf 92919001325703)) (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 516151) (lf 7527136367765052981292) (lf 516151) (lf 516151)) (node (lf 16980353229) (lf 1130534361642156102) (lf 16980353229) (lf 16980353229))) (node (node (lf 12013707411) (lf 3457359) (lf 140753863868448) (lf 12013707411)) (node (lf 15906218149) (lf 109962840309806) (lf 15906218149) (lf 15906218149)) (node (lf 57729259987013) (lf 9298167936022699835476) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 1071931485487104008) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782161559) (lf 13087604776) (lf 8560181064089500958776) (lf 118209782161559)) (node (lf 134702591025317) (lf 7084324427007554584600) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707800064226900869260) (lf 1130531059349127182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248919785) (lf 7674584201973245181964) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 2483101701) (lf 9445872513900345000124) (lf 7231799298206673846292) (lf 2483101701)) (node (lf 999903581552459918) (lf 963857187447791646) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516147) (lf 7896026205547059920926) (lf 516147) (lf 516147)) (node (lf 5839069209) (lf 891803996086911014) (lf 5839069209) (lf 5839069209))) (node (node (lf 5033287691) (lf 3391789) (lf 747687700647411744) (lf 5033287691)) (node (lf 101716168335525) (lf 92369446043676) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047669792) (lf 8265042160611307880494) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 140752589668560) (lf 1071984265065775208) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 7305793448880598712356) (lf 83418980732527781374738436)) (node (lf 11745452175) (lf 112162400469046) (lf 11745452175) (lf 11745452175)) (node (lf 57729796874249) (lf 1130511267736879112) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 9002758780282980319240) (lf 7047028777) (lf 7047028777))) (node (node (lf 13745439023113) (lf 13423108168) (lf 1153055657374416952) (lf 13745439023113)) (node (lf 65424767508503) (lf 7822284261949826400280) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223433) (lf 1130517865612050452) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 1153022669072302092) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 8707691946493453205524) (lf 13221666949)) (node (lf 1351843) (lf 963877534721294388) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 9298113863140357341214) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 891813891691561016) (lf 1810643) (lf 1810643))) (node (node (lf 95118293049483) (lf 3359031) (lf 891813885987192864) (lf 95118293049483)) (node (lf 15637881001) (lf 100066161770526) (lf 15637881001) (lf 15637881001)) (node (lf 46734412161093) (lf 8265042163909842763828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1130538762373087342) (lf 1990851) (lf 1990851))) (node (node (lf 99516339626117) (lf 3244397) (lf 8707908128071660404772) (lf 99516339626117)) (node (lf 1581225) (lf 116561923440716) (lf 1581225) (lf 1581225)) (node (lf 1044949476249747592) (lf 1130481581190922252) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13429788191944845590604) (lf 1153030365385375752) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3825475609) (lf 15033172035) (lf 8707800060372300988486) (lf 3825475609)) (node (lf 135802102669463) (lf 7084261378811794538524) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929188018558074372242) (lf 1130512368188047382) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 1153055654421626892) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13355786375) (lf 3244301) (lf 891795194289324054) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 963880282359513160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559197) (lf 7527172394363048755240) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 1044942876092203076) (lf 6510321741) (lf 6510321741))) (node (node (lf 9961448981879698046982) (lf 3227973) (lf 1107994367903711264) (lf 9961448981879698046982)) (node (lf 59926403964965) (lf 117659019165736) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670170696942895236) (lf 7896161332227578953792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 8707529810309797806088) (lf 15638241477) (lf 15638241477))) (node (node (lf 47832446984211) (lf 3383707) (lf 8560181054193896308774) (lf 47832446984211)) (node (lf 64325255864357) (lf 9297861658262689251352) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344827939109294114947084) (lf 140754333827084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 9002650696090946486284) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1286299) (lf 918823944382414872) (lf 8781713156148537688168) (lf 1286299)) (node (lf 35737953558553) (lf 7822239228152575868956) (lf 35737953558553) (lf 35737953558553)) (node (lf 990909030104334484) (lf 127553751547936) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 7231862345302922264590) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1204359) (lf 2072827) (lf 8560226076996030562318) (lf 1204359)) (node (lf 8117414155484147122316) (lf 1134992876326379548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107875993) (lf 7822203200455068467230) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108007568553951430) (lf 1044925283906158628) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 110511187370117) (lf 3490079) (lf 9076626829067826954262) (lf 110511187370117)) (node (lf 31338833174565) (lf 94568200896536) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575607) (lf 7896107278036934131756) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 140754334302278) (lf 15101321375) (lf 15101321375))) (node (node (lf 1220629) (lf 3293523) (lf 7674593222366639472676) (lf 1220629)) (node (lf 130303739076749) (lf 123156980039726) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 1130481580922486792) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 6789140484234552836104) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985488007) (lf 11677319203) (lf 8560226100085774745656) (lf 100615985488007)) (node (lf 134702322458773) (lf 7895981166252251250712) (lf 134702322458773) (lf 134702322458773)) (node (lf 7449747527) (lf 1130534357884059662) (lf 7449747527) (lf 7449747527)) (node (lf 2105581) (lf 1153011673955860492) (lf 2105581) (lf 2105581)))) (node (node (node (lf 4630618117) (lf 210014640652350) (lf 1098959680723746836) (lf 4630618117)) (node (lf 53328528793629) (lf 918841537642201128) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564861) (lf 7527136360068471586846) (lf 1564861) (lf 1564861)) (node (lf 6510256153) (lf 1044926383417786406) (lf 6510256153) (lf 6510256153))) (node (node (lf 11476787339) (lf 3522861) (lf 936838887815544864) (lf 11476787339)) (node (lf 11342766217) (lf 100066027552796) (lf 11342766217) (lf 11342766217)) (node (lf 12953559225) (lf 9298113871936450363438) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 1108013062084804712) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657363) (lf 3514795) (lf 7674737337554715590692) (lf 86321931657363)) (node (lf 12819226767) (lf 138550679928886) (lf 12819226767) (lf 12819226767)) (node (lf 110514274869385) (lf 1130517864806744072) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638012073) (lf 8560117987306438590472) (lf 15638012073) (lf 15638012073))) (node (node (lf 31338296188951) (lf 13691543628) (lf 1153030369411907652) (lf 31338296188951)) (node (lf 65424633159703) (lf 7822320290746845429784) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 1130533258775068692) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 1153030365653811212) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543577607) (lf 3326211) (lf 8560172037099036901396) (lf 1543577607)) (node (lf 1351717) (lf 954863187500105782) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 6715425583125804515368) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 1044936279022436408) (lf 1827027) (lf 1827027))) (node (node (lf 112710479093893) (lf 3391803) (lf 1107986671322202144) (lf 112710479093893)) (node (lf 1400875) (lf 116558836432926) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 9298167918430513791028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1130538762775740532) (lf 7315726437) (lf 7315726437))) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 9076861023945032040484) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 117661971955796) (lf 3557187603) (lf 3557187603)) (node (lf 13758980235) (lf 1130504670935449612) (lf 13758980235) (lf 13758980235)) (node (lf 15906726061) (lf 8707908112678497615880) (lf 15906726061) (lf 15906726061))) (node (node (lf 101715094462601) (lf 16913031292) (lf 1153049061244076102) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 6641584557038233780252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820741) (lf 1071941933532561430) (lf 6241820741) (lf 6241820741)) (node (lf 134705544077493) (lf 6051207674188580175886) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 1098960780235374614) (lf 11208417415)) (node (lf 30239724216359) (lf 954875276826345507) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 9298059825442386935848) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1130534361507938372) (lf 8389369941) (lf 8389369941))) (node (node (lf 86871016292486) (lf 3162439) (lf 1098992666072973344) (lf 86871016292486)) (node (lf 11068316684945203691532) (lf 98967589650476) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 98531217821732469624815622) (lf 7822338331533634011208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 7231799291609604079624) (lf 15906676901) (lf 15906676901))) (node (node (lf 84023517438318590189256710) (lf 3506559) (lf 9003056034351061729318) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 7379409281792660979736) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130305886871749) (lf 738675560569667598) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 9002677717688710758412) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286173) (lf 963859940656201752) (lf 9076897090125446414440) (lf 1286173)) (node (lf 3825655833) (lf 7822320292945868685340) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269653250196) (lf 138004682096672) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135805928259798) (lf 8781388847497343172622) (lf 135805928259798) (lf 135805928259798)))))) (node (node (node (node (node (lf 155653) (lf 1112522164304265398) (lf 7305739393590442262542) (lf 155653)) (node (lf 51129505521677) (lf 810737553593761820) (lf 9076897092324469669996) (lf 51129505521677)) (node (lf 3825639465) (lf 7379454321087469649950) (lf 3825639465) (lf 3825639465)) (node (lf 5839052823) (lf 17181925408) (lf 5839052823) (lf 5839052823))) (node (node (lf 40134925950981) (lf 3211543) (lf 7305649325995941199894) (lf 40134925950981)) (node (lf 88859811120682653817520134) (lf 1135019264605519939) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 7084360466799689891884) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 140754334285892) (lf 15101305045) (lf 15101305045))) (node (node (lf 1204243) (lf 3375437) (lf 1108013059601661984) (lf 1204243)) (node (lf 11068532865973856010252) (lf 116559775957036) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 963880284776317062) (lf 9298113886230101524552) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 9076473698983914684424) (lf 1892455) (lf 1892455))) (node (node (lf 100615582834835) (lf 10940022812) (lf 7305793459875714990136) (lf 100615582834835)) (node (lf 134702591025331) (lf 6715371531134182948888) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912724033677) (lf 882790748645785614) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960209) (lf 828739301008474124) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 1597579) (lf 1711436585662906428) (lf 9076842997451894620174) (lf 1597579)) (node (lf 10551816850933027127310) (lf 900806791725080606) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 864792845495992488) (lf 7527082316872943042590) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798001593970114710) (lf 1130537657895387172) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 900812293645844612) (lf 3162407) (lf 8560226081394077073430) (lf 900812293645844612)) (node (lf 57727112241161) (lf 109961363914776) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819226783) (lf 9298113870836938735660) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401323032608) (lf 1071971070926241872) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 29139004497941) (lf 3359067) (lf 7305739405685070168100) (lf 29139004497941)) (node (lf 61026049777679) (lf 112162266251316) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874309) (lf 738675560167014408) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 9002749773083725561864) (lf 16040911015) (lf 16040911015))) (node (node (lf 7895918115861830975622) (lf 12215148598) (lf 8707908139066776682552) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 7084360455804573614104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1504262754050588742) (lf 738675560972320788) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 2105553) (lf 9076545758776975998988) (lf 2105553) (lf 2105553)))) (node (node (node (lf 10000343173) (lf 17249050817) (lf 7674584206371291693076) (lf 10000343173)) (node (lf 53328528777241) (lf 963864889196724268) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564851) (lf 7822320294045380313118) (lf 1564851) (lf 1564851)) (node (lf 794649) (lf 1130534359494672422) (lf 794649) (lf 794649))) (node (node (lf 42333143932939) (lf 3522863) (lf 828753594659684384) (lf 42333143932939)) (node (lf 12416524453) (lf 117658213859356) (lf 12416524453) (lf 12416524453)) (node (lf 614467) (lf 7527136372163099492404) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1099008061853302892) (lf 1925351) (lf 1925351))) (node (node (lf 117110136283283) (lf 3309923) (lf 9076689887159191650340) (lf 117110136283283)) (node (lf 12953444525) (lf 123158187999296) (lf 12953444525) (lf 12953444525)) (node (lf 114912455598217) (lf 1071941932593037320) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 8560172030501967134728) (lf 15906726059) (lf 15906726059))) (node (node (lf 18143619751945) (lf 14228676692) (lf 9003056050843736145988) (lf 18143619751945)) (node (lf 101717107957927) (lf 9298077831044803428376) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 140747891441684) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 9076842996352382992396) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 8560226080294565445652) (lf 4764852231)) (node (lf 88255274414891845003001860) (lf 918839882200670272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 8264952085320225423400) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1130534360702631992) (lf 2056403) (lf 2056403))) (node (node (lf 918828891447050372) (lf 3408193) (lf 1098986069003108384) (lf 918828891447050372)) (node (lf 15772000427) (lf 95668786282536) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 7822320307239519846454) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 9076428662987640897544) (lf 7315693637) (lf 7315693637))) (node (node (lf 7822230220957885309060) (lf 3391869) (lf 7305739406784581795878) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 138553498501216) (lf 12282388627) (lf 12282388627)) (node (lf 59928820162629) (lf 1044920335097200652) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 9003074032256896827400) (lf 15906676909) (lf 15906676909))) (node (node (lf 828746454143238280) (lf 783709902542848024) (lf 9003056057440805912656) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 9297933718055750565916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726246480931749908) (lf 140754333909014) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135041811574325428) (lf 936826793187606542) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 77978150488493595035746308) (lf 974953) (lf 9002839848374808018958) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 918820090991370268) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543129) (lf 9297915704756752678942) (lf 4362543129) (lf 4362543129)) (node (lf 12618104419007622332438) (lf 1130504672546062372) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 79791760605869319544422404) (lf 3440925) (lf 6789149499130388987926) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 1135023665269669972) (lf 127005875364007) (lf 127005875364007)) (node (lf 532543) (lf 8264952087519248678956) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 1062958374113345606) (lf 14832804045) (lf 14832804045))) (node (node (lf 3422740499) (lf 3539277) (lf 1108016358136594464) (lf 3422740499)) (node (lf 130303739125901) (lf 98967723868206) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 8265096220299510841420) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 891787497707929608) (lf 7986864231) (lf 7986864231))) (node (node (lf 118208171548823) (lf 10603749406) (lf 9002893914660080746552) (lf 118208171548823)) (node (lf 103916265447573) (lf 6420241640352802766872) (lf 103916265447573) (lf 103916265447573)) (node (lf 130305886822541) (lf 936833944174329870) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958121) (lf 6789140486433576091660) (lf 1958121) (lf 1958121)))) (node (node (node (lf 1089541) (lf 141304224719037) (lf 9076897040647423164430) (lf 1089541)) (node (lf 855771350710796430) (lf 954849988058832926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516157) (lf 7084369466302363254814) (lf 516157) (lf 516157)) (node (lf 794711) (lf 1130504672680280102) (lf 794711) (lf 794711))) (node (node (lf 1138699) (lf 3326247) (lf 9076897045045469675542) (lf 1138699)) (node (lf 57728185999369) (lf 123155503644696) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047702584) (lf 7896071250339426730030) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958095056) (lf 140754334384208) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 46731190509573) (lf 3490139) (lf 9002839860469435924516) (lf 46731190509573)) (node (lf 11142328850567594852366) (lf 138550545711156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729259970569) (lf 828747552714588168) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 7674593206973476683784) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7896026205551422750854) (lf 12885450816) (lf 9003074058645175894072) (lf 7896026205551422750854)) (node (lf 34638441930791) (lf 7896026202248525037592) (lf 34638441930791) (lf 34638441930791)) (node (lf 1712209) (lf 828747553519894548) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 8707691942095406694412) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 7231952420594004721684) (lf 11074117765)) (node (lf 319523) (lf 954862082686738484) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 7822338308443889827870) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 140754334040102) (lf 761883) (lf 761883))) (node (node (lf 9887797112474035109892) (lf 3391797) (lf 1107976775717404704) (lf 9887797112474035109892)) (node (lf 128105521160357) (lf 94568603549726) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663171) (lf 7527172400960118521908) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 140754334613612) (lf 1990891) (lf 1990891))) (node (node (lf 99516071190661) (lf 3309929) (lf 9002947946860493013028) (lf 99516071190661)) (node (lf 1581231) (lf 117661166649416) (lf 1581231) (lf 1581231)) (node (lf 936859236700815496) (lf 1107970729612066824) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792478765) (lf 7674737322161552801800) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3825410069) (lf 14362894422) (lf 1153051260133146692) (lf 3825410069)) (node (lf 135802505339063) (lf 9298122867041077215256) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 1153051256375050252) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 9076861015148939018260) (lf 9597689991)) (node (lf 99517413499013) (lf 918844280247222307) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107757) (lf 7527136365566029725736) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 891820488761327684) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 25840603750411) (lf 3547567) (lf 1044943972181000224) (lf 25840603750411)) (node (lf 8633859947400709554314) (lf 109962437656616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172896167502018) (lf 9298059838636526469184) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 5534689829625983565832) (lf 6778560549) (lf 6778560549))) (node (node (lf 47830836387863) (lf 3506557) (lf 1153022670817132582) (lf 47830836387863)) (node (lf 29140480991253) (lf 7379400274593406222360) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939109294114947140) (lf 1130537656284774412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 6051171644292049518604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 237595) (lf 864780748853870616) (lf 9076861048134287851600) (lf 237595)) (node (lf 31339772813337) (lf 7379508363183486566428) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510330671253) (lf 101165472088096) (lf 121510330671253) (lf 121510330671253)) (node (lf 974951) (lf 140747018076174) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1335429) (lf 7852597305) (lf 8781532962685419290638) (lf 1335429)) (node (lf 990878240020267148) (lf 963856087935901724) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107974297) (lf 8264916051025648255006) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068487) (lf 936838887815544859) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 110511187370119) (lf 3359007) (lf 7305739397988488773654) (lf 110511187370119)) (node (lf 8486322021408760414342) (lf 85772107743256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228243487) (lf 7822284272944942678060) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1130537660177088582) (lf 14832738461) (lf 14832738461))) (node (node (lf 14161191059) (lf 3539279) (lf 140753998102560) (lf 14161191059)) (node (lf 12684992653) (lf 112161863598126) (lf 12684992653) (lf 12684992653)) (node (lf 40136939708425) (lf 698134917183275016) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1107960283042938888) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985488019) (lf 11543085091) (lf 8781541992974418231352) (lf 100615985488019)) (node (lf 134702591025301) (lf 7379472332187444281368) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854109071898132620) (lf 1062934733740933134) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709713) (lf 8560027917512914272268) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 4630585349) (lf 9445872513899808129212) (lf 828743699054985236) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 1134996726899245086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516139) (lf 8264961087021922041886) (lf 516139) (lf 516139)) (node (lf 712729) (lf 1130512369261789222) (lf 712729) (lf 712729))) (node (node (lf 9597722763) (lf 3440941) (lf 828752495148040224) (lf 9597722763)) (node (lf 92919941079177) (lf 94568469331996) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187618913452064) (lf 9298059828740921819182) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 140752589652176) (lf 1130534363923857512) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 83418980840616371656237074) (lf 3408225) (lf 7674728330355460833316) (lf 83418980840616371656237074)) (node (lf 12819226791) (lf 116560447045686) (lf 12819226791) (lf 12819226791)) (node (lf 7047028745) (lf 891797947497889800) (lf 7047028745) (lf 7047028745)) (node (lf 13282128667113555558440) (lf 1153012773199069192) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 31337759301653) (lf 13422362691) (lf 1153056756886061112) (lf 31337759301653)) (node (lf 30239992635415) (lf 7896071238244798824472) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750395977) (lf 1044920335634071572) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 8560172032700990390284) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221798021) (lf 3260675) (lf 9002839851673342902292) (lf 13221798021)) (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 6641602578033813061672) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 1130512370469748792) (lf 1810635) (lf 1810635))) (node (node (lf 112710479093899) (lf 3408183) (lf 936849882931986464) (lf 112710479093899)) (node (lf 15637749897) (lf 105563719991326) (lf 15637749897) (lf 15637749897)) (node (lf 97926681115943860034904130) (lf 9298059832039456702516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 140753461534830) (lf 1990819) (lf 1990819))) (node (node (lf 117108525670533) (lf 3309933) (lf 8781695104366632828964) (lf 117108525670533)) (node (lf 105564794618024) (lf 117661435084876) (lf 105564794618024) (lf 105564794618024)) (node (lf 1044949476249731208) (lf 1130484879725854732) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429720636300764741676) (lf 8560226073697495678984) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3825410057) (lf 15033983072) (lf 1153035867104346182) (lf 3825410057)) (node (lf 135801968418983) (lf 7379409283991684235292) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 1044920335768289302) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 1153056753933271052) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10134610055) (lf 3162383) (lf 936831191234117654) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 963880277192015939) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980123837) (lf 7822320299542938452008) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 1130531062973005892) (lf 8389402717) (lf 8389402717))) (node (node (lf 96217938911371) (lf 3260741) (lf 140750776483872) (lf 96217938911371)) (node (lf 59926403964941) (lf 123156577386536) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670172895966150788) (lf 8265096213702441074752) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 675614713043927048) (lf 15638241445) (lf 15638241445))) (node (node (lf 30238650327047) (lf 3408255) (lf 8560226090190170095654) (lf 30238650327047)) (node (lf 64325255864341) (lf 6420178589958019465240) (lf 64325255864341) (lf 64325255864341)) (node (lf 100344827939109294114897932) (lf 698139315632504846) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 9076437672385918910476) (lf 1957999) (lf 1957999))) (node (node (lf 1302683) (lf 918817891968114712) (lf 9003074085033454960744) (lf 1302683)) (node (lf 4362543159) (lf 9297978754052024352796) (lf 4362543159) (lf 4362543159)) (node (lf 1098999269653364884) (lf 138004279394336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986667575) (lf 7305649321597894688782) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1335431) (lf 2056435) (lf 8781587005880947834894) (lf 1335431)) (node (lf 1302559) (lf 774706001822973982) (lf 1302559) (lf 1302559)) (node (lf 106115288703145) (lf 7895990176750040891422) (lf 106115288703145) (lf 106115288703145)) (node (lf 999917328870719638) (lf 1130531060825522212) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 110512261111941) (lf 3178789) (lf 7305793441184017317910) (lf 110512261111941)) (node (lf 22542605918217) (lf 95667712540696) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575599) (lf 8265042159511796252716) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 1044949473161969744) (lf 14967038111) (lf 14967038111))) (node (node (lf 15944596496403) (lf 3375445) (lf 8560036937906308562980) (lf 15944596496403)) (node (lf 8707709974640019669132) (lf 138550143057966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028807) (lf 698139315229851656) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 7305649318299359805448) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171532423) (lf 11678277678) (lf 8707800052675719594040) (lf 118208171532423)) (node (lf 6936804533563976614036) (lf 9297933715856727310360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436399631) (lf 1098963530759962638) (lf 5436399631) (lf 5436399631)) (node (lf 1941713) (lf 6789149493632830849036) (lf 1941713) (lf 1941713)))) (node (node (node (lf 2483200005) (lf 25636552766) (lf 1107966880112705556) (lf 2483200005)) (node (lf 35736342749209) (lf 954870334661230632) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548467) (lf 7822284265248361283614) (lf 1548467) (lf 1548467)) (node (lf 696393) (lf 1130531060959739942) (lf 696393) (lf 696393))) (node (node (lf 13624270987) (lf 3359023) (lf 1044925280483049504) (lf 13624270987)) (node (lf 15637749927) (lf 105563585773596) (lf 15637749927) (lf 15637749927)) (node (lf 17248559289) (lf 9298122879135705120814) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 1130538761970434152) (lf 1925349) (lf 1925349))) (node (node (lf 99516071190675) (lf 3539297) (lf 8560181053094384680996) (lf 99516071190675)) (node (lf 16040583343) (lf 109964048269376) (lf 16040583343) (lf 16040583343)) (node (lf 128107132035271) (lf 1044920334828765192) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 8707691939896383438856) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2214797335) (lf 13690830915) (lf 8560226106682844512324) (lf 2214797335)) (node (lf 93696104730989123407855654) (lf 7896107267041817853976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206733) (lf 1130534358286712852) (lf 15101206733) (lf 15101206733)) (node (lf 8389566579) (lf 8560226075896518934540) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 8707745989688981749780) (lf 2617319431)) (node (lf 29140078370853) (lf 963870386754863158) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 7084360464600666636328) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1130531062167699512) (lf 1827019) (lf 1827019))) (node (node (lf 112711552835717) (lf 3506491) (lf 140749836845088) (lf 112711552835717)) (node (lf 3154485291) (lf 117658348077086) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 7379562420672666271798) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 140754334679156) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 9003083054849314373668) (lf 7822122132367603810436)) (node (lf 92487031301390908245950482) (lf 123159530176596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15772246155) (lf 882790748511567884) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 9003056017858387312648) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 101715094446217) (lf 734172511369134104) (lf 9076861042636729712710) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 6715371533333206204444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852433477) (lf 1130534358420930582) (lf 7852433477) (lf 7852433477)) (node (lf 1135041812513980628) (lf 738668406630514702) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 1107967979624333334) (lf 13355901063)) (node (lf 30239321546759) (lf 954875284275494988) (lf 30239321546759) (lf 30239321546759)) (node (lf 12684992669) (lf 7822338313941447966760) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1098986071620747332) (lf 6241820701) (lf 6241820701))) (node (node (lf 95667109314694) (lf 3211591) (lf 1107999865461932064) (lf 95667109314694)) (node (lf 11068532865973856059428) (lf 100067101294636) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 127008023060679) (lf 8265060189303468556360) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 7305586267904576503816) (lf 16443547845) (lf 16443547845))) (node (node (lf 84023517546408279848181778) (lf 3539327) (lf 9076843010646034153510) (lf 84023517546408279848181778)) (node (lf 93091568025198314593337364) (lf 7822131139562495524888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 112713566560397) (lf 747682759824424974) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 9076464693983683182604) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888187405) (lf 963853888912908312) (lf 1153055660595642472) (lf 18143888187405)) (node (lf 35737953542185) (lf 8265042150715703230492) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 135247849324571) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 9002749776382260445198) (lf 135805928259766) (lf 135805928259766)))))) (node (node (node (node (node (lf 155655) (lf 7986913385) (lf 7674674275065304383502) (lf 155655)) (node (lf 85835946946058649289785356) (lf 864776894858919964) (lf 1153056760375722092) (lf 85835946946058649289785356)) (node (lf 3825639449) (lf 7527028273677414498334) (lf 3825639449) (lf 3825639449)) (node (lf 7986667543) (lf 747687708499165220) (lf 7986667543) (lf 7986667543))) (node (node (lf 9740061028098481635332) (lf 3277079) (lf 7674584207470803320854) (lf 9740061028098481635332)) (node (lf 88859811120685952352403462) (lf 963886874261880867) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592311) (lf 7379508371979579588652) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1130517868967493702) (lf 15101305037) (lf 15101305037))) (node (node (lf 1543675923) (lf 3391821) (lf 140753058463776) (lf 1543675923)) (node (lf 11611234469) (lf 117659287601196) (lf 11611234469) (lf 11611234469)) (node (lf 1035937878814244998) (lf 8265105225299742343240) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944167) (lf 738665108095631368) (lf 7449944167) (lf 7449944167))) (node (node (lf 118207768879251) (lf 10469531676) (lf 7674728341350577111096) (lf 118207768879251)) (node (lf 134702322573477) (lf 7084306412609045069848) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510062301325) (lf 1130511268139532302) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 1098955282677235724) (lf 1958125) (lf 1958125)))) (node (node (node (lf 1335443) (lf 1711436585126035516) (lf 9003074035555431710734) (lf 1335443)) (node (lf 10551816850382935736334) (lf 900827138461597726) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 864792845495992472) (lf 7822230222052832739358) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510272597) (lf 140748495478820) (lf 6510272597) (lf 6510272597))) (node (node (lf 7379454317793297612932) (lf 3211559) (lf 1153035863883120662) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 112160387203096) (lf 31338833158153) (lf 31338833158153)) (node (lf 864796144030826654) (lf 9298167914032467279916) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490641) (lf 1130534362313244752) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 46731190542357) (lf 3391835) (lf 7674674287159932289060) (lf 46731190542357)) (node (lf 11142112669538808283150) (lf 116560312827956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535120437257) (lf 1130493675550572552) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1153011673687425032) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551489900690) (lf 13087719478) (lf 9003056044246666379320) (lf 7896026205551489900690)) (node (lf 9002857885867424645268) (lf 7379508360984463310872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1504246260973486094) (lf 1130493676355878932) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1153052362330144976) (lf 7231952416195958210572) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 11074084997) (lf 141304224555201) (lf 8560027921910960783380) (lf 11074084997)) (node (lf 53330676293661) (lf 819754099167117364) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564843) (lf 7896107270340352737310) (lf 1564843) (lf 1564843)) (node (lf 598041) (lf 1098969578946330662) (lf 598041) (lf 598041))) (node (node (lf 42334217674763) (lf 3309875) (lf 891803990382395424) (lf 42334217674763)) (node (lf 11342749833) (lf 123155772080156) (lf 11342749833) (lf 11342749833)) (node (lf 680003) (lf 7822284277342989189172) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1130537662727225452) (lf 1990887) (lf 1990887))) (node (node (lf 86321931657349) (lf 3342691) (lf 8560226089090658467876) (lf 86321931657349)) (node (lf 1433773) (lf 138551351017536) (lf 1433773) (lf 1433773)) (node (lf 128106595131529) (lf 1130534357481406472) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 8707745983091911983112) (lf 16040943787) (lf 16040943787))) (node (node (lf 2214797333) (lf 14362001443) (lf 9076843027138708570180) (lf 2214797333)) (node (lf 135802102669491) (lf 7896161310237346398232) (lf 135802102669491) (lf 135802102669491)) (node (lf 102158438002440724053245970) (lf 140754333892628) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566517) (lf 1153049057351761932) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2617434119) (lf 3227913) (lf 8707908119275567382548) (lf 2617434119)) (node (lf 88255274414894044026257412) (lf 954868679756505152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074909) (lf 7084369471799921393704) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 1130537659237564472) (lf 1728667) (lf 1728667))) (node (node (lf 918828892453707914) (lf 3473729) (lf 1107993268392067104) (lf 918828892453707914)) (node (lf 11745452171) (lf 98967321215016) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 7896107283534492270646) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 639585916024897544) (lf 7315693605) (lf 7315693605))) (node (node (lf 1237015) (lf 3416479) (lf 8560118003799113007142) (lf 1237015)) (node (lf 16308953267) (lf 6420169582758764707864) (lf 16308953267) (lf 16308953267)) (node (lf 44535388872717) (lf 1130531059214909452) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 9076861008551869251592) (lf 16980484301) (lf 16980484301))) (node (node (lf 101165338640520) (lf 810737553325326360) (lf 9076843033735778336848) (lf 101165338640520)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 90170355646496) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 1044913185855111182) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1106053) (lf 7986815033) (lf 9076626824669780443150) (lf 1106053)) (node (lf 103914386137229) (lf 918841536836894748) (lf 103914386137229) (lf 103914386137229)) (node (lf 3825541145) (lf 6641602572536254922782) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 882795697320525860) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 9740205152083657170950) (lf 3473693) (lf 7305658333195195957270) (lf 9740205152083657170950)) (node (lf 6715398561535624495238) (lf 1135024764781297750) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 1130533262130511942) (lf 16980353237) (lf 16980353237))) (node (node (lf 82814444134824463330082835) (lf 3359055) (lf 140753461166112) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 100067235512366) (lf 12684992677) (lf 12684992677)) (node (lf 44535120453701) (lf 9298113888429124780108) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 936823494652723208) (lf 7449927751) (lf 7449927751))) (node (node (lf 100615582834823) (lf 13087522846) (lf 9076680890955053170744) (lf 100615582834823)) (node (lf 134702859493557) (lf 6641602569237720039448) (lf 134702859493557) (lf 134702859493557)) (node (lf 8707854109071898132676) (lf 1130517865209397262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105583) (lf 7231862344203410636812) (lf 2105583) (lf 2105583)))) (node (node (node (lf 872488965) (lf 9445872513900345131228) (lf 675621310113693716) (lf 872488965)) (node (lf 999886538786652302) (lf 963857187447529502) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499763) (lf 7379517371482252951582) (lf 499763) (lf 499763)) (node (lf 6510272537) (lf 882796796832153638) (lf 6510272537) (lf 6510272537))) (node (node (lf 1006739467) (lf 3457321) (lf 1153055655092715542) (lf 1006739467)) (node (lf 10920940896786378440740) (lf 138548666662936) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 11806208975238779568160) (lf 9298023799943902789678) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 140752589668572) (lf 1062977065811017832) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 46732801187861) (lf 3539291) (lf 9076626836764408348708) (lf 46732801187861)) (node (lf 11142328850567594819598) (lf 105565330604086) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7047094345) (lf 1130504670667014152) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 13087801408) (lf 9076861034940148318264) (lf 1253401)) (node (lf 31339772698647) (lf 7379562404179991855128) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448841) (lf 1130504671472320532) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 9002839847275296391180) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 7305739396888977145876) (lf 13221601413)) (node (lf 352291) (lf 963869287243235380) (lf 352291) (lf 352291)) (node (lf 1466523) (lf 9298077834343338311710) (lf 1466523) (lf 1466523)) (node (lf 1558296054108602394) (lf 882806692436803640) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 9887797121270128132100) (lf 3424565) (lf 140748628738080) (lf 9887797121270128132100)) (node (lf 128104447385737) (lf 95668115193886) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728707) (lf 7822320306140008218676) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1130537662861443182) (lf 1925315) (lf 1925315))) (node (node (lf 117108257235077) (lf 3342697) (lf 9076734923155465437220) (lf 117108257235077)) (node (lf 1417385) (lf 123158724870216) (lf 1417385) (lf 1417385)) (node (lf 8560226109437932765320) (lf 1130538755527983112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792429613) (lf 8560181037701221892104) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 31338296188937) (lf 15033172003) (lf 1153055658179723332) (lf 31338296188937)) (node (lf 101717107859607) (lf 6198817663272125448220) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 1130504671606538262) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576213) (lf 9003083041655174840332) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 10134560903) (lf 3178765) (lf 1153055654958497812) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 954873077803057219) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8389107741) (lf 7822284270745919422504) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 1130512371275055172) (lf 1810525) (lf 1810525))) (node (node (lf 25840603750407) (lf 3178821) (lf 1071965570347876384) (lf 25840603750407)) (node (lf 1417261) (lf 112161460944936) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 7822338327135587500096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 666607513789169672) (lf 15906709733) (lf 15906709733))) (node (node (lf 47832447000599) (lf 3539325) (lf 7305793449980110340134) (lf 47832447000599)) (node (lf 64324987412501) (lf 7526974227183351070744) (lf 64324987412501) (lf 64324987412501)) (node (lf 100344237589254090412032012) (lf 1107970729880502284) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 7231763265011608305676) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 253979) (lf 864774695835664408) (lf 1153051260938453072) (lf 253979)) (node (lf 3825655861) (lf 8264952078723155656732) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 138001057775648) (lf 134704470204565) (lf 134704470204565)) (node (lf 974935) (lf 6125057700878335901710) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1597573) (lf 958521) (lf 7674737325460087685134) (lf 1597573)) (node (lf 990895282651873428) (lf 963856087936163868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288719529) (lf 9297933719155262193694) (lf 106115288719529) (lf 106115288719529)) (node (lf 122609976533143) (lf 936838892849070116) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 110512261111943) (lf 3408159) (lf 8560117995003019984918) (lf 110512261111943)) (node (lf 8486322024707295297670) (lf 86871619387416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 516143) (lf 8265006130714777223212) (lf 516143) (lf 516143)) (node (lf 16980353181) (lf 1107994370387132486) (lf 16980353181) (lf 16980353181))) (node (node (lf 14161207443) (lf 3244369) (lf 6789149506826970382372) (lf 14161207443)) (node (lf 15906218125) (lf 116559910174766) (lf 15906218125) (lf 15906218125)) (node (lf 5436416071) (lf 1130480481410842632) (lf 5436416071) (lf 5436416071)) (node (lf 6912794663) (lf 140746615422984) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532435) (lf 11544059948) (lf 9002902921859335503928) (lf 118208171532435)) (node (lf 134702859460773) (lf 7527046284777389129752) (lf 134702859460773) (lf 134702859460773)) (node (lf 8707854107422429315212) (lf 1130533258372415502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941737) (lf 9002749775282748817420) (lf 1941737) (lf 1941737)))) (node (node (node (lf 1409392645) (lf 9335178535360133824700) (lf 882786895388737556) (lf 1409392645)) (node (lf 18144022470681) (lf 1134993975838007326) (lf 18144022470681) (lf 18144022470681)) (node (lf 417835) (lf 9297978755151535980574) (lf 417835) (lf 417835)) (node (lf 6510256201) (lf 936839992360697894) (lf 6510256201) (lf 6510256201))) (node (node (lf 11476770955) (lf 3457325) (lf 882795691481792544) (lf 11476770955)) (node (lf 128104447402149) (lf 95667980976156) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575609) (lf 9298077843139431333934) (lf 12953575609) (lf 12953575609)) (node (lf 843843) (lf 1099005862830047336) (lf 843843) (lf 843843))) (node (node (lf 83418980840614172431630340) (lf 3473761) (lf 8560172045895129923620) (lf 83418980840614172431630340)) (node (lf 11745419407) (lf 117659958689846) (lf 11745419407) (lf 11745419407)) (node (lf 114912455614661) (lf 1130512367248523272) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 7231952413996934955016) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677910037) (lf 13423370312) (lf 7674737355146901635140) (lf 1677910037)) (node (lf 65424633258007) (lf 8265006119719660945432) (lf 65424633258007) (lf 65424633258007)) (node (lf 1513262256791060552) (lf 1130531059751780372) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577880243) (lf 9002893890470824935436) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1105927) (lf 3293443) (lf 7305793440084505690132) (lf 1105927)) (node (lf 1400995) (lf 1135006070465912884) (lf 1400995) (lf 1400995)) (node (lf 2056347) (lf 7379472340983537303592) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 936849887965347896) (lf 2056413) (lf 2056413))) (node (node (lf 112711552835723) (lf 3424567) (lf 1044936275599491104) (lf 112711552835723)) (node (lf 128105521160329) (lf 109961766567966) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926090784102505085681668) (lf 7822338320538517733428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 140754334629998) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136348821) (lf 3285391) (lf 9003056033251550101540) (lf 117110136348821)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 630859) (lf 747682759690207244) (lf 630859) (lf 630859)) (node (lf 16980484331) (lf 8707800026287440527368) (lf 16980484331) (lf 16980484331))) (node (node (lf 84122774184073) (lf 16912769148) (lf 8707908146763358076998) (lf 84122774184073)) (node (lf 135802505322663) (lf 7822131141761518780444) (lf 135802505322663) (lf 135802505322663)) (node (lf 5704933445) (lf 1130531059885998102) (lf 5704933445) (lf 5704933445)) (node (lf 139104664461493) (lf 6051198666989325418510) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11208351879) (lf 3490067) (lf 1044917583901622294) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 1135017065582231619) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 7896107275837910876200) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 1062957274601717828) (lf 6510321693) (lf 6510321693))) (node (node (lf 96217938911367) (lf 3293509) (lf 1044949469739221024) (lf 96217938911367)) (node (lf 59927477723173) (lf 138549740404776) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 9298113881832055013440) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 6124994647185017716744) (lf 16443613413) (lf 16443613413))) (node (node (lf 47832447049751) (lf 3441023) (lf 1153035864956862502) (lf 47832447049751)) (node (lf 64324987297813) (lf 6641539518842936737816) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724082885) (lf 698140415144149006) (lf 114912724082885) (lf 114912724082885)) (node (lf 909415) (lf 6124985642184786214924) (lf 909415) (lf 909415))) (node (node (lf 1269907) (lf 954852741401444376) (lf 9076861061328427384936) (lf 1269907)) (node (lf 31339772715033) (lf 7527136358968959959068) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098995421161226388) (lf 129752774836256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805995245751) (lf 7674584203072756809742) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1597575) (lf 2056427) (lf 8707908115977032499214) (lf 1597575)) (node (lf 18144022421519) (lf 810737553727979550) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115288703129) (lf 9297942726354516951070) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553951382) (lf 1062939682415673380) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 110512261243017) (lf 3195173) (lf 8560172038198548529174) (lf 110512261243017)) (node (lf 57727112241189) (lf 98966247473176) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575583) (lf 9298059827641410191404) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1130531063778312272) (lf 1843297) (lf 1843297))) (node (node (lf 29139004465171) (lf 3424599) (lf 8707610890496253411364) (lf 29139004465171)) (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (node (lf 4899528713) (lf 1130484879457419272) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 7674584199774221926408) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782210711) (lf 11677491246) (lf 8781587028970692018232) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 7084333434206809341976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7449747471) (lf 1130537656418992142) (lf 7449747471) (lf 7449747471)) (node (lf 17248886993) (lf 7231871351402665394188) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 4630683653) (lf 25636487230) (lf 140747420729364) (lf 4630683653)) (node (lf 53328528793625) (lf 963862690173468712) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548459) (lf 8265006123018195828766) (lf 1548459) (lf 1548459)) (node (lf 696345) (lf 1062940781927301158) (lf 696345) (lf 696345))) (node (node (lf 7453250302387237781643) (lf 3408175) (lf 1098968476816801824) (lf 7453250302387237781643)) (node (lf 101716168335497) (lf 109961632350236) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151800) (lf 7084369478396991160372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 140754334580840) (lf 1990885) (lf 1990885))) (node (node (lf 117108257235091) (lf 3162467) (lf 8707755005684329529380) (lf 117108257235091)) (node (lf 16040452239) (lf 112163071557696) (lf 16040452239) (lf 16040452239)) (node (lf 114912455614601) (lf 1130531058946473992) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 1153022668803866632) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759301641) (lf 13691805772) (lf 8707800059272789360708) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 9298059816646293913624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 1098963531162615828) (lf 15101206729) (lf 15101206729)) (node (lf 7852679253) (lf 9002947933666353479692) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 9002893894868871446548) (lf 4764803079)) (node (lf 55528357437477) (lf 963870381587324982) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362575917) (lf 7379508369780556333096) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 1062950677531951160) (lf 2056415) (lf 2056415))) (node (node (lf 112711552966797) (lf 3522875) (lf 891820483057057824) (lf 112711552966797)) (node (lf 7181017131) (lf 123155906297886) (lf 7181017131) (lf 7181017131)) (node (lf 117111747322053) (lf 7527136373262611120182) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 140754334695542) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 9076870031144286797860) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 138552693194836) (lf 12282405043) (lf 12282405043)) (node (lf 1053954476615417994) (lf 1130511268005314572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 9076842994153359736840) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 828746454143238280) (lf 702645109250031640) (lf 9076897071433748742214) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 7527028272577902870556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704818709) (lf 1130537656955863062) (lf 5704818709) (lf 5704818709)) (node (lf 1135041812513980596) (lf 747675606019473422) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 140747554947094) (lf 13356032135)) (node (lf 56628540153895) (lf 963882481382768716) (lf 56628540153895) (lf 56628540153895)) (node (lf 16980091053) (lf 7896125290236420390952) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1130537660042870852) (lf 8389369933) (lf 8389369933))) (node (node (lf 95668115988618) (lf 3260743) (lf 140751447654432) (lf 95668115988618)) (node (lf 11068532857727317475340) (lf 105564659515436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118210990497927) (lf 9298077857433082495048) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 8559964864919107715080) (lf 16443547813) (lf 16443547813))) (node (node (lf 84023517546404981246148614) (lf 10939990040) (lf 1153049059096592422) (lf 84023517546404981246148614)) (node (lf 93091568025198314593222676) (lf 9297870665461944008728) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130305886871693) (lf 1130494775464869902) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 1153002877862707212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 33537319477269) (lf 1134996726496591896) (lf 1153056760107286632) (lf 33537319477269)) (node (lf 35737953542169) (lf 9298059818845317169180) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839151175) (lf 135250333057056) (lf 5839151175) (lf 5839151175)) (node (lf 135805928128694) (lf 9076536752677232869390) (lf 135805928128694) (lf 135805928128694)))))) (node (node (node (node (node (lf 548871) (lf 974965) (lf 8560117990604973473806) (lf 548871)) (node (lf 85837127663781805736280084) (lf 900805692213452828) (lf 1153056760912593012) (lf 85837127663781805736280084)) (node (lf 35737953443865) (lf 7822176178857304195102) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426781003799) (lf 1130494776941264932) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 9740205143286557491204) (lf 3375389) (lf 8560027923010472411158) (lf 9740205143286557491204)) (node (lf 100617059377319) (lf 963886879429279828) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592303) (lf 7527082324569524437036) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 1044943975603830854) (lf 16980386013) (lf 16980386013))) (node (node (lf 3422724115) (lf 3457357) (lf 1099008059235991584) (lf 3422724115)) (node (lf 11611234445) (lf 123156845821996) (lf 11611234445) (lf 11611234445)) (node (lf 8486466154191170060422) (lf 9298122893429356281928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 747672307484590088) (lf 7047274567) (lf 7047274567))) (node (node (lf 87421443301511) (lf 13087506460) (lf 8560172056890246201400) (lf 87421443301511)) (node (lf 134702322573461) (lf 7379454317788934766616) (lf 134702322573461) (lf 134702322573461)) (node (lf 130306960629957) (lf 891797947900542990) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248936169) (lf 1107962482066194444) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 1597587) (lf 14020088509751603462204) (lf 9076861011850404134926) (lf 1597587)) (node (lf 105014031999119) (lf 918821190502998046) (lf 105014031999119) (lf 105014031999119)) (node (lf 864792845495894168) (lf 8264952079822667284510) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 712789) (lf 140754334023716) (lf 712789) (lf 712789))) (node (node (lf 900812294652502150) (lf 3260711) (lf 8707908120375079010326) (lf 900812294652502150)) (node (lf 57728185999397) (lf 116558433779736) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581121) (lf 7896026214343152943150) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 1130537660848177232) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 46732801155093) (lf 3440987) (lf 8560118002699601379364) (lf 46732801155093)) (node (lf 11142328850567594852390) (lf 117659824472116) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7047028805) (lf 747682759421771784) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 6789149491433807593480) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026202252887867526) (lf 12885426211) (lf 9076843020541638803512) (lf 7896026202252887867526)) (node (lf 1499191) (lf 7084369463003828371480) (lf 1499191) (lf 1499191)) (node (lf 1504262754050588686) (lf 747682760227078164) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986913395) (lf 7674674273965792755724) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221568645) (lf 17248821441) (lf 7231871355800711905300) (lf 13221568645)) (node (lf 53330676293657) (lf 864790095440904244) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564827) (lf 8265042151815214858270) (lf 1564827) (lf 1564827)) (node (lf 12691792315561036808216) (lf 1130537658029604902) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 42333143932933) (lf 3326259) (lf 936839987327189024) (lf 42333143932933)) (node (lf 15637749925) (lf 138548935098396) (lf 15637749925) (lf 15637749925)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1108015261108060268) (lf 1892547) (lf 1892547))) (node (node (lf 99516339658901) (lf 3178857) (lf 8707800041680603316260) (lf 99516339658901)) (node (lf 12953444521) (lf 112163608428616) (lf 12953444521) (lf 12953444521)) (node (lf 128107132035209) (lf 1098963530357309448) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 9076680864566774104072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759285257) (lf 14362632278) (lf 1153049061109858372) (lf 31337759285257)) (node (lf 105015777091751) (lf 8265096191712208519192) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430150867) (lf 738675561106538518) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 9003074034455920082956) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4764917767) (lf 3260681) (lf 9076843000750429503508) (lf 4764917767)) (node (lf 99517413531813) (lf 963875879145463872) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107765) (lf 7379517376979811090472) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1130538758749208632) (lf 2056395) (lf 2056395))) (node (node (lf 918828892453707908) (lf 3506497) (lf 140750642249760) (lf 918828892453707908)) (node (lf 15772016811) (lf 100066832859176) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 8265042165009354391606) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 8707502788712033533960) (lf 7852564549) (lf 7852564549))) (node (node (lf 17044108140563) (lf 3441021) (lf 8707691956389057855526) (lf 17044108140563)) (node (lf 8929043885775664726162) (lf 6641530511643681980440) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928820162573) (lf 1062934733606715404) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484269) (lf 1153051256106614792) (lf 16980484269) (lf 16980484269))) (node (node (lf 101165338624136) (lf 819744752580083736) (lf 1153049061915164752) (lf 101165338624136)) (node (lf 35737953558581) (lf 7895990175650529263644) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112149942421) (lf 91269867290656) (lf 117112149942421) (lf 117112149942421)) (node (lf 974963) (lf 1071934784021987342) (lf 974963) (lf 974963))))) (node (node (node (node (lf 1138821) (lf 974905) (lf 7305793436785970806798) (lf 1138821)) (node (lf 121506572181645) (lf 954852741669879836) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719541) (lf 7084324430306089467934) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 891802896575283236) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 9740205152083657170948) (lf 3490077) (lf 8560036930209727168534) (lf 9740205152083657170948)) (node (lf 8486322024707362447522) (lf 1135024762163740739) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4228309023) (lf 9297978762848117375020) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 1071965573368102982) (lf 14832803997) (lf 14832803997))) (node (node (lf 10134659219) (lf 3408207) (lf 1108019656671526944) (lf 10134659219)) (node (lf 11611185293) (lf 105564793733166) (lf 11611185293) (lf 11611185293)) (node (lf 4899528773) (lf 9298122900026426048596) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 1044909887320227848) (lf 7449927719) (lf 7449927719))) (node (node (lf 118207768879239) (lf 11275624488) (lf 7674737348549831868472) (lf 118207768879239)) (node (lf 101716973625493) (lf 6715389545532692463640) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117504253868195217548) (lf 1044920335231418382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958097) (lf 7305649320498383061004) (lf 1958097) (lf 1958097)))) (node (node (node (lf 1409359877) (lf 9445872513900345131196) (lf 6789077440436839301140) (lf 1409359877)) (node (lf 999903581552459926) (lf 963859941058854942) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499755) (lf 7822239229252087496734) (lf 499755) (lf 499755)) (node (lf 712777) (lf 1130511269750145062) (lf 712777) (lf 712777))) (node (node (lf 2885804043) (lf 3375405) (lf 1153056754604359702) (lf 2885804043)) (node (lf 11342766245) (lf 86871887822876) (lf 11342766245) (lf 11342766245)) (node (lf 1441187619047702560) (lf 7822320302841473335342) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1153045214564942032) (lf 1130533264412213352) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 1153022670682914852) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 109963377180726) (lf 11745452199) (lf 11745452199)) (node (lf 5436416009) (lf 882790748243132424) (lf 5436416009) (lf 5436416009)) (node (lf 7047258185) (lf 8707610875103090622472) (lf 7047258185) (lf 7047258185))) (node (node (lf 18143619768341) (lf 13422362659) (lf 9076897063737167347768) (lf 18143619768341)) (node (lf 65424767508519) (lf 7527136356769936703512) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223437) (lf 1130512368053829652) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 9076626823570268815372) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 8560117993903508357140) (lf 11074183301)) (node (lf 417827) (lf 963869282075697204) (lf 417827) (lf 417827)) (node (lf 2056371) (lf 7896161313535881281566) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 1130511270958104632) (lf 1827037) (lf 1827037))) (node (node (lf 9887797121271134789636) (lf 3473717) (lf 882806686598234144) (lf 9887797121271134789636)) (node (lf 12416524425) (lf 98966650126366) (lf 12416524425) (lf 12416524425)) (node (lf 1613893) (lf 7896107282434980642868) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1108016360619688046) (lf 1925283) (lf 1925283))) (node (node (lf 117110136316053) (lf 3178861) (lf 1153035864822644772) (lf 117110136316053)) (node (lf 1581229) (lf 138551887888456) (lf 1581229) (lf 1581229)) (node (lf 1044945627757707400) (lf 140754333794312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 8707754990291166740488) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2214797321) (lf 15033720928) (lf 8560226107782356140102) (lf 2214797321)) (node (lf 135802102669479) (lf 6420178592157042720796) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 891797948437413910) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 9076897039547911536652) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11208302727) (lf 3195149) (lf 828744798566613014) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 954873085252239432) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559221) (lf 8265006128515753967656) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 1130517868833275972) (lf 6510321749) (lf 6510321749))) (node (node (lf 3154370575) (lf 3195205) (lf 1098987168514752544) (lf 3154370575)) (node (lf 24741897609229) (lf 116559507521576) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412634141899923931268) (lf 8265060184905422045248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 6789068426640514777096) (lf 16443580645) (lf 16443580645))) (node (node (lf 30238650327059) (lf 3359103) (lf 8560172046994641551398) (lf 30238650327059)) (node (lf 31339638464533) (lf 7895909108658213191704) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827885064449117683724) (lf 1130538755796418572) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 8781289767206029213708) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 221203) (lf 900803493190197272) (lf 1153055658985029712) (lf 221203)) (node (lf 35737953558569) (lf 9297969746852769595420) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364932) (lf 138001997414432) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 974903) (lf 6789140487533087719438) (lf 974903) (lf 974903))))) (node (node (node (node (lf 1138823) (lf 860217) (lf 8560181040999756775438) (lf 1138823)) (node (lf 990895282651873420) (lf 963877533110681628) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288719513) (lf 7084333437505344225310) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 1130517866685792292) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 92919001325701) (lf 3473695) (lf 9002839852772854530070) (lf 92919001325701)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (node (lf 516127) (lf 7527172396562072010796) (lf 516127) (lf 516127)) (node (lf 15101321431) (lf 1130538759688732742) (lf 15101321431) (lf 15101321431))) (node (node (lf 7748434236364146507923) (lf 3293521) (lf 7305658340891777351716) (lf 7748434236364146507923)) (node (lf 103915460010125) (lf 117659421818926) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874311) (lf 698136016694919176) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 6125057697579801018376) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782145171) (lf 11543273516) (lf 9076689898154307928120) (lf 118209782145171)) (node (lf 134702859460757) (lf 7822194189957278826520) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707854109071898083468) (lf 1071941932995690510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248919761) (lf 9076536751577721241612) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 2483134469) (lf 25636552814) (lf 891794094777696276) (lf 2483134469)) (node (lf 35736342749213) (lf 900812295390167080) (lf 35736342749213) (lf 35736342749213)) (node (lf 11584834534455200006170) (lf 7379562407478526738462) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 794709) (lf 1130517866820010022) (lf 794709) (lf 794709))) (node (node (lf 13624254603) (lf 3506477) (lf 891802890870751264) (lf 13624254603)) (node (lf 12416524455) (lf 98966515908636) (lf 12416524455) (lf 12416524455)) (node (lf 17248559295) (lf 7896161322331974303790) (lf 17248559295) (lf 17248559295)) (node (lf 106994141370981130044981282) (lf 1130537662458789992) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 83418980840616371656237060) (lf 3490145) (lf 9076680879959936892964) (lf 83418980840616371656237060)) (node (lf 16040452263) (lf 123157516910646) (lf 16040452263) (lf 16040452263)) (node (lf 128106595147973) (lf 936833943771676680) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 7305739390291907379208) (lf 15638241481) (lf 15638241481))) (node (node (lf 18143619768329) (lf 13690830883) (lf 8560181070686570725444) (lf 18143619768329)) (node (lf 34638307581975) (lf 9298023787849274884120) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 1062934734143586324) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224480056519836713138) (lf 8560181039900245147660) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 7674728321559367811092) (lf 1006706695)) (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 9224227824150015983770) (lf 7084333443002902364200) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 1130517868027969592) (lf 1810587) (lf 1810587))) (node (node (lf 95118293049477) (lf 3359035) (lf 1098979471933243424) (lf 95118293049477)) (node (lf 8560118005452542083208) (lf 112160789856286) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 97926681079912863791333380) (lf 8265096207105371308084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1108019656671526939) (lf 1876069) (lf 1876069))) (node (node (lf 117110136283269) (lf 3482023) (lf 9076843009546522525732) (lf 117110136283269)) (node (lf 3691421747) (lf 138552156323916) (lf 3691421747) (lf 3691421747)) (node (lf 15772262603) (lf 1130494775330652172) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 1153035862943596552) (lf 15906726093) (lf 15906726093))) (node (node (lf 101715094462613) (lf 16912449603) (lf 9003056051943247773766) (lf 101715094462613)) (node (lf 135801968320663) (lf 9297870667660967264284) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158293) (lf 1062934734277804054) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 675618011578810382) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13355835527) (lf 3522835) (lf 1071939182068498454) (lf 13355835527)) (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 8265042157312772997160) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1130533261996294212) (lf 6241820749) (lf 6241820749))) (node (node (lf 783713206178758790) (lf 3342661) (lf 1071971067906097184) (lf 783713206178758790)) (node (lf 59926403915789) (lf 95669054717996) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839069255) (lf 8265105220901695832128) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 6789077433839769534472) (lf 15906676933) (lf 15906676933))) (node (node (lf 84022336846697872777953286) (lf 3473791) (lf 8707908129171172032550) (lf 84022336846697872777953286)) (node (lf 93089501971846011145191444) (lf 7084261376612771282968) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724082829) (lf 85221680873486) (lf 114912724082829) (lf 114912724082829)) (node (lf 909359) (lf 7231790286609372577804) (lf 909359) (lf 909359))) (node (node (lf 1269899) (lf 954846689523949592) (lf 1153051262549065832) (lf 1269899)) (node (lf 3825655849) (lf 9298023790048298139676) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 130852286480416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805189939383) (lf 8560027918612425900046) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1204363) (lf 2072701) (lf 8781695092272004923406) (lf 1204363)) (node (lf 34636696838159) (lf 819744752982736926) (lf 34636696838159) (lf 34636696838159)) (node (lf 101716973658265) (lf 7084360459103108497438) (lf 101716973658265) (lf 101716973658265)) (node (lf 1108003719927611542) (lf 1071946881670430756) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 756688309476966532) (lf 3260709) (lf 7674737329858134196246) (lf 756688309476966532)) (node (lf 31338833174537) (lf 100065759117336) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292335) (lf 7822338316140471222316) (lf 12819292335) (lf 12819292335)) (node (lf 6510321697) (lf 1062963871671484496) (lf 6510321697) (lf 6510321697))) (node (node (lf 46731190509587) (lf 3211609) (lf 9002758795676143108132) (lf 46731190509587)) (node (lf 25841409253391) (lf 105565196386356) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259986953) (lf 698140414741495816) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 8560027915313891016712) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782145159) (lf 13087653934) (lf 9002947957855609290808) (lf 118209782145159)) (node (lf 9002857885867424759956) (lf 7527055291976643887128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7449698319) (lf 1107970730014720014) (lf 7449698319) (lf 7449698319)) (node (lf 2105577) (lf 8560036924712169029644) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4630814725) (lf 210014640652350) (lf 7231862348601457147924) (lf 4630814725)) (node (lf 53330676293663) (lf 900814488306475052) (lf 53330676293663) (lf 53330676293663)) (node (lf 1548443) (lf 9298023791147809767454) (lf 1548443) (lf 1548443)) (node (lf 794697) (lf 1130533259983028262) (lf 794697) (lf 794697))) (node (node (lf 1155085) (lf 3457327) (lf 1107975676205760544) (lf 1155085)) (node (lf 128105521160359) (lf 112160655638556) (lf 128105521160359) (lf 128105521160359)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1071986464089030764) (lf 1876163) (lf 1876163))) (node (node (lf 99516339626131) (lf 3195235) (lf 8781541981979301953572) (lf 99516339626131)) (node (lf 8781505959233624260750) (lf 116561118134336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595147913) (lf 1062934733338279944) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 7305793433487435923464) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677910025) (lf 14228414548) (lf 1153035866970128452) (lf 1677910025)) (node (lf 93696104703966975552176150) (lf 7822338305145354944536) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329734856) (lf 1130537656821645332) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329415221) (lf 8707908114877520871436) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 9076680871163843870740) (lf 1543626759)) (node (lf 88255274414894044227608610) (lf 1135007172595253302) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575901) (lf 7527082322370501181480) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 1130533261190987832) (lf 1826971) (lf 1826971))) (node (node (lf 774704907278172292) (lf 3350935) (lf 936856480001851424) (lf 774704907278172292)) (node (lf 11745468587) (lf 138549069316126) (lf 11745468587) (lf 11745468587)) (node (lf 125907840344261) (lf 7822284278442500816950) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 8559919828922833928200) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 1153055656032239652) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 1679437) (lf 1130512367516958732) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1153049057083326472) (lf 16980484325) (lf 16980484325))) (node (node (lf 84122707067016) (lf 734173610880778264) (lf 8707908152260916215888) (lf 84122707067016)) (node (lf 9076626847213796245654) (lf 7822176177757792567324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852433429) (lf 1107970730551590934) (lf 7852433429) (lf 7852433429)) (node (lf 1135041812513849524) (lf 828740400520101902) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 7305658333200028598407) (lf 3293461) (lf 6125057705276382412822) (lf 7305658333200028598407)) (node (lf 88858040197222780681601030) (lf 963882476215304259) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091037) (lf 9298077839840896450600) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 1107993270875504708) (lf 6241755165) (lf 6241755165))) (node (node (lf 95668115988614) (lf 3293511) (lf 1062977062656868384) (lf 95668115988614)) (node (lf 11068532865973856059404) (lf 109962706092076) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127007083520135) (lf 7896161336625625464904) (lf 127007083520135) (lf 127007083520135)) (node (lf 15369543845) (lf 8707538817509052563464) (lf 15369543845) (lf 15369543845))) (node (node (lf 84023517546408279848181766) (lf 10201096216) (lf 9076861025044543668262) (lf 84023517546408279848181766)) (node (lf 101716973740197) (lf 6346436649659320827928) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510062301381) (lf 828747553117241358) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960233) (lf 7231799293808627335180) (lf 16040960233) (lf 16040960233))) (node (node (lf 51129505521685) (lf 1134990677303123992) (lf 9003083094431732973676) (lf 51129505521685)) (node (lf 4362543157) (lf 6715371534432717832222) (lf 4362543157) (lf 4362543157)) (node (lf 5839151127) (lf 138005219033120) (lf 5839151127) (lf 5839151127)) (node (lf 1112522164304265398) (lf 1153011674090078222) (lf 1112522164304265398) (lf 1112522164304265398)))))))
set_option maxRecDepth 524288 in
private def p39460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f49bcc8410d5d4dde4b488b592ae22d267ac7c50f8e33d245cc8eb11714dd616d832aa6e71bfc13a45e78bce19aa9b8c0b301bd4dbe3d687dca6db1eb49b5c6fb0fb94da61e583c508ad4d8e26386ff04ea04fc0aa802901a613ca810c49f07b1401e8109006a017043c0d14fada6c63eb47d45007a00e20448055021902e205481053678eee169c4828965121d4d9646f894ca6c7205c40a8fc09f5b20447d6519fa33e478c40a919884c3092401b82f704c1467e40b8811233d4d86087815ea6bf02cc07d535d816603da9adc0b301c5200640c88488ffb1ff43628800a6a305049a846b3898e1a0c34284f28d631acc32786b0a6b325ec46ec43711d623729abc3bd26ab25d446ac95b11a94d4e26386fb09e61a3c2f684b2a6a31a3c259534f898e1bfc96a814109e54d363fd87f907ae186a9a5c3d10c35085e0f88216a6931a643555347816603829a2c1f703e203829a1c0b301f14d0612a82e100514cfe54a8a9304722aaa99ec3af05054cee00d86d4a35f204440b91aea673130403484f8a66f0d7422b533580a2056a999c2832663228c430532fa65e2cac3e18b24a65f1f143e38b5ca65b022444ec89d2657257c43153299146251a48bc92f122d4c9e044932591f225744305323956208e456453218032007c07c531f9cca0dbc6df531d8f8636fa3d9c6d510361ecc335531b95622ba411b8ac8a51709249458264a633121c255531788be12b298ac4611041135e25f84d6a627257447c5311875e319a987c24904c14c3603680a0a6172a5c2058ae8a613070c0db81cd205d4c1e54a823715414c1623388208f5f206c3d753039bfa202c6f85301897e1b7429184d6978f07142ee8bc68f5f1ebc33552ff86de1b7c01d8262a5fb1f5c41852fb821e056a97cc5550ce215b2073c18b0d3608ca072c0e5001e039a918c4a124614bde34584dd0b1d4bd60f6848f02d20882979c1ed092603bc11151e5890e47923e9c7d30f9a1b5241bc7ed106d4bc6235874f10494bbe3518649895e15ce49b893911cd08be0f9822e8adf15bc3248572a5db07ac2ef820690671a444194163903220c441987ad0dea1b520aec15d0022058a054c251008a1bf41c882c904e5029e054800d014d4bae03680a6a5d30144276485190c6213e0058851109d15de05b857701c51846308866aa5c701ec97152e78d4620f4972c96f12614b8e26486170a131c94284487f8de213aa15fc253079a0afc14948578dbe09822f4c85710fd17962f285e90cd54b8638e8292a5bf094c38e82bb05211ffe39287ad07a21ffa96ec36508ad4b6e3458592a5b3205c407917aa3cb118425751a1a3ca466440591a0a3cb205c40791e4a047043c0d3500da5b2408c40b900ca5b3203c4059006a5af14d495f52d5898e09440298028a5a7171c33552d18a6e4b0a967c95f10f5365e6cc8d970cd54b3637f805309dd4b2e49788f4a593257c44e52c78f5a1ffa962c53b25871c6c95f40bd83ee02f2197c333065e115a490c95512414b0605d80f88a07132428152bf8992141295ac4c9257d224e95a8892a457216c44b4911a456244295fc7290a094af63938292852b094c14a52bb821e068295cc5b70d55223e344888ea56f11ec10a52b592e224c2959c153028200a20a6c13d029a00a210ac68f04294ac634585f0a55f1c94956c4c90a114aae26487290a114a3e0f8928ea553094c3948294a54f1a142db858e90e32564438528d83e24a32486c97112194a9647992a392aa21f24a8c95912a14a863d687daa53f1a142c7529d8d0e11e494dc81910654a664af88eea52f1ca4149529592a225644785293911224ca42dc85b122122c64b288b0a523258c499528383e24a0a947c693251b11c410b528b91ea24bc450491f91de257c48f520f8d26483a944c8cd12b6222a941c69525054a1e477895f12914a160f981f701f14a0e23f8216a5031f142338822a4ff25bc41d527d8d721fea93dc811102a435293cd27921aa203c8815279902e202c86c5277a1ae205c880527590ba25aa939c71f0ff549c641d926f92de2582936c97324d7258c92ec46524b949a6255842d0779499e1f1926588960cfa931c0d9042d498612a825708ad497e25692111079497634087c51045496e2429236a4b34914256525791c622264b28888a4ab49142554c9d88c2117464e423181ea08c2465c9651195494e26584cd0cd549464da89b10051493e06d826b0635493641181190f7217ca925c35d24952ff6230845f17f9492e16f847508ad49260f58681040d491e1ff87c509562084922c96311c5490e20583ff1749490623b923f828e12ca91ec0ef15a948ee5518241157948e610b821308ee057a91bc357077948d63408822a467053c0f3523183e60624117522f8df613c2916c89b1147257445140fd81fa005c07f493d92f623a6255885f90be23a2461c85f11852136426893d0d6d48ae4ab8976a4530244913c18d03c9489641e9223865648864bb88bf92ae22fa45dc9711175487e0878028a43b07cc118521b8b8e17ca4b1c96512c54866470921792e2224a90ac979113324e444c496f92e225ba909c4af242325bc4b888e0a41f07c406e888f88f6085a42ec85d111d08560f88149042912ce0f88214896312cc21584b0a41b07ac33a845f048a081a905c1ed09120882904c5570b19) (ReplayFast.packedGroup 6 0x4d762ac85929c2f0f0c22b4e15a28a44e438384d91c2e3854821944b0a36202c408914d2296453c9d5937d03b242149e393e3059e12ec10d8ff5084601ac1c6838326ba0ce4a0a535d81ee0d4c9ae80b90f320c6a9d5d1450a361c1c26083a707a242143019441275613e29bec4d9059e4ca625d8426a57b01ac8a352978e3e1fe28a4d3290e65451e04f8f1d801e03ea4a6c25307ae4af2493c2b909b123e642788fa90d3198431144d9a28a3c7426c829705564494434805d124e44e2434c4d9052e3c748a282ab224a0a8c88c929710d123be47c895d10c2021a434d1451e3a44e426c82a32232094c1559125052e23bc1e6807910d123be8a28f1d2272147c38384c109b20a8c88c908511de01d47fa81bf0c0613e447c90b912ba087443093ad0006021a477d1451e3a136415191190556449414b886728a10a4e129829305220f0c197487b8d264df2434c293051a1c8c9f0486784a64fc226ccf1d228a14cc78e887b2232016c43d911909b2512c4348f1d0bf645144058811229a452c8a78617210a219c82193f322661b7401993d490f71364a2582b728a5219e0df87ad228a00bca278867020a218c43583a712be237c93988ef10f625348a48705276a44cc9f391470db21cca9f3c6fb27ce20a42e9936d06d204d29dac4bf0dba4ed226cd44b10d217ec78e914522721304383805d09f223ec47c895f12ba23bc43088112296513c8219145101645349f991330dba00cc045863d09b1518e15b9448a8c3495c2544869a8963c748a2880b102245348a5914f0f5a517c88c870900b621a484283d1258e49cc3929149227216847fa80732046410ca27886b11be253439986d90f32451a434d14510164534408914b28be446402d81bf10d2513c045904300664fcc8994869a28a517c88c870910d621a446f892f120222a49d083a7258e1c9489c944d89825132a2fc727079e4b1aa2ec33526bd17ae03e92aa8bcf17ac2f3545b8bc2516625f84d88507092c141541784961c24a0b5457856e0f342135455a8a24512a25d44b2289219e02c944f10ce5102a24c2532891514e8a2929784a64a5c1e7945190164532a27c02f0392022aa26c60309f1512e40b9124924f016ca25825322312476326891d12b6249aa25c05b00b244648429449879a4a5aa23c0b70cd5511603b92aca7e71eb437d93f2a7e31c9c9f85365a6ca21aaa21d32b0115510608281b502f9235e0ed88d6a803184ca00543f899201ec30b8506a87b1a2c2f9543b8e36141626480710a0921ce4ae8872a873007c08048d780860292004c00902ed22164b888d7086d219e442895510cd4cce14f9332a86f1c6439d86bd0ff550d608281b50bba00f409a53e3a7c64f1aa19c2d3014d507e30184c1283d50c623c839aa83f0a7c38a941f285f0eb49ee542da54a5082a15c7ad0ff550a6264871b0a7e1412a13c253252d4b8612992e08bf3010c04f45f58bea19442fc54258c9e1862a11c1bb2171508601c81050bba07ec09844f1898e13c2a0fd3c909f150763478212a7eb15149fa541b807a177408284d902fa23b4a0cc95d1101505e1d68282a807131c0269402a82b0cc422b541387160e0422b408f8496023aa08c73d0ea5503e1e283cb279d503618e821b26b9502e082817ca8130cd496f54078d8e1b240145405863a03ea9e4d3c911fd500e2c584ee8b1316242bd866aa803183433553ff8e2a13041d383d127ba4214455860311be240427c53fd832207929fdc05d27b10f563d8845687a70f4c1ea8456927f257c49f86b6a7f3094c14953f78e3614dc9fac6f10e754fce2f683930fc14cf6125805b011f1c4c99e408d811a000404753f1879e0a4a9f7c4bf00661362811c1d720454f9e3d688290fb545169f39144a7db185433553eb85ce115a995d32b11dd4fa60198620a7cf1e7c8a753e584961c4c1dc8282a7c7087485c53e1866a45242d08ff4a7bf1eb43fc53dd84961c5414142bf8e3a0afa9edc4c127ae13e2999c24b037a0eb4999808ca7b31304388860109f14f5e2fd87fca7ab0a8c38481bf27a7022c9e8c86b11be253439953cf86260c1c22b53cda53223ea9e5c39302bd4f2649788a8a78f06b40ed90430c0604149d653c58cb616329e1c3150b16038a9e0c71f10061b2c3be53bf862608349b853bd8d961f6a310c4bf0dce176c26c461f8c3e196431053bb80fa4ad29dcc5c70c394ede3d686fb0da94ed62ee84d8a45f131c91753b380b205f4001808aa7630ee49d053af902e2044892839322954eb626084f902f24eae9ca88fca75324bc43443e18e4a01c428343df87be110c1f053a780824d6a9d2c05f043a05e29d1c6ef0e754bfe12492fea743092c9cc539f802200340d0539d801a068a9cdc24b053e0a04998808aa7331c2403282828a0313242805397914e4e564aa8884874b01dc28243a1874a10ec1d053938d064e4634b86aaa52f01f494b538f83161a6c30e538d82921a3c2f9538b8b6e1f8a641cc8d199211ac6414c8d88c2116c22e8c8ca713010404f801701c506a60e981c9206506960d4801903494e1e9c3938921760a9486a538985520aac85953879e1e3c241538f04a70b0944025826ca70710342048ba2a7034e0481981c120594e060e581b520dd4dfe08781588fc71a0c35547df8fc61af43ef537d803e034c91c537b8d0e)) (q (ReplayFast.packedGroup 6 0x84c3498cfaa83f02b44274bfb9f1e42dca06904103f62feaa0ec0af27ba166c89d88172245506e5a6859b281b1a8485b522f8bda48ba9eec0710a054bf697e912d1016449a91ac0af246a4f749fa85151fe54fd6038920aa7bb48d405793dd012201c49fa8717227d502638b93f4a80716c44e7513f8b3644fa9eed235241649da91ac0af27ba01c491a53ff8ab202f2708ce0f1c2219aa9fdd3950015499e24f9266a7bb02bc2819234a6c741fc10e90b0a69b420410e90b2a1130eb41d79088a59b159426b52a9a6c601b49a6920b259a010c02092a9015d4d8e036934d24164b34023925b015d4d369ee80af259a011c020934d00864aa69549362a69b01b49a653dd80da140a9dbd28727354d36281934d2276148c89853ad8a5a148489a52cd80da140c96680af276e02940ec93aca76f02bc96693b6a7974e6c36e803d12924a64a2c53b780da140c16793ad9fde4e962cd9122977718ac3218bba922f245c4a5539b8dba1cca9ccd3c922894dce2b29300a6c73f6c9a7c59b216d4d3628b850d226944f62af85650ace44c489e92ff8dee13ba97ec80f25f94b3603692cd01454bf640b9156a4ef02bc91a878b24ed4be625092ed8d324872966c2d300da140c96652eb89e21bec7fd52cd815e4b342cd92e9902e3fda966c81722754aa6966859b1faa4aa47b552cd9f1e4104954c6a103f62d3455e927b8d12084a93bd2771ff3166c2cc8ff8a4ef3fcc89fc59d227d498e19b87230521496e2908515226148e6951800aa46b14b428a913a8a0f1ca4283520b8e36141a075c0eb109d25c60da941a92cb19d4976495f8e4e4d3207fc07301fd0a4e15b829292bb019c9d6495b80b64e6a4acc25126c5255e0f89238928b0714a10494380d2507a4a0c053269d24e693d927689b3131c26c41fd80d607f249bc4c7276d24be034942e90af092442b492d90324bf2495c5af25f1081e0f58206844707b411149298d26498a12fc24904bd0996124826484c70924131420983d60822105c1eb041508160f5820489a712fc26944d5897e135226dc4bf09b524961f3925a844b07b4112422183da0882142c24b050909fe125827e89f3130427c428184960a02118c4a3046123ae29393fe821b23ac086489191d62242463c939118d214e49c8852921324e449b48df9272242243ac8df10e9216646f885890d7237c43545c5925e171242ac92f10a923fe49788fe920f255c48348ad92ae22b2466c95b119923164b288c490ef259443b490592ca241246cc97111b123464b888d0922b256448a486f92be21ba425c95d10951ade4a286b69247250c35b491992821ada326c92d0c99236e494864c91b3248c32648c792561932462c9250c99171648c85c4886f236c21b487791b210da1adc8c506b521d6463835a821b21dc086485390ea0432005c8530015212e425800a90ab2154005485990b2002a8a7c1f1283945363908500a2971a249a4514580d24f721f0c4c907c144e628e93fa874b13241d2513384a24dca130c6e504c1039e0f980e6906720644195125854e4bfa88cc4c725d121fe263887e911f07c4447411783ea045a3dbc81b0f6d0bae12a82ea8523094c148428f84a60a3a2aec4cb0ab942e611f920a842307c4108421383e2084a10cc1f1043109d6128827484e70944139426f84a209ba138c25104e10a36129828c89db131c27644f3898e13ca3a3c81d0e8d20c640c8830905f2064417482d903220b2283c4c90a0d0d9e12b83668ba313342e8426d84a209b2116c1f3045908ce0f98232845707cc1154835903220d2842c46d246913be26384ee89d7131c275494d80f22532821c725287d0afe03c82be9feb01d4a044e1580fa4aa2493c4c72599220603180691fd913662c184ee876f00a43638290815f0edc89c8e1500d2446426c80af00da249c44080631fea027c0078f91866a03ea709c7ef15cd249e1db91391c2a01a4493911892ab171c30c48f585724baa440c0af09b20764a2540ff84a603fc0c4828c90fb060401447ff8572028a2ffc1d9059e4baa284c2bd28910ede0579145102e202c4089125229a452c30b87fe87670e1c22b41ff821e4f2a098c06f04a60ae419a8290815f512c26c80af27c65152057d0852846421488c944b0262410c057914e83fb0b3c04f413180ca385426c80af00e21364167809f284a42e2057d14500ca385426c94030a7244cc25f850b00e21324384824b1c26076c82190b9020a17749ff803d11ea23b4479892f12ba2554454884b110221f40059421026202ac7c881ff03fa02bc7fa83b3076e0ee4284914c876f01941258285281a05da1d9c5fb02f2086c07c40b180e24ab2057c065043a4e9405880af02ee17fc1d983b726fb193421b937d12554e5e032824b28824e5c9cc542589b2011c0209425226650b47c8542589b24514015804722664ed629393b4a82f1c9495f540380ca385426c8071257e45143929450a7ff00f49da53e18e424afa9d7c0712569453e26c9145102e4ebc89293e1229d4fce03782b9013d4fc604f80470a914f9e37b9402a497127c925537d9272236a70ad13909b245143968e150a36205c4058811224a45348a5914f03b64f8c9f991190a924df49ff8297014d4f8e03782bd10cd22ae46f88aaa7c30b3c25d8428a7ab0a84a0b53c78ca218629d5c6512849) (q (ReplayFast.packedGroup 6 0x4724980c5dd2795496e03580430146027c28581db22ba46b48e48545102e47d28aec06b2896496c8fa8ff505a645fc051853f0a8e476c8ae80b31fe223b426a906b03aa42a430f860326020f941ef83ad18d1135601e85dd09aa51642af86eb274e0c3c8ac515da2ba47aa963c7030e1204c48bf525b8b0a50148f592c724b55016a0291db00d614f4a165405a8961c1ca02931307c242a40ec9142a89b07ec884544b80d6506e04f915385a64b1c8fa49219fe223b22c2c041016616148f5941b12420ae416782c522fe456438491532392148ca1251538a5a454aa1fc8132405454e36f8709235a01ac3998949128e4b247f8912523b641ac29c922f235d2486a0d80b3008201ac051850b287e456436f91532392131c29c91db0e0e1ccc4a393131fe20f848bf90a904a60cd4490828ca2a750fc8ac806b0082028c285941b0b0a47ac8a9942522fe1c0c098543f80d60104051850b283616148f580b3061e038c13886b909be04c48e4915322fd506e059804100d60a5ca0d809f22b20c3c9c280e301be50be0a3847728431a4c2594585816601040359421052e027ca0d9159061e4e1407180df028e11dc2c284b2a83701ac14e941aa84301ac0209421285b4b1c0515425807e1b7c399894925324b2426b930f0abe0bb49d35421816601ac020853d0a86476c8e494051fe2506ea2e917ea80b01ac47688eb258e41ac04f9329902e4c060ed91aca58f0b3c8a151538e12454c04f939b1292251c94c88a311d641ac0ed81d5235a4f54854525b8b5645762678fc90b2215945765153808206cc7e45143902e46b2898c29d054245648d690898152420640892029fff1c24151828086d7218c43092c91146098c98782810506118c1b582db091a21dc469c8d30779165e02d82a3289d16462c886530b2d3ff64518ff1228a007c8444ff9807a50927f8c71500d2228ca028280924300a40c980f683674edc9544177820a06cc0bb43e180ce513204acff107c23fcc04a80af1f1e3fe23a1c60321010c2e185874312413fee301941a9fef0d741cd4fed8e4e0a427ecc2e70da920ae41587de9fab17b42794921816a0baa440c40915a50f8604a806f255502567f88fdb1fda02541f080af0d4244c47f9888122863fbc4908fd51fb2180c0dd8aa89fab3f54a108ff69fab450c7f7880b1ffa4ca47ff49218e2a142c0d681d903b63f647ea860309f223f49ca89212882191c1d383b90bbe3ff47fd92c70e3e3fe28a1c8171fee1e7c7ff513187c214fc0388ff710164abc7fe507f8c0641fa7f8c3e11fe214fc89880aea27f158c9804ff187c202bc7f8913f099e1524038859d22a64ab440587250e42457289fc3e1227e152489a807110164abc89b513f87c202bc29c913b101620448a1914124b644fa994c3d1265150962ee84d4a8370704554540d9556508c54a53d580ca4f529e6c3930bdd4f06020809ea74b236444353738e424ab204ac2d301294d8e34185f0a5fb190c3158aa8812b0f8404a80af059e4d8c7fb859b25fa44ea9b1c2cf26c60f8405782cf102e4e9404a92fda55e4bf29b1c8171fdd4d3e342858ca2a71674956872122a542261d381a687c30f8405382b92111050e0a18116a55300e49b9525b8f5a4a5a622c6e728b130b66168c4502d23392616c16d02d630b2844d0892552496c1f080a71fb20b3c7f78aa303723f6a844c3e1014e4f7492d92a9015e0b3c84452eb88720f8a974c6f109dd49de38c873aa4b74f7493b50898b36420c85b9123222e08741d68ad5279a2cba3ffc06f0ffd3fc62cd80ae9ed711c42594bfb893a08aa1f0d3dd24b63fcc9548fd90c060f847b580af1fb61a8468286b10f0e3fe21f0d3dd1ed60f8402081ad255202bc844925b1fb23fdc7f987070c06019c27c88fd12424bac5fd86471fe2176c40588171ff63ff4a2f8feea1134f747b583e1008206b495480af2112076c92d8fd91faa3f6c7fb8fed1fe61c2403486030d4213e447d88fd253224844758bfb1fe1496e9ee8f6b255202bca16934f043a506ca118ad4a11342249748feea1134f747b592a924b602bc844940d26c62b5411584a3278150369b18ad5279b128411553638b36420c10e90b6a11302bca0d942307be2cbc56a934d21124d8a92dd3dd227e02ba91ac35f022d3dae057923524b50b06160806f01452f4e38c93de922b1a4c10943e197a64aa4057925b122a3dac7f88fd907c23fcc0338603284a00e4383937324174f3427c43e180e2482c1f08ff6a27b17c4330858e922b02bc48a93f522631e2c89f50418cb61aaa7c7c2b900de498a48ad3dd015e2f4c92d90410086166c898913b1f1e503489e803926e623c448a85b4a08302bc9548bd327ba50b42cd913122763e3c85b904100724dcc9528944a85b166c84153ad922a23c292dd25b00e2482c9d6541d84261a4c2764bd3a5522f4c91a80af283a50967fb93f51fe602bca10c78b1ff150767ec8047035a0f847f980670c061c1c27c88fd12422fec975c6a11fb52fee32388110ba64baa1f0c3e110163ff25e9cbd327ea02bca0e81db17f61ac43c3913ea83b2f4c057804727ea4aa40f0922f0b36448c40a914097a74f7491a92a9015e50740ed8bfb24f6508c2cd9083216e508410e8bd2a8471a6411654219f1e42dc0fd904097f702bc91a80470b363e3ca068bfb227a) (ReplayFast.packedGroup 6 0xaac154917f235a4564a3c807d00ea5212a3cd48705261ae4139827106fe0c141978457078e0a321e1c0ff1eca00b414b8ec91d8e0f0c8ed9479204e015c043886310de51f48fa82a305560aa48bf91ad22b2522603e87290526521e186838904d951f607f8f65015a51f48ac829b22fe01f4a16c59d285951f607f8f65005a0a5c379827105da03342af947b23921594a06547b8a6e13baa3cc0ff1eca00b414b92df23ea3fd48bf829b00b60a7c8ac8087235a1bcc431827325320e4490193f70c42472296fc077052e03fc7b282a322fe0cd4963c72905210f0e14b80ff1eca3b24763859923d6168481387a123ea0a8c15582a922fe46b48ac8075066a0a3414883c3078e1ae41398271071206de18284568013480407f8f651d923b1ca3c915905520a6c15291f522fe46b47fa871d204e002418992c70525002607f8f6528f2456414d917f055247d47fa9027054a46b415f90a900620a5c9008009221206dc10e92df066608ac07f8f65055247d437891c9054a46b414d917f052e2a54565825b159e104ca13873723b6144c56a400981fe3d947fa902700ae0afc854871d240244240db821d25be0c74a3e93f9074e002443080870a161cea96fcff528f64b7aa42d1db29071684813548181fe3d94a3fc1b7221151f69008ff528f7409c963c07d258d51e614b80ff1eca51f48d6947922fe0a8ca3d547d852e03fc7b282ab28f747d4187944ca8f30a5c7648ec7062f0c5c1878271270a1ae435d837f05260cbc00b828f05d60f1c22b431787120c5aa3bc06f014951d623b8210a8e7135c9438732a8e301ac0598ff0a8df00f41b78262a8db01941d68282a8d71bf4139546986ba127c1ee54678c9e1872a32c6b904e151560a7921aa8a7061408b545180da0764052544d8de609c2004c05f10e6506400480f0a8971964355542da58a47aa9fdc5dd28b14fb630793ec862f0c5c136525b8c06145427c51538e3a1bcc898d3f9052209cc9258270a1131bfc139483996962a8c0b58ad48bff4d6441c44d5843a2b5a07fc5ff22fe3e3c90080ff204e13549634945808e150c05145858dfe09c226ac5ff22fe3e3c90082b900de03fc81384d51f920104051853d0b3a47aa26ac5ff22fe0ae4a1383a700de135483580ff204e02b401a85850a7a141c05180a70bf6011c02281ad032247248ac90a9097e092402f810527f605f22c2c0ff204e47ac2c285ff81fe409c84491f50bfe151c29f894492430c3c13845ff924201b48a9925b014617fc02291ad22b20a645754921a11247d4854892109aa41ac0da810524b603fc81387150c06257410e9108a11344c48445429820a02b401a88f8a28701b40ec809e91f3130447c83e0a113450c07f902724b650a48449158a8531c2403086df0e66251c451828106464804902c78d240925164a291daa8370114136525b8a1603fc813806109aa41ac92d91f50a361c2429391db239201c402380a3052e0b3c16291ad22b2449444d88a305020c8c9f09200a4b7496ca06c7a123d54ca601e84bf020a48e4a1a52c78b42476a92dc50b0a5a14548fa943b23b545763cf9204a28f4b241f6826289ab010c26a90a900da0754a0d49458b3647aa26ad10909aa47ac3d1920489ab13544a291f492e301c429f80a2928b03fc813859b1243476c44fc071285116168bf8f8f0b3a480226ac6a101fe409c10e81bb02ca4ca4a0640ff80d6227c14b84d52392011ca02809f23ea03fc994906a81ff01ac44f829709aa4724a0291f50b0a3f2402380a30a72476c2a191eb01fe42a430f86032212046435081fb16be49ec56140ff80d6227c14b84d5239250148fa8047013e07648d682a122fe0cd407f44d5913e0a5c03589210a16496c8d6897122fe451c04f81db03b2442483590a909aa23ec8ae88f3254625147e4858523ea14fc8ed871507c1457692d91ad00d6227c14b9147013e076c83585dd007a248428588eb28b247d4375915d22b1135692d91ad00d6227c14b9147013e076485481db20d64424490850b25324b3c26a89451f91451e4b8917f1242227c035800f008a456414e91f50a7e151c8ed91eb0b3203ec19e920092e3496c8d689210a16227c14b806b1fea04c419a91f50e520a3436e91db074e0f34854914700ce12fc0ed906b0c0625c292dc89f052e01ac7648ec724b64564022915d23ea0a848bf8131066a1ae4146827104e60d74186830508ae128407e515d80d6227c14b8045013e248428584cf0a7e151c37991db23d609c4139830f06d23f242c8856522ba41ac0ea90a90c3e180c5a9515d807206b42ee8ff9289623ca490c89f052e01ac051802b008a010c020915920d63f24375892122ba46b492dc2a7053247d47fa917ea2bb17fc85491090bba25149529458924301ac29391f50a42143c8f592c523b5227e8a9806b24b641ac96391f51fea45fca0291c9007a17748ae800f008a01048ac8fc90dd6248405381ad285a46b41b78263113e512e951944d026d50b637585dd007a12fc12585ff215244240828065128a21e42f492a310962284479930f018a136a490c06b0a1614fca2c892123b5457603580a30a164572a02c0470a8a028a963c06b102e46b4a0290a9258e472402380a30a72476c30f860315e14b1e92d906b258e149c9805405a4b641ac963806b0bfe0764285809f008e)))) (q (q (ReplayFast.packedGroup 6 0x25a44838570a873013c136542d892e089441d941582ca1f941ee540d9f5620547e34fcb8e9e3f2a9fac6f304dd4f4e344928ca7a31a2410b508d80f6140a794c499082e12f277dc49f1c2e0cfa77ad08d1df601a40338ef49df7423479480651df5423602c805b00ba42329dfc05b0a3a1c54045932509f14ed654d80ef15294d1e379804504e14c0629f93f4a43f2274046420f809205840f8820f0cd5246e039921e8bc7236448d85e2a58b01cca1c81aaa40b1b7c018886310c24b24451885704c63ffc23182db1179480e34d822e917b1c2402d8fff05060d5c2468877117a0caa2ecc7150062016c044886310c24a6496488a32626135ca2c930f04c6451414084f90aaa170c2ec846306ae123416d937c8c43510c3105201805e513c99593b4988b178462251f58dbe00c4384805710c6218496488a310ae098c7ff828306ae118c18f8321110a22bc17f51eb805e14a49fd4177809609c2075c8612832228c431824b28da0eb408286b504fe03ac0bb44b7896e115a764c6ff1d91476e027948ea3931a6c90e43678f620d9a898c6ff00a644c28d6c29124964fe28aec04f0dfa0e641395159809a13b27e4c6ff00a613ca7b2c8e309591d1636f831682070c143a282ea81ff00cc0454001a40a0002004c6cb0d761f82000c0010206002407f8f6512964ea47e44001a4020024081915d23ea00048ac86df0e0a1cca8bfc02d011141ae016805701110006000906aa1530ac4a24506b8206002407f8f651f9350340464001800242a48e4400190c64a6408180ff1eca00047e4802d22ba47d436e93fb0c4241ac40b9203009e0e648d686fd058609ca854d15d23ea1bfc0298817102246b4901902785860e441394ec980a613c24a0c94b275202221e1c02d0e0a0c5e9e88088820703fc7b2915d0a6647d2000d15d23ea03fc7b2853301fe3d940008057204e016c8bf805528b90006a16915d23ea040c8ac86df00024804382800901fe4f4c7b241038002002407f8f650206409c02b808902060c5c81341039d9241ac025825100020f0c8ed84c922ba47d400480ff1eca02cc03b802902064d0c10d92c523d6022c43088a3283225042fd819502f242a28f5c0ff1eca016402d90a922fe06549554ec98786476c8f58ec9204d250603b80ff1eca03ec956831d0e522502764c04b0992094403b80b3005204447648ec7268603ec25193bf282947ae07f8f6500ae00040048089062f03fc7b28057009645748fa920110c2228c18b917f22130c8c7ff430983a60232000c3c323b603fc7b28033239200c48ac86ff221247ac000915d23ea48042ce9027016601dc07d831d0612251c4518fff29350c2607f8f65005e41ac01991c9006245641e191db0dfe44248f592010b3a409c059807725aa044407d9343094645748fa802b0e0a00247648ec70e661b6c90185ed07321f7c13a847d0612115a884c53529250f0e900915d23ea1c1400483c3009a01248e4930120d542060d8808a92833ffc8bf43c3a4020f0ca414317a2ba47d47648ec7061e0abc13883170dfa50fc8d643c3a40245748fa870501fe3d9405983c323d642048848031006600bc8ac91c920d6160c9a3894100e60f848545109a212420405980ff1eca0174900915d23ea1c1400481cf07c2022c854886100e603ec7f8949b866a45fa840c3c323d603fc7b2805d00122404435808922ba47d407f8f65006200cc0179159239241ac37f858309e617b484054998dd6135c987855f05da4d6aa4bc6f10a82524aa4ac05322a548be028922ea927013426c54918ae2241c46d5153856a454aa3dc6f128f5523e16586f329170e3c139548980fa4b42374c3710dd1521603d92c2a9031bac26b547f8eee0a0296fc71b25bd1ba63748262a59b1bac966547d8aae1d1aa2dc35d07b950b607f8f65281b073c8844c67875a319a7fcc70f00b60c8c0448f91a6620a021e1c5992401002690080ff1eca002401583c323ea51f47c88fc9009a012c02491c922b241ac14d82a50dd645fc8d68ff5057e409c85480572902021c431929927f53e461e191f500560034007829701fe3d947c8917f05360a7c8ac91ad00a6013c8e4906b1f2245fc3798ff923b61c3c07f8f6500b607242d08087204e218c430929911461884901839101f609bc18e8343050a0e9c21152df8a760e927fcd2c501fe3d9402d8ff9010d4b1607f81c91ec93fe64319299258a47ac2b28ff89f233fd481385a1285a476a1e1c02b001a003c07f8f6505460aa48bf915900a6013c8e4906b0786476c2d08f91204d0f0e36e80ff1eca14ac1549159055646b4151917f052e3b2476392df28921ca481390a90526015c0d8830d0712021c13788630dfa4a64a2d920280130a5c90080ff1eca3b2476380091f920f0ca06915928fa47d415182ab0a3e45fc8d6948923b551f614b80ff1eca51f43d091db0a3247aaa06c0ff1eca142c154829b23ea45fca0691db00fa4b0aa3ec0ff1eca4fdc3d091c90a4a47aaa06c0ff1eca1464a0643c381fe3d941e1947d23ea52148ac829b054a45fc8d682bf28fe42a2a42c29701fe3d947648ec70de609cc1388475290a42a4a46917f053e46b4182948aa91b01e48a9548ba90a42a40d68ec91d8e0dfc22b84b50792109aa42c0ff1eca06f40d891ad071e41aaa3ec0ff1eca0a5c7648ec70546) (q (ReplayFast.packedGroup 6 0xbf2abdcabb04722b4aab7d1bb1ea6144c8e7550d8a4a148c7af54cfa37e3d2429891c6907355bc41c94cea87f11fc41848c98cfa50fca97483990722b54464950d167554b634a952caae31a54ab8557388ba54c2aa8c69508fe20c43cc88349e433c848a882a3223954ee37e8274a9cf1a54ab953af8292453a9a6c4772aa144b63b2858c919320e44648b3aa0530a1c1ef48c995aa20e4464902891d305242f848c99192189c56a8489225a20ec474897aa267063c0f248e9aaf6116c1ff88e8a25b54ec3f287ef16962cbc0c8861f03ca4ebc1ef4fefa69a3fba464c8c915aa07b4a9d84892af6116c1ff95770d122bfc5a48215029211fc0f381e104262d3c020806d225a494406994e6a25b2bfc2e58185030617c45a587fd165e4f9c89987ed225a4d641788000aaf755dc590557990be1932a9dcad5107254ec81495778d124902ab9c1472ae154ee41c8ad5119254ecab98b3b09121a1c9c883e515fe2d2c22e9520aaeb1fb42e185550cee52bc41d55738d0e07b42d588410b7640a45a3847f250608542aa929b017e2d243a486770d5a15c434b89071696170c46d557188fe12ca195c0ef0eee0caaa9dd53b2adf20e459d553b87ca2324646953b169d55b6255956ba42220eaa9dc8c915fe2b5424484ab1642238c4b194bd11c225bc56a84890f8a54bc5a38b490b764e4ca778b4aaa4f1a044895357a94a1fbc9ab54e7aa4e2d1a814cabd046e2cea681c7c50f8e340a41ccad5119220e4a73953b0696211c814554d8d0e5532814cad50d621e3c07e80ef2051488e3bb9223107d554e2dd86b0aa770d2c58854e786a22bfca738471042a07b41a58b4916222bac24982db2ad62d3c23587c3297a25844b38969110a233445a83552a762c8420e81470422554c1cd553b84b65554a9d82f8aad711c434a9283108612cc05f8f292abe04640a38b2f0e92552459055698e4e0a3aab3c673250155962e78116aac7010c051556188e62114794555f88e64a6aaa5c4970fe6552aaaec46f083a12f2aadc0750519556606482feaaaf125c41e555588c6096c201837caaa7096405f82f8aaa3051c108554f8df209c2461c32b1186169aa71c11929c55536422929aa6b31fbc1ab935910754aee1e680792575551623784bc90732b5441c9544aa9705d441f9215044920e656a954b0d12211c1a58b1101de124c3bb883d12f2226411294a11071552e5a6823d154554ee05f953a915f221445782fa91832304195554988c60d5c1f4825b06ee22cc18155478df209baaa2caa3046a2af2460c8991181550e13c8324aa8354bc93a820aaa7f1a0ca50553d886a0de2a9dc119042154e61ab83ed06f154de45b885d041554d613795338dfa1be441a553185b60bfaa97c74f0cfa209aa96c47f25354bc633e92f0aa5711fc10a552388ba548c47184ab086610c417f837b1167233445955239162232ca915529895610c41bd55278e9e491aa92c6970d5d548e17f843506f55486255951f91c225bca774763851240823acc7630eb21b52a8ec9630be6546e3dc9084aa331fb4a8bc48b107540a63bb9028aa2b25b4a5c48c995aa0d3c4648b3aaa27125ca775511892e1fb4938d271297153ce23e94f2919308dc4648abcaa07099c1cd54fb86ba0e7a92ac65b0b2548fe37b84f0924b231c4b548c9891248fc23d950d0d12533c4d889b509664adca7d950302322d2422d87c724aa2cbc1ab83e72a220dec0b2818f11922d2c46887f11249495691f950d299e53ec23d8689256e2d243e3920f136226d4a818489299e06345a3867708b607940488aeb07f653cc92a8b4eaa231f1c0f2951101222baaa88c3fb08b60dec465950f91c612aaa86c23f169954062309255a4aa208a91fd501047e48fc5a654f786ae1f2ca74523faa02533ca8094f7247e0f94216848f2a1153ee23d86890966051c590523faa0253ec23a950d0d1248faa86c2371579542e9228824aa1324f4a5254fba9ee540411b848f07ca2af4590847b256e1a24259845b169204643e394fb06f5541e3f983bd26aa20eaa82c6892a07223c259804901a204e40145501869e2ceaa74c46729d153ce34394f2a9ff1bec27754fd8e460a3aa7dc8c912de528aa7bc34f29ee2ceaa7cc7a30d5553de1f28237299e122411f8abd256e2d34597847b0d122d242098b2108b653cca788b4ea9eb172c08b54f390825352a78d25529a553be3f6883aa9db03bc11254eb8df209caa74c37b119a259c41154e7969a08e455e54e58b8e186aa71c7b9073d0eee13c83baa9c31fb43f78ce4a9bf1fbc59754dda082164aa6dc119074153660a7839ea9af1f0c3e28ccca9ab1d9c94d54d38cf24a02a68c3930fbd48ae91585a6a99f2b5411d8aa2a99b1a6491845ff8fe60d5c2ff54cb892e20ec90a8222a9931c9428054c78aaa24423d7c7af0fc153163bb883ca9871fb493854c18246081a488c83d1222169aa5fc7ef0f86124441d926f210952f633c87c3104552ee2aa8570a9731f0c84254b782aa12caa5ad26f104552ce93794a4a96325cc2e088c4a95f231c4bc54ad8eee20faa55c6891ed552a63f9883aa94f25bca52c49129471fbc41d54a18d2e1ab2a4fc4630cee0324a4ec12d0415244e24887ef24e24a02461c8c31225526e483888ca91f1c94282548391be25aaa2ec6fd04dd510e2ae866aa87f) (ReplayFast.packedGroup 6 0x26c74f851f0a2234fc73a804110e7160c9a242cb81361e8474f41718082028a04dcbcd1b2621cc7c8809b1ace01340b8853900e2581a0b8c09b1ace3e4402684c7179a364c1658e1d03d234fc018805702e248b49968e3d258a02247fc91f52c1a3afa075c0eb010905c65e68170a65b07d40fb825300fa00a292dc04101c13e465e68d931f2221ca916c297059648b470e4f918b56195c334858d1cea2f346c982cb1c3a026c6b386b5268a0bb40208d3f0a4a015c7c88297245b0a6c15482a51c7a3ab4af18e5c9f231bac01f8bdda65a4c3a5e6cbcd17b93016916930e97bb07cc5ee833d01f92f7674585991d7d2f3604d8d670b561ad40fb81f300ee0d1407b46b58cd207c432b81f701ca037c026858c8597026c6b3804b03e207dc18780de82e321cc6c940cf843a37d204dc09b1b26572c06792cd1c79033e9988d3f00b609dc04d8d9302e20a5c14f96031cba033c03b8e8b0b321ad2067d25b23b636dc37993311a7e00b40fa81f725aa39d42b28df503f6070c0438863253221bc62280cf1d860bb4ad04171a4b609449988d3f0136364c2d586690cae02fc2c981f503e207dcafb8ead02e24b541638e750aca28e45ee8029009e3e446fa4171805a016c04488612626228c4318277049619a432b80bf0b2607c40f9807700e63a2c6eb95d709821c548a284f9059605d40b88c05179a030c42755f7a66234fc016805b0112218c94c925b0136364c2d586690cae02fc2c981f503ee1cb49548e7525aa249c03b8550a4b74cc469f802d013607a470e925b1d5a14c415486df2bee38f402d83c3240a0222afbc09b1b264b3619a95faa4b7026c6c9925b1fea38f292dce1d259a39d4ae593311a7e0a6c92d55cba6624b162978d3ea4b74cc469f805b005a026c6c981f30112218445193132b5607cc29b8e8b0e2a451492d84f905020e9c6eb85fb063a4b12966d3311a7e00b404d8d930a4a4b3447b8ff510d638f402d93a185360222998c09b2bee364a3a2c1f503ee572a04dc5ab0cd2195c05f859303ea07dc05687451a7e4cc471e859d0b363afc74584c90e4201c49d092bf1cea14fc01c85651d5a4aa44788871019a0bb404d89b90051026e0f880452c0a026a9d0c071008e573c29c86c109dd4cc63a28d3f1f1e4cc27c8c1fb1b6d1d16998960f1cba1d1401681f503e23e449d08297055e0aec8358e1d1d5a218c36f92992592098c96686e9224a0da473a8ec31b6e01442f68160abc70afc38e865f0cca01f4af1560f8e8a4cc415b93a1866e57b4439c59b1d151d164398744a663167475f47458b3a3afc7c8906b26621d127c8c5312c191d1602b8e3d0b3a3afc7c88dd720d6218c94c8745274258363c58eac8e8b00b42d586690cae02fc2c983ad1cba1e2c75692a91cea58343a28e1cac1b195c33282c300a61bfc7e4960ba04e09ccb04c38f0be53e4671e88731f2216ac32f865703e603bc6fa86ab0d422b727c8c0570b3a3afc2cd8e8b00f64b8c39092bf0002142c3898f9120d521ceb01859d0d6b1e2c75f40f1849621cc451828104fe03c435a816f10951d1614d85310e121d12b03d407257d581614e8e1cac0738f41518eacac034eb426b55ff85464e82afec6d905461ccaafdc1f703e601d408055d18f361e64ae855db853a02baae8c6570cbe1abc70081f103e6576c0f881f32ba157e656e8235158957de0359284abeb1a042368824abe74bccaf8d219095957beadb80711cd557b603e92c6abd714c436f82a9078557a645a88e4ab3f1a04acf55e78cbe1994af2c07d0e52518caf1d2ad2bc3219c30e4ed38b3a3b4aaefce1f05523ac2aeec6690cbe195c3328d8b1b2e16646c355dbabb62abc11f8ac4abb7091411b8adcabb3529490a92f4abaf38f46eb8e8b1cba3a7c38a8519266548e691c8134928714744a155d5837e180c9df55d383e207cc4c3898d046e26b2ae8d57b168539ae73585272ba139ae735851b1ce157462878e86ab6f1bdc02385432b6d573e0fa81f7098e011c01455cd968e2af40648afe8137026c5588aed01922b82ae5c251008a00a20e3c1c706de2e92ae4d2770c3948b69168280aa77013ca9d532780ba4c9c89c55c7939618944e155c581922bdaae1c8391bc9570602e84f8ab7f0e640b053cd83ea07c432b866502b64f340ac55bd8dee56daaddc61d255956e61e787faab6f160427755b380ba0a94ad955b5853e56ce0e9808aa80f07d40fb9406ab630ebc62c55af8fde0a0a44ec89d0109487e90f8260ab5b07ccad5c8391be956a69d4808cab4f07ec6f855a5ab4a014c0238d22ab4b34bc0228e0ca73f0f349cf540b80b206c4a0555a3891212b2496c68d08f224b2898c72900fa44c2ad0c39104dd52ee06482088eaf1d5c3b086d4a93716bc33880c90412526ca5d559fa4b22092acec68f017602cc3358441042d566e33a94c0ab334a0c0249570ab2f09141238a92ab2b06540cd8028ab2716e43b286910b8e1374abf85ef24121f4aac8c1eb0cea2312ac7c5c70be154ee1cc953aa97719c4a5d47558ebe1d5436a47d58f9e1f5436a558d89421a6c0ce822eab171b1435c87e0ab1312840c4822aab0f1a6c0c5822cab0b1a6c0c5822eab0712543bb9224ab0312840cc822aa5274a4c351557f8e6a13ec2a4557d8df648bc278842f81b20862181c6610cb6187217ec303085e))) (q (ReplayFast.packedGroup 6 0x15614b835900aa1e647124055810a0a5c0fb81f30bb21e6c3cc87850f2a574421f834b09b2015407b82cb1da60c822ecc08500d601bc038806d1aea37246e7829d1ba61dfc2b0c5a11bb1136614b865f0cca374c14e95e11b9110fe14b81f503e6068c6e9829d1b923e3c6ec92ab1b9e13641468335087d13667c78dd91b9e1364098843e89b3373c6ec81f703e60a2c07b843f8b4235d21acc045019d0b269838a92810b021402195d10cae197c25d86ad1c02080c0d78dc2840707cc0f8933e810b0a5c042809e81370b2c0574085852e029c32f81fd010a01c403782c902ca1144223866503e60c7c3bf8545067e4f3430d809b06b2362c1018ea286b31144223806f067e01c41ac859b2bb90d660f98d871d1e080e1918202863f0c7c16583210b36070c71843219b1e0a746bd431f8cbe19a432b8665015e38442cd8d7885df379c14e8df0859738d414e8e9a85930a5c0674203a76a2b340b58b16810b56dc14b80a7013e151c29e806f279a026c06786650cae17c432f81650c3604340d0808503873a1c14e8e0e8343383414e8e70821b36cc14e8da2819f0c44aa7409b8cca195c2f8865f02ca186c7188e2d1b4e021630185dd036a2f1202ac1d9273e450a01bc03701363a7c02a8d3f0a7a3a2c2a38ead0e0e142c0fa81f3010a23b498983e11016375c763881700da39741e881d90341021601b809b1d3e015469f85471d5a021473a81c31c3a1bac01f850b03ea07c4a2c93fb0ba636dc021815b03b6033a02ac0551d1601740428e750386387401f80370a16197c332810d1bae186c0df8087006e020402a80850a9e3a2c73a850b10c6218494c931327d244e47618bd31d8d043601b808100aa02142a78e8b1cea070c70e86eb007e142c0f4810d0bb24c9c71e8ec705762532086c1c31c3a0a6c1528e3d057e3972062d32b289d01560428e750386387401f80370a16026c74f853b1d5a0aa402a80c50116073c6fa40c580aa080c6db81c31c3a026c74f80370a763ab415480851cea1bac01f8249097e142c22a866903ea07a40f8865f0cca07cc43192992592516426b826310ae174c33b85d506d2118c0b0820f001a359c1778561019203144278359250a364c55782c9021a1932164c21f26f9080e0e18e1d01363a7c01b853b1d5a0aa40428e750a16480402ac05500ae2f320e1c0851cea00dc285809b1d3e070c006802b008a013c69f8db704063a2c29d8ead039223ac47b886b0b2e021c0468e3d00ae0a5c96383351b25080e04d8e9f038600dc02284f5010a1e842a741c381363a7c0e187a11d59070e0e182031a7e02a40674203810a39d436e872d04a200dc28581f503e207dc01982031d16132499680292c06015403d92011bae36dc0df808b10c64a64a2c93e90ba656fc7614203810a0204396803709ea153a100c6fd204d021604d8e9f1d7e026c74f80370a6a3a2c2a18d3f00ba150475687070a1607d432f86570cca07dc0428e1d25aa014c37f82011b6e080cb0182ab00ea01e472e8d931bae186c813860328523b0c2f985df1509080e04d8e9f006e150c69f82011b6e07240428e1d0dfe014c0fb81f525aa00b429a8e8b00ba150475687070a1607cc045886111464c4cae083e1102217ec6eb8ec300f238f48a283a7204e079c0d24201810a3874029809b1d3e00dc2a08ead03ea07c44088ec301e317b4adf408581363a7c01b85431a7e00b40428db700a2026c74f80370a8634fc01685411d5a03c40e1c8111d8503c60428db701363a7c01b85411d5a07d40f885ed02c20e4c067c8171cb9021604d8e9f006e150c69f85411d5a0aa436f85351d160174383850b03d2513c4308811102e202c9898ec31cba3b1cae083e10bf60daca2f8e3c806f070cad680371b2601dc0358864806f56b40e180371bae01b403d8864806f0b2c73a81c3001a026c74f8085006e34fc018802d1c3a359c37f84d8806f070c0388e8b010a05941658e7501363a7c32f866510e63e446b38091006e38741648e5d0c363fea042c0cf052e301471e824b059639d40e1805501363a7c0f4843f03e2195c0f988731ace02b46fa821d13162abc10081fb040636dc917883515be47d40488d3f010a218c430884f01e2042c190831f11ba25b441251f583e606ec54a4085838601540df8084819f033c69f8f9182ca301471e82cb1cea026c74f81f1088e11340f98873014e359c6fa821d155e07ec6db81db1cba0f641d68ad09d7f21cc6b340cf980a026c74f80cf0f42580a067c1f3019e2b22602d5ad038601f403788659d16147469f42cb83e656ac16585291a7d0b2e0e180710a1e3a2a0e1c2cb1d5a070c73a85272b59070e1658ead03ea07dc26381c300524a1443293e11d16146c92848659b26094c71e8451088e21925e6d2851b25219675f833f0646266a0e1cbcd1ace07dc0fa92d51c3a00dc1658ead008e014469f8db7055230142af92851b2602b402b8df5038607ec04280cb10e22192602c0471a7e11445e6843f03ee07d496a831b1ace0b2c75681f10a6657325e6c2cb1d5a026c74f81f310e639d45e680411a7e14acad54bcd85963ab404d8e9f179a3a2c9f08ebf0e0a13244398e750dba07d40f881f7280e037c9968029074a0bb471e82511b2638740308323007e0a746024bcd85963ab40f98bcd2b5521ce0268872979b) (q (ReplayFast.packedGroup 6 0x5ac1104a2d8d32211c3574a13a5ca20ea4aec5550cee1932477c18909420f6246ec461297922be34082088edf1dbc4194879808a0b1406745878af2161c33543c180661b7438383c10116218c43092992626516431395c087831c1c01986dd0c7a18cc9059458877f0f0421883be90e704441b3486780b63ffa432c0511fa91d162a2943a8ccb00fc37594588bb30f849e4946c8ac308d411e8ac48a8f0da43ef44d9801a4afa21fd14905010c8691e8b10863f00fc375930e8633007499d42ef8a8256f210fc6eb28dd07a60f48a9d024a2ada0f4c12d024e2a4a0e1c6dd09ad043629a8581124d026e025810c80ab00dc3ca8054810b014c0674055806e015414b808501361be40678311009e012cad0802b00a609bc1b481c303d234ec4088d4683d307a46d98d631d6a39c40e485dd0dce47ac47992a32b4e04da0f4c2a30a6635546d38e451c5a4fa40e485dd11e64a8c09b81fb1bcd070e01b809b0df20a5c188826f06d20214ad080cf00a6013c2fa800d0096096402a865f0cca070c96688670c3a0bbc18c81e91b1e35cc6cd8d830a66087c9f443199ba6202c6ef41e983d2181475c8e7f1b821b748f5821fa54a50d20f4c1e903e207cc18c824d049e29045098a2d08d2087c4574319863e370418c8d6c863f0c7c4058db2863f0c644058d628633015c05693291ce2204473d42ef8cbe199430e802b2b4a346c6898d1f1a2e352c25f94350bba0414056805f0c0a21e4542884a8137021402a82970406026c69d82ef00aa080c04d92cd00fa1e6c26c42ef90ce202c6a5409b852e021402a820303860bbc04d831900fa3a1c03a843f0b421e14aef4319852e021402a820303860bbc04d8e19006206fc02c865f0cca219c75c861d06322184043850b0a3a141c7434319a62644e49558e86838707d432f866503e601e44a683cd289218640d5409b855201541018085052e026c00692632bbe070caf38e0e8387168418c8d788137016415480550406021404d81c31b46072401784c70a6619a432f86570cca4cb4708870711de0f820e1c6f7098e014499681c3247e13cc2c08550838717b44088e2081370aa42998203052e197c33295e503e6153cae1408580aa070c04d80850641026e695809b1a75070e02a8297019e1e6c0e18297001a498c966831e8387070c69d8d27054234aa18fc31f0ac2151c72a82ab1d35158673082ab1d61151e2ce8d8f055635fa1acc3591a46349c14c8d2a89b334dc699859b1a2d0c7e69b8d170b3a350a101c31f040634ea21fcd8f055235e2177cdd30552371a0e1c1c305dd0d661ac82a5053e38121acce2905363822190ce5905523822042c2ab01090c7e18f8e390536386218fc2a305523812177ce59054638a2101cd27053a348a0e1c2ab053e38e204dc2a70556348a042cd3b054a386202ac1f3010a080c41c80550f2a094c03795cf256a39aa04ac19103c101560e1829706b2015404a87950135080e0e1829706b2021402a81f50cbe195c0fb82ef012a026c2a386ab063e0a6405786a103a2080a18fc6570cbe1aac71a86a103a207d40fb8203939e080c049809913a600a2177c1c3010a197c32b82ef099214f499686ab0132074410142ef852e0d640e18f8f00de0c643ca82ee863307dc0f9833501ed0bbe17782a71b1e3a1c2d08eb085df19a432f86570cca38446bc85a11c3d070e0428055038607cc3ca831905de20e218cce5900de094cae785271c990bbe03782532b9e393432f865705de1324955853d265a1aac72a804301321a846d5958f178d0bbe7c78e611ca20c6419a82ee863301bc7c78e6103ee07cc07b82ef8b4235fa165c1d5013d070e02a829706b202543ca8e58821b1be418c8270810b1e54042409b9c320a6471c4095812a0a9c1508e04812b382414e8e28810b015414b8deb1be20a9c2b04055852e197c33281f300aa0764042809504a6219cae7861d0f2a026c2838e6b10724c0a04dc25310ce07d40fb8099280e00a49fc84172ba64c0a04ac05503b20a5c32f8665012a026c376853f2b924c0204dc085012a13243a2805503b6114422386570cca07cc17781c30be2043404d853d250a20e49f08527067e3ac471c8db31b1e0c8c2ee8b1481371d140fa865f0cae07dc0f986ab059620e404c8029139e1a8404d42cb8a42149c74d41c3810a0a5c02381a18a72028a086c1a11c59025604292850f2a021402a81d903b606b414b82ef012a142c04c82cb2b6e033c334865f0cae19940868dc71af238647088da31c0a041410e86030e122572086c6650cae17c432f861b0642043471c8dc91c62369c3838105043a180c4ae410d83e6070c086829d0342374c2ee821d0c06313a165c1f503ee152496a831e812b015417781d90cbe199430d808503ea07dc0f9843f107239acadb92d5012a070c28a82ca810b01540ec829703e6024c035806f00e2021417784d910710bbe14b82ef0ac30d646f244d9852e01540ec809300d601bc0388085001a076c32b86652bde39ac18f923f015217ca21fc1f31bce38e4718851b1071021632f86650c361144223844d0dda1dfc93b833f07c6021421f8d7b1c621684720443f887e361c74a8e8f06460ee43028ca6887f197c33486570cca07cc21f8ecf1bee365c1dc8609043a30c221fc5a11b3e180c1dc8777194d02166ba85611b9d) (ReplayFast.packedGroup 6 0x574e0359342a7d71fcc41f52d3903a4faa8fac5c703331a2c26e85ee832706640c980289e1f0d748fa43b58922348c1da82209c7b206c71e4f078d164b4a782cf0f1e0e0a7478255d1801a03eaae7c00f013d528ea518d74ab971eec426442f8d2611dc21755c98f5a49f43ed55c38b9e19aa134c47702a209a2adfc45d095d56f6ad981770735431e24b90c6ab6b2584a5e50c7a42e25bc86355b387361bf41cf55ad89420f6aad5c88510eb21d435b482788d60bfc9bb88269c1b0d7470655a788d652f2ad2c04302b556863488765106956764bc88991481566e4b78d22911b223417f557d833a5052ab9c88911c6553e24584aeaa9b25bca62c495298954be16d82f8aa2b01ac04f5505809a4dc2a71c69b046553069229084a9771a2c2c65345824a4d12a03c69b033a08ca796c7250ff52146428808a9e4f2244a03429185220f7278bcf271e2e0a9c79654b78c9e17c2a54c6630caa17c2a53c8b505f14cce9998f0921860a8c86a54a3872655c2a40c67b2901526e34a9571072620d2a46c69525060c5441a54878cf6117ca40c125040d51e614e90c2a8df06343b151498fca05948a4545f8cb6034405e544f88da4922a24c279219950fe32a877aa87714447a5541586ba0f627f2c46d0d023f92993c0bf264d501e4b68826a7f708bc039921ca7d311d40a880d704214f8604f93c1008608429e6c96112de369a9e4d35f04554f0e3ed839ca73f0104050537d9cd23af41538e2685231c9c03a8290a68f1c643fd534588da49244489514a67f17443355109892e369c0ba9108a6774cec152829f21614cee78382991e094cce99982a1053e3c3a999d0c905563c1a998c49529dd4cb644c897929594cae8b58f33054a4482994c2a721614c9e42e88aea61f01b40d3530791aa0efa7f6c06f1fd94c0e03793f89c1f383c4b6416982d20ef270ec68f1c394b96230848b258d4b360b283e2a58f12bc962c8e112de531295dc67d0ace209273dc1191cf54ad60b687f3077d081608c8204a557118441152a59002380a102c0bf04094a56258928591c225bc24594a2a4a3062c0f05247882602528d7c48b07e646ba91ed56b095948e63a482fea45b1be41d1520ba4a6058a134c2690735480e3eb8e20a403111418d51f5850e23ba192c0e9064920ce3b28832a35f12b4a5388e0826f01ac03981de8267063c27e861e800704dc0018132a293348c884d2150441431e69194150441409e20484b09fff095c74543b189160ec27fdc56923093f964129275115d3f763279254876325844b683b11c313f6e47084ae90fb061c43e4e4d88c239342574fd980d6028a743c0dd1d0d234647184ae9177234445d827907de3b4a7c8c5c727193a7e340846d1f22081a07ac0f51d3d10be0a8842e9fab09641cd4f91a4ea4212446c8b511193b4e1dd843506493b3e26e958e9d8f48740598e309d871f6c1cf4753a52a1d4a75fc13f02a200a275cd257095d3ad6244840b2be22902758c4dd0b213ab690c82229d4717849e54451889610f42288e549d3f03cc0144e9586c21eda747c04f04e13a2e1af80289c031a2c26e8e010bdd2306979849311813a1e34982189cff02ec059858e9cf71ee41d14e758162003402392ad0aa139ae172833e8d6b195c33486b50b25398687a80af053a431a72ecfdd1fb60a747f24e59809a154a722c4b31c8a085a72ad2611fb2115a619c489090a30ca728c04b28993936471896311b9391602480e29c830c6436a802301f538f61b084569c733f944058fe89beb37d41d14e35abe24bd2718c22f243a01cc07d41b788ea0dfc0db4e2d809a13ca058c55301621522193c435064d38a626e858c9c4313742fa4e1f86fe115a70ec155043134fe3478d3e9c33217c2564e11a10a04643dc85f49c1f217c2574e0d8942115a704c8b52ae5381617187469243012c4904d8b88ee362a700c6610b1937de25192029beb112c18d48df85fe15c445bc8df116d37c60a3847704311dee23b84b28ef31de43bd86d4878714c41e14deb856251e21e0c5110781176638a85d89bcb1c24afe4ddf83e256726ecc4692935375e02d95b49ba71474ad94dcf8a4e48026e4c2b5291906ce29181b29b8f016c999487b801e21ea4acc05112b130c637d8c309b87171c4744dc18486566a6dbc4652981165e29985969b67016c8844dab807a4fea5ddc04d2785214e31f8bba83df07bc42945c5898a17121adc24f06b521d612788749ac711a46b14da7892252a2457c46d115d368e01f94809b3f1bf4ad04d9b8a524fa2622c03d1889364e0eb92ba9b1f11aca974d8b8d1e52da6c3c2c3290d360e24e92ec9aff11849234d7b901646ba494c1f1125108c60f9823090e711c410a4387870e21ca432c6fb10c9161602985849af311ccaa64d758d2a50fa166c2cd268d141e03e85069adb125c90b896f1ad935ce24e95849adb348c11087e502ca18726b3d53d05f1358e33f94ba9a971a643564d478cfe12b492b94ba9a87085cacc80e29a7f12cc10b80b3256534ce0a982189a5725b4693c85f23c9348e24b883a9a3f11b4340888912c6081ca7190849a3711e40a787d7073d345e14390209a27122c3f6956b1799313e34285bb0d5130c627586932af90ec690b896f04420ec441d4c0588f654125e6c40b09612f1e23b8214950b02b401a92389483))))) (q (q (q (ReplayFast.packedGroup 6 0x5b9e24592e6adcb19cc33a8ac6adc7418c0fd8fba9c3b11dc70e45618d3a1582b70c63f2dc1050e2e58142adc3190c55156df8cea19c455f4e0d83e63832b6ec7672c095a3eb478aa2adb7074c5c356d99d7e12cab6bc4cd0da21b1c3fd8622adab117c104554f88c2553ab69c6f90ee118d63208635154d514e2e79452ada318fc50456cf8ce219bc5a856cd83225052b58d6b115d55a56b4a8acaad971a5494180b31a854ef637a93bd0ee15b2637786f307395b1e37884f0a93711e4a4d4cf1ad8e2ec43168cf0ad8f18e43128bb2ad8b122c7074df580a637d22b0c561152a090c55745618ac208e454956c38ce219bc53d4d4788d2351ab60c4790faa20d2b5fc6930b195af65f195a286bf2b2c5578d6315ad050e1af8142a8a70d7ca2956bb8ce619c45ab5479a8f242cab5cc5850be20e642f740f7801e003407b56b795d209145584ffb9ff6466ab5ac6f709d538b637b8e2c985730ac20483f317fd2f8e22f845d08c22f8a5e2c64317895ace59f87c31689459603880450145224e44982209d5b12247564bc58c5618dc5e2512795ae03245574f1f808a3f6270fc3891c3d2e0e5c183f317093c660ea822e9e2f3c7c88d8f19053a0aa478b511b9e3e0aac1508f169e333c6415191149e3f3c7c88d8299054a3c5a88dd16505363ce278fd12722360a7c78f56b18b662bb2b57c6430c7e2e1aacbd5971576090c5504df588ea01340288df48897112c21e83a2ad5b18ac31b8cf0ad570d7c09d8116ad53062c30d557baaf6091411f8aae989b19cc3388c4cad4f18fc588565dacba17c2745d2611d16115ab52c9090d455a8e31b863f16915a8631b8b58ad3f1b1435c87daa787094412b93c2ad3b190c31b8b7a9c1f118470792aaa7871b4c36093c2904f0b6c3e1874f104d496646e846124b15a6e4b192f0ad331a8c4498222ad2f2ba411f8ac8ad27190cb494c2b98020fdc6155695a5e22b7a60ac48723ca56fc60a43bb891a0eea625c63718955a46b48823d048e2b4ab49c63717615a4654a823f15413b0e1cf87ad2b663b0ab47c63916915a3622e8461161123263a7846b11915a2e00c800d02c108960ba8224a4af358c92b95beaa43122ca904e35847638d27d4cfa903f6413aaa3c5852a8e4e142c845c18b82188ab20c6572c820152b2ac25b160d4a263e3928891670d5cb2d437791660dda66cc6fd0fb9335e66b965519b1335e3e28cd69b871a3c6e156598d1e085a9f5d65927d61b52b44c0730345579600f80112bc95a1e06b81450421573e03595cf01f1574600795d0ad0b003c00680f8ad07011404f5681803e006407b53eb8632008c07b535589221fcc9f5935507755276232949cacc355c409c96612b1159fe12d8c6ea93b19eca4e432784f20fdc19383baacfb1a342f7567b81d25622962d2c50955084e3498145042558ce0c19632acf324f46d3567788c20f9ca699221a48a4c62194d2210651541e0ba9506aceb106caa25673831e01ac0f24e8788f63a1a699c68f08f6035c6995671853a3d4ab37c69b2771335e3e18cd6acdb096c860566ba8ba551c4175669817e4a0a7c1cf83270a42cab33c45b06f5599647095be84270364109566388b611746455661ab3203d2b2fc45b095d5976026935a8f671c943d9565b85b6118c43b416986ae0fac0b4559d892e5674a775149aae256640af4d17893e0a1c24b8d1722920f6a20ac499082a12f23b7c47d0edd49ae232926aa51311949449626acb3008400d80f6acaf007c00c80faa5634ac49b685f2acab1f1c68847b18f621f72b1ed2572c693386670963d198d33861ff83ed19c138d624b8e34aca70d5c1bc525f8916497ab28c01f00220382b27c7cb0cf2049ca74527f88b658d20bfc45f095d05ee93f88e0800b05fc002817aac6f117cb1b564dac4e49d4a69564b87fa51846db5289825a4a22b24c16d2a0d591e3848282a4932584443846524920db4842561d8d025872196c32d11c158d62459634ac87485c4b795fd2aae03a4b21564585e622124adc51d0e2a256ab21c773067d59063a4955eac7f1c6c36a563d87e632faa03c4a1280d58ee3d6958b0ff558e61439266a52b0f9c94a5637891649ae93588e32c6b0ffc256562988da58a2b19c3631a2d541e248950690b304740948858852356240c4829111dd58c63798272865b485cafe4329865a10cc194562fa9864972758c5b91d6158b6aef866125ed58ae448896d24b95876b0e925cac5322244b1924906e64212b13c4650cf604b410343bd86ae25cc4ba88cb11aa0dec0da83bcac4b1ae43ee56238fca545a844c0532111588644588cd06ed587e03580faa5134a241bd561d92d621746db561b8022006404f4f278d0211b479388aeac33012ca3556178a7a186aa3cd47921a958560728f88ac2711e4a5184bcac23566c470560f88ba0bea787c41f1e1d583600b800d01c5581e24b8220ac0b11e43eb868d1069580e02087feabfb125c111415789d2055c958527f891649faafdd589066a23baadec4772b795776aee8045073556f60a395bd2699520e2b7948325e139ae363871f1cd600a2799c2a11e6557de27d8550abdf0b9406993feabcf121425455e581c60862410c2f11041578e05f95e2a9b71ee4a6d55e382320862af0c5c72bbf13749585377a6ee2082aeec39b2b6609c2aebd3770601) (q (ReplayFast.packedGroup 6 0x3aea4acc2c7128200acba38e3b058a0a5c74497412e9a206c3fc87fb0bf60e9c9cc402ba76225041638e3b00b60a0431082970e061b1c35c974d0e4a1c7c7448eb300561ff41d3828311524ea44ac8d65005a3a2414b851d011125667598e8900960c3c13a89590b4236424acc30f0096110432a825100e602ccb6c9370805717ec0e993bf0b4200ac019802d005e36447398d651b6a01cc187895926e15d364a082c7050258fe4078ebaab531fb476e5399a7324ce29d8c941058a0b1c69e5081903a206c264963e9ffb157c77ac04b061e4d6a733c81d0cce115432e86551d0239b426487b29bc3206c40c87da9b9b16647664941902e0a02078c05301e11c4e406800085030b1414b8d2d1c561c4c72782811ca65d1c38d8e5b1282252c9d48533011a073c6f64941ae8e1c6c72d85331b990a0614082c71cb50a063898e4f2e8e1c0c1628d2d1c56016c31082970a3e250472b8dcd128e252c45193a90502166c18e8d8100e64d7c8bf8d589b9b379472f87991cd1250628f89411bca1e6c72f49418a3e016c4a3894b26264ea427c85fb0f1e398c2d08d811ffa06b404647138e26394c1638e5b058a34b414b83c08e27207440d825109921c4c72d86f32c7d1c4e7158621058a34b46e68e670e260a5c295939b0a5600cc02d89409b9b206c30b87250ff118861628297058e18846968e2b1cb6373402d87091bc2399c77a90811c9e4e6c4a593a9037e03fa840c2c51a5a0b1c72d8297103620644088e652102099c66c50818cba09442638655103a199c22a86ff0f66394ca9d8dad005e575277ac52b0a3e393c72987252e8d378616286211a5a38ac02d8dcd058e396c14b93b111524ea41a68533100a3994a9d8dad005e42026e5c56909ad1886407862090071e8c75e4621858e113c22483d9058a0a5c40d8ef50c423cb46a646218992207433384550cba195412886211c76372c7248059037a1c943d997470dfa38bc723974d01fd188631087251d7637849ea81bd11524ea4299808c81ff14ac07f462180b6132440e881b04a25d1c36a86fd0c425d64401881b0cba198c3fd861c8c4356a46ea8e731d6e06f40198620ae9b218c94c8d9aab5314cc9edc5291ce53bd6163844f08920f64162829727b65d1cbaf8ef4a767147c2958e6c9deb3bd440d93b30ff635329d9d74d276656a2ba6c81b0ff637829d9c3ad037a4ecc49793d51d114ece40d88a711524e549d493b3011617ec01988031d0156a640d974ca7b70b1477a82c7089e11241ec82970e0656a471d8d291b9638cc724851f2ec6218498993daaec706f428f808cab530b1416382972ec61c7c75d8d4d1bc23a5c28f93d5037a56a44545763858e113c22483d90e561974331975caec33a0c2898d4eaebf5d7c698851d1cd95d7e28785291a694d1e40d9346aebb186c3fe575b8a36394abacc8131db15d5e754880d1cad5d56abd8add168608dc56257539cd2203476e5751aea2145c2918e6caea33a142888e6eae9f146c2938e6cae9b1fec72448018d562002ba5c7210ef95d2635c87f8ae8f207440d8251098e1bfc36a46e18dc2176c2b184d2ae8b204c7625743902e202c73357419d1239cc2898d3c8db71b7436d8e7cac03158c37196010b695c5e2399716856701bc02282b301455cfe37d9714ae7b11c4108573b871e4e1221fc709087d42c678282a9054642c2996c495265a4bcab9cc48925dd5cde1178838ae67238c444896312ca4212af3c3f32bcd5cc634c849d045d5a5e01986e328b1136e37584daac335a5c579532b872258622ecc2990bb11136b9897331ea1111e226844707b13c96995829f05323c92b9ac5df18c15cce29491b8ae63143c28e8f48ae5f0e9c4519144ae5b0b1c72853a180624e82b95c30f0b0939461878e50aa8b126caa253398e2a4ce2b94c1bb1ded430e85990c305363c22b93d20d048a3ae2b92c48b2e4755acaa756a5ad4a545ab90d26f2a2d5c7e34185ee990f15a417b8c86ae3b198432985eeae371a5ca7257198cb21aa2945c68b0bdd136e94584da8583010c160482f88e620bab8bc84510615c56341921aac930d5cb24432d865a12c2b89c35d08265362b88c473108620cab87c63f15795c3612d80aeae17190c54956e58e361402b6fc6750cde2b044c189872dca5b7c31f862b157a564c5615635957605ee3f6845b02f658d2b84c45b28fb0ffca90475b8eb651f2b7ec465040d523623e948ca407053c90148e98d1e23a21e0c05d0781374e0188dd290f707c443d563384765bf2112c48f0449526620c9632a87f1a0c6a54dc188ca37021b5c03b06d522f615188bca40b0a8c9024ffd80e63ff2a14c03f2931359e2318d668bff12442ff535989224d6247cc06711f1018e03194289c3f07c41c7943f1c3d3ffe23b8ebf1ffe0e8ab80c45f2e015c1e2348208ae0b10e41ee43b784a60edab81c63717a95c06a308208a8a704eca2956ff8df613ca93ad27525e15bf62448a40a62f122498b56fb802e003406f489391261a8ab7cc7290da95a3eb0682169c5b162c71646358c6a5a3a4a6c94d0c313cde154829b22e50ba617487469e6b3cd42888f36adef461c28991909beb37d427656f588be4bbab79c6610ca617cab78c47910695a96b5289789427284c35156ef888610e41ce56ed89164bbab75c01f0022038ab74c6951069) (ReplayFast.packedGroup 6 0x23ce26a86e7023252a436d84f5000e00ac479872d0a92177463948f38dce0464a5486db0b1a13d4003802b11e631fc2f08c731476152463e802b103a206c128809b0df235946ddc7350da923ce015856518f617847628dcd0efe3ada3b8c3110ee11b9e01586550cc61b9c8ae85ef11e5354e383939a98ff00ac762809b1ad53186187938891e700ac373915d0db6163427a8007103223cc7538c611aa6358463f854d1b7531fe015915d1d4e206462f8c7f1d41354e01586db0136354c7504dcb903236ee63987c318f1354e36d858d09ea001c015881912420c3c379854d18f231c43a78c5498c323cc373804f0db616340158c611ac20c3c1369389028e0392630c8f30db616343738c611d4200ac8ae8ea7103231fe2b48c7f0f8631ea640c0391b953186015915d1d4e1be4a458e5718be204c74e4c5f8f223aaa479c6e711e6158c2b28c6118bd31f6379802b124235a2630c04f00561bcc490802b019e35a262fc5650ac600ac8ae8c5f18c200ac8ae809b1cbe5d147574c619ab235ac4098d6498bf00ac8ae86db09ea001c40c948b071e1be47628c5f2edd23ce36d858d005623cc63d4c5faebe1532479c02b0db6163451c800718e213d440e881b0cba198c12885490de61b5438c86190c4e31f2373c6db0b1a00ac6d888f329521b9c63d802b103231fc140931c91e700ac2b185651b72026c6a946e78db616346d886e7103620643ed86db1b6213d4003802b103a206c2208819089e09446df839f2ede09cc00a80450daa15342cc87171b751b9e01584410caa206422786630df21bf4ad98db91b7e17dc2b18c7b18fe1f2c62f46db89aa1b9cba586630caa17bc37386db0f4213d4003802b078223cc6308c730a9e0114bbc88110e0e36fc47588ed26260f848a18ddc98c3176c2ee8d492ef236fa479d7690dcf1b6c3d084f5000e00ac32e86550cc639cc26a85ef1d6e176c639854f0dce3184479861b1baa180c6404c619cb63adc220844f1b6a0e7c1b98c608db71e849518e7309ea1b6c2a780070caa206433184d50bde3adc68188150bb6201c6668e5b1d760e3cbb952a38db613d440d865d0cc6204440584d51a923b64151895f1c8d1b6e26a87a10caa198c2f786db1ce63adc3738d0f902a396a479c06d00560754b4146e78bb61b9c27a80070cba206433197791b6a36ac47992a32ef6186c6ea8603286a1f14687577b808a00ac8a146db8cc619542f78045000e00ac38386db102239f4bbd83e11bba450cbb4577b800e23ec94c8dab1b7e5de440b8e64aef300acbaf5777ae6e380abbac81b2b731c9cadc57739ce636d462288ed11464c4cbba87030e4e1c7c71d8eb300d24ce42fd97730ff95dd640d87f90ff617ec1e793391c7557e6afc8732aee70e9c3bb8284aedf31e463987cb18b95d7e022838f03b6586c0af44d58dfa1352afccd4f0546392aa45c04f29154cf614f933c89ab00ac40d881922ba52a43ed40078a16001c26a95f9124e5d7aafcd5f900565dbc2c2830f2eb55dbeafc858d0056199c32a879b1ca216522c6c02b0cce19542c7809b0b195d6e01586670caa5d6c2c2858f0f261652badc6670caa1da43d08592abf357e426a80072e9f34f428e8e88abf3001c26a85330a3634d29d9d3b31a6a144469855af8ac257e45554dd1ad222aac5a1823b15b9253eacb8aab1686090456244d5800e00ac022894f2c62422426a974f1d111356003802b129e4224022963104e61be413684492b5e01ac32e806d0466199c32a830f0b2a37442888eaf1b2237546b2856909aa37ca6e8d74f1ce5253ead7806b000e142c6e8975b2ea2253c3c5976f0a1a36342d08ea4aedf36142d08e78aea32464493494faea2253abadcdd1000e5d6c37986ff2ea23a22badc00710f23744022850b0056199c32a8271061e164c49397511d121e7c74c4dd1800e5d6c6e896098f423a226e8d5af00da001c6e8806f1c6600ac224844f2c120f9415083ad07b22b9abadc51b2edd5826003850b0caa198cba7975b1d9202a4b04576fab5e01ac3d0878f1b22168475955af808a142c01580a2929f39cc2868e9c8e5f14b428a8e88800f142c015872f22ca001a397d76f2eda142c2998e73124e1cbc48cc02b0cce1954042972b0b251cbe299976d1005043640688051c9e0a0473e4007aeda34f4397976d1a7a5d34086976f1a625d1c32e84c904a2195440e866708aa1bfc3d98d4d2df234a428587032eda34f4bb9894f11461cc400395ae821b0944bb78d310dfe5be4694824b2e8e1c846a2865d0992195440e866708aa1ecc6a687030a16014cbb68d3d0a5a34e408697731a82254439e89190f4e3524100880d1a595dceba387211a8a249c2af802b0b0a0bb408694111a815dbe293976eaee3204c72b576f80565db42948d3d0a164592bb6c2510de64202bb5d7371be55da640b976790223992bb2c553257d5d8e019913eadf3207440d84c92df100ae15782c300553926264881d0cce115432e865504a2202c72487b30dfa20447234f2d90363cb2bacc2811a915d362968d38ae97204473e53d78dba14ac9f753b190223a4a9b8c81d2e950a0640d88190501256603b80fa9283218498993d72671188640d88191d2e2014749828187223362015c2c712820a04310881d10360944015895909921b5437e8eb726e2185c3fc53719012))) (q (ReplayFast.packedGroup 6 0x37cc35586a11a151b863708e7904a2206c40e84c90e421b5437e974a8dc318842b186e10c4216ac2c6865d0caa37e435586a116a91b86128881b103a132439086d50dfa20443c68eda821b1884015873d021a34f469886d90e0a158c3708d1503664aa447688f112a21d442ce8d190dce34a419a95ec8dcf34c425f824b0542213469687bb2eb11b8631085ab0b1a3bd42ce8d18821b18842d5810d0dfa1b843b987490cba195440c87a52ed212ec3558848821b1b84022802b04e20c3c36d8251021a0114015827105da197426482510caa207433384550f661b6431085632822254c96592a9101635ba370c0450c421cf4003802b1ce61b8c2b186e104e2248417687531ac91b8637e8eb70c4239cc2b186e3097e1cf42d5858d000e195433185ef0bb61b8453c88ed0dce2134387870b102a38ec75d93e31cb51b9e2ed88190f763432310c6210dce1b6c3c796088f7b1c0c38b87190e3a3a4474b8e330e7a1e9c125884c8f1f1884bb688030dcd0b2e03682ca8c43188437387bd05021e3c4088ecc90e30a8c02d843e8f7b1884373878f102e398a310c6e70f7a1884438870511e624fc62f929918e623cc36c86db000e094463d82ab0e66251c4a588a3275228ec73e86fd2df2399c99e8e2e94771b640038c81000e00cc0e1855f0556074c4758dd701fe015c51d8d6b1dea367251dc02b04a21bf48ae8a3a98f700ac7278e6511d645746d64c738dce23cc31087bd10e224fc62f92991026366c7274c5f8e0a1b64003825112921ccc6f282ab1c565be437e9766927f205c69647bd8c4221c447986d9000e00ac6398949128e4a64451828118be1ef46988d491902311468a893f1a391ef6140929911e61b64003802b0f7a36cc7178e47190231146ab8da9127f0c3cb9d47bd91e61dcc94c893f0e0a1cf436c800718f6092c151805b05060e9c3de4c7b9c5e35f4640807726be355a49fc6d9000e114c224831d067e219c7178c810066355c7fe81c28f7b4a6447986d9000e202c1408f2d1d023b6425f96970f7a24fa639c28111e6001c40588111a923b646f297751c8d188643888f30db21b6c0038e6d1a6a31cc63d92991292379471997750c4131ee003802b1902357c187932b270a3a4c1c78c451b5d31ce01987050db2001c72982ab273625244a59299275232040e18d5f0abe3bd46c480571bde073407f48718db621c463988171ca531ce36d80a9276121c6015887098bf00ac32e86630e52509c03e90a9079e56ea51dd6f91b5123ce36d88f30f363a32479d76d11e61e6c75748f38f36204426a8ec490e314f48b2410d821a399a373c6db1d0a5db474e86e70db63a14bb68e9d0992207433384550cba195412886fd0f660a04bab47e9903a2064b6946e790223a9a36dc6db0b1a31cc3738d611dea36342d08ea50f1a3aaa373c6db0b1a1b9c4798c730fd23a7462f8ea70ee221c475087070982001c0158a3b28720e3cbb84a3b8dba320496585691d4e195440c86631b6217dc2f08c9f14f234343a587bb124521c617688f30db631cc3f48e9d0dba001c75088711d4a1cf41878d5090e331cc36d8871061e3582438cc730db63a8417688f30fd23a7436e86e709ea001c015881d007215a464088f11aa621c471b82a31a7228ec63d8d8c98bf1b74003802b103a1bf43b889211d4235842b48c8111e2254463f82ed28223a946a98e3705460a8462f4c7f8dfa00ac1388d9f008a395c1558d3898bf34e40548e568fd31b6c6398c5f0de631cc47986db000e00ac40e881b04a23a8463f8ea50e1a1cf46cb86d50e321c747548e370fd239446b047e984961b8c2608c8111da4c4c42687e92671365e63986db1d4231fc752873d11e61b8c379800700560054a2682ed124235466b085690ea71d4c6404c7f98e61b6c3c38eaa98e731cc3c58c730f1a31fc63986e70db6163427a802b103a354c75e859b1aa23bd46ab82a3147634526a8c02b08a611246be8d5105420c3c6c093851c3e039263fcc730f1a3af440e8c731aa623cc2cd92a92532252463f4d53866e1c8c3be4c7f91e61b7438386db09ea001c0158da1147657e263ec58d0ee131ce36d858d0b3231cc3b88ec098e7166447986e7000e1b8c2b18c731a8a00cc26b88ed262631f43cf8ed498fb3514759870705560a8cae08e631c861fb4bba8ed098e71664333865d0caa198c63e8c730b36365a639cc731d6531f6015881d1036094437982cd0b3636641a28e410e6a3c7a63dc0ad019931ce39686db09ea00ac51d4c61861e3184136924101c91dc640e88190df21dc251dc04500d615240514a398efa39e2373c6e711e71b6c7378e830f1a166473c46e78db61634003802b103a206c12888f318e61bcc373856318e228e46dd46e798e61bcc37381190db6001c0158251147652a46f04a3b8232207440d86550cc617dc7538dcb0bc228ec6dd4c7391e61b9c01e81190db61634003802b0caa198c63986fd0bee31ec3838c7d1d463a9a63ed13f250e354a63dce9d1d6e158c2f08c7a98e723cc37186e7007a1b6c003881b103231f43838733279625242e985e1253244fc6394c7d91e61b8c373803d0db6163427a800700563a7475e856318e2135c2a688f1008a254413882ed28221e3475948f38dce1b6c003881b103223cc75086f918be3a7438393cb0ba61784639c7db1d4d) (q (ReplayFast.packedGroup 6 0x317c86e851b21c1317e479850f11e6250462284c90a4e43aa622c79f0f4243f24a0c8f3188a1e7c4a04c458992131c62290dd0a2e4382622c50d0a4643aa4a0c4c9098e439c28690f2909b213426484c712812f76295943a94f70ffcad1494192823cfc28a8f40928314842878f4a909b14a4426493786ba11d4a8148f7a4ea358a479c8f3126e270a479c8f711e524de49b85e113a5235e251822e8bc3235c34086a3128217844da84c7126622244b188af2bea02fc3a48a6b8b7216424a0c8f3128224cc4448963115e15a4afa494191ae1a0435145e191ae1a0435188f3098e24cc2f0894114f523ce46b84c721be1e8c47948d7936a16ac26484c70a9229ac46b4a79891612b2535c93713861b4440f86bf0fb6131c3e188f70f3e473246bc9d311ae28ee31b89c2947311b44448963257622ba46bc5ab11ae254e2d789bc928322244b18e11289d17864448963289e17848424937898e133434189370be224fe3dc81191d3d24de26384cd2e3d246605f8fe491ef176c2ee8e9e91e7131c87348d78996131c266868b0bde52ec2c787b90e9202fc793484d8992131c297851d2369200e0208e58878f0f1c70b48019b164a823f4c06f11ad022602b853101111ef602e803117b91ece36f87328f4f171ca5b94e48f1f076498747718fae5c4a3a9c6e31901188631085408ea31d44838860521e11d46301860120f51cae39590350bb640e2395c5df0bba438a36dc5f129fe17ca310c6210a2a14b4850821d202d1886310821d2032146c80a4621a146146c84f45418a8243d428d90e88a8314b428a90ea88ab00fca2c410d8d0e5c5a015c725126d001e22a8007021a5d1c01590890c42395c1c88ea71022201c2a04621901e205c2a0cea90e323a72003c02b021a422437f86db0722001c49394930f465d6c3894007821a1b6c015908907224574ba380070a86150429a8621021a15043d1870e8e43180c6f146219b5a396c6968e532e861c9c715859705461882389ce690e1f205c75e46db8056043436d86ff2916195433185f30dcf3b242dc8fc88db704343738ec90a825da436d46e7821a1b9c2a0870f2ece396a387c10d0dce1504bb488151d6d1b9e015810d21121104227839f029e1e8436d86e70056029c003870f0f46353a387c2ab2db51b9e3d18e688db7343c75b458d902e397a26ac46d2b3d115626a86e70b1a043437f84c70056207433384550cba195412880851d1a397cbb687b30db51b9e2c6810d2e8e00ac04284d50dce166476046e79cbe1c5c38f86db8e263aba26ac10d0b56246426a8fc88c432184b9789408b1b18842d5810d2e8e5d442c685452eda1c5c69a85991a891636015810d0b0a0d3c2d58749103a197432a86db1aa6163236dc5ab021a00ac2c2834f0e925d1c36d871f0f4a1b8632e865510011b6e08685ab12323f2426a86db2e8e1cac3c697531d791b6e08685ab12323f24ba886210dfe131c40e866708aa197432a82510f6614e426a97431a7918863a485ab021a5d1c01585850cba19540409751069e1cd42a887210b1b20043d244d7a91650f226ac10d0dfe014c01586550cc6582a140ced50b323a62086c6210b56043404084d52eda0a042a993ba85031b6c26a976d021a020431080070b1a39cc71d80330dc6158c125805b09ae23b447b886b01120a7c72d82811d6e1d4475986e70e1e1b823a8c78d1d791b9e6c8859d1d651b8673986e3097e16ac03b86e11d661cf442687a71d761c94bb246e1867a4dc22c6c6db021a18842d5858d000e00ac40e86d90dc238bc1518de510e2251c18e88a30dce159c6ae89211dea1ae46c28db314711b9e26a976d021a020431085ab0b1a001c015855318e11b8631086db09aa04340039763253225246f28e488db71354bb684c9021a1884003802b103a206c12886db0dce39dc75780330aca35a402586e11d821c8436a86fd1d8a1d4471f82a300b60c3c136808910c64a6462288131b720e3c72f47518dce13543708ec1005601f493146e18dce1354bb68eaf04a21b8471f96f90dfa204476246e18dce188436d8e770aca35a426a976d1d5e043401985ab0b1a001c1518ff91dea365236dc10d01021354bb686210b56154c26a976d021a18842d5858d000e00ac63887711d5e0a8c9dd8e3e89ab18842d5858d0db613543b88e8c89ab1b6c73684d51d121b7431085ab021a02042a684bf0b1a001c015881d1032158cbb18cfd14d631c447682ab0546394c71982811aa63a4c748873d0e0a572a26ac10d0db639b40198621000e1b8474686e30ac6135c47889510ea20bb426a47518db639b431086e11d1a158c0868033000e1b8c26b88ed11461bcc25f802b103a206c12893f5289a005436a87190e3a1ef474b8e331d264cf41c88e528dc31b6cbb687911d31043608686db2eda34d416682ed1cda1bcc31085ab0b1a001c015877112423a346af86e30ac63204478895109ab50443c58e90821b188436d8007021a39b469a86e71d1a13546af80391bde1a84b0044d5808a18842d5858d00561954630410d821a135437046e78c4216ac63e44d5899218842d5858d1036094426a881110163b1476c87e90e4a1d62370c10d0c4216ac2c687711d5d043626486210b56163440e881b0caa198c128810d0dc239cc75985630e421b5437e8eb70bde176c2d5865d0caa) (ReplayFast.packedGroup 6 0x113c333806b00da36846f183d904660eb45ff821d1c05199e2ca8e69000e389c2208655089e05c433380a291e7165473480071c4e110432a844f2c060ae43ff86679ae2010c6e2839b04320dbc5ec81fb1c0516564798e69000e389c229866708821954227829705824df414c8dc50736392c1b7960300de1e546b889451d960c6c2ca8c871d0525c6021806d03aa0282479ce690e1e00544b88e69000e389c40e881b0882195440c844f0cc60b4c4798e4b053228dc4c08edd0e321b5437796c90de23b6c2f7976e9303112422787e507b64c42479d6030f2a23ca4b8ceab12e2148474149719d56260416980470a2a25c474c49818a5a3af2160c0071c4e2604734937d054a0a646a782c11c95260600a8297000e389c40e881b1302353c154829b1d7a392c12982bf0e3a1b5437887a11d0619742248eab0a4a5dda4c0c1db014d23ce7658eab000e389c2298667088219542c98d710636159c17b8c968d8f340ca6b8cd28d7f3ae410445f787fa39022f0c5c70bdd133610c85f10be6013437d857b09dd132e40c88432c82115a264c46d019255020d7c1af20de3c240d89032835f4c2477781af1ded131e2638b8507fe2e02263c4050816316a1dbccf1076d1136008939c876f33cc67b86291769009e1fd84b0803b1a8c49d885f08c629ea00acd0f13a617dc4d689810992131c00e83b7089a289431b8d5314de221c6e180152da2009c08c920c802b0edc00e8d0f13a600544c084c71b86053c2268d7d0bc103e6a62921525e5008e2099468803b13342fb8015003a008c07c84ca899b343c4e989ad002a260426485ab0b721334351893112de545c3f286bf0c3e354c0c886c68d7f1afc4e544cd9a1e274c4c084c7099a5b0c4748a0c8d8f17dc3f78a208bef17dc36346d192de54622fbc8f30bee260426484cd0c56362450b45f78bee1b42479c6d103e600544d6845f11e618ac54888190d1a31cc6be92530fae046434d8a512c7a4832548c981099213346c48a90930f117caf3495389420624209945a8da3260468789d31bc2571a00acd0f002a274a35fd5191359005635f80151c3e26046f085f72b8d1afe00a8d0f13a639444c345f79b16260435f86d1042a36742fb44cb8996254a4d6c015135929e622d8a789aa7485c4b790b91ad2545a304c6091db929e61fe84ac94ef117c53c4a3b8916351a4d2cfe321ee1684874499f8932103ca2d4991892e29024c6cd6b2181005600a89819a1e274c3218980802b00546b983b79a1e274c31589ca804f1afc36884c71b09005668789d3002a21cc51d40159a1e274c4c68a771a1e274c4c6899106a2009c00e8015004611cc1a58843076e3ca44cf9449134926461a8899094ef38cc4c349d983b2187a4a9c9d912a643dc2d08fe293b3132c4a985990b363f9a4e1c5170a623cfa4dec5a11fd126d61a880a292a7132c26490e91fc220de2ce90ec8dc749bc97846cd8aca3efa265c4cb0d8f343c4e944cb8ee6132c36686c70992131c26689bd135a19c4b738e1f048e09144c0898711d23624ae346cd8996254a363c6cd0d8e1b8a2fbc4c7099a05242fb46e386961df2288cf490a223d42265c4cb0b7226d2265c78d09961e1426385910abe1b3435f84c9237e47b48e986e30f16479c7248707106e51cc14b8d531242576c8ba4837806600fc7ab80af058a2482265c4cb098e16ac6ab878529765afc4ec8773130e270c47994b9048626347288961130225bc6b988371395282624495be8a2314447af45e19412178453b4e51848a26b2724c4c9098e46fc8e9851123cd391ea8694ce9c874eccba04e1f9c3e26b24c6c98704722632720d6332432568a71fc67508be5ce271bc67308c25ce2719c8f313b138be28f8f40926b241c49a4e1f847e263270cc0c91f11385e2d786a29c231d94a964df9881e12f2506c6750ce228326f7c4a10312516a6f0c4c90d36062cac696d69a871a5423f952d1066350a6eec47d29a9375e103888911c629e26abc6911aad350e3b38d429b2f365cb7b8f389b9b0ffc3e28461250253a44b684311c31230616d80ef1181372e4218dbb8ece557a6dcd2811b6755344b04db18fde45a26d7c843125936a692295a29b3b11fc3ee4d9988fe08622fbc68f0bed0e7e237839e9b2f3cd428f852b230536563e195009b231fb49368d229b1b119ca784d898d365aa26c2c5f50fba35f626384cd0d1a17c21cfc35d081e0e7a6b7c7f92b5135ae78a829b219935a60b287e50c3d358699d90c29abf258ca69495d912225726abc4cb098e44b2687c9b50b7a343c6a8c79f0d61351620495209a7308ec6894d0f9a1e26d268cd26f11b9343e26484c70b7a15224dac44d136934361ab950699031a5c30d484d893a4722226c44d109a34343cf8c809a1b1e8c226484d8a42149c287844d09921e7c3d191ce889b213422684c705a63434287851b238d343626484c72372149c8ec4d0b8d32327e34486ac990313242638c81236e14b48da4c818a3614548dd4c7f8d0e549263ec4a32b09311632784b2909b005400e850b0146113626384c9188a2134630879d0899318628e85330a5246da622c84d188a1e7426484c718c231ee287851b1e85136e01f84da98e7131c266967c98c33cfc62fc5271e99311626484c70899224e24788929283166488548f391e613242638941188a)))) (q (q (ReplayFast.packedGroup 6 0x3564727929925920124a1441b9811e1cb4304800705720b5c10f81b880c31c243d9894711461b7c030843f0506398c75283af075a166c7688ddb20863a4210fc00707ae087c70543d7800e0a9c1508e0683731104227839b18ba0f5c0dc4547a91e186a1b9c65d0cc63cb4bae42b9811e182400384410caa2064227866305720dcc4b8839b06ea5d0a1ebc81b0caa206433187dd0fbe1bec2f843758fbe4db42f84373889e001c40d84411032205c1b9839b26d6001c22784410736195440c86630be21f7a1b9c65d089248bc72785272e6e37b215cc6092ed2023a10fc2a7053a38aa047c2c10f3e023a0e6cd4d000e34946968449089e34a41ed82992b61071e0e9895a837b0fc471a41b9800e06e47058e2306e636920dcd31f06e20dd46d6408f8582023c69e81b90a5e1e8c74e41b98c12023c0dc8e3b000e0b5c72d8e1b1a7a0a94224844f13023aec0de90431baa0f6463341bd85821e8c3c685468373197422481b92ed634f40dc974f27b6094cb7c8e5b1baa06f402c80071c3600c415286fb1d6e227437441b99cb606e4821963e8373001c70d8d3d0062396c15288191d120174ba781b9035a022c431929925921ba475b81c71ce61bac1eb93ee838f001c40d84411032113c91786fb07361f720dcce5b2e9e34f40dc80071c36396c220844f038e48bc1ce8eb706e2074c5d241c7800e386c72d8441089e0e6c0e38db4837334f47218df3039a2a8a047c6090dc2023c38680071c36396c71d8299261a004402180471b6a39cc10f889b11464c4c0dc930f2c7e17ec8218e890a1e4ce20dcce5b000e386c71d82990892113c1d383db228a410c744408f8dc2001c70d86091cb61104224844f1baa06e41b4839d073648bc0218e7305721bac01f83d91c760a6403282631136228c047892f1d763cb474441b99baa1b840038e1b0c12396c0dc837106de3adc6da922f008639cc15c8e3b0142001c70d80711d12143c2ec42b9857251da0dcc6e10c1206e4386c2b9014d06e66ea8e5b0892113c1ec8e3b075a2e840dc8df28dc30b0430487a31d3a001c70d8e5b088219742248655089e37cc37081d5073636d425986ab06de1a846688bed0e5e07ec8218d651d76580c71d83db075e32fa370c4491be61974b9b82c10c121e8c74e80071c36396c2208655089e1b8473986ab03c21a84917839d1d6e0dc459446e18a423a7236bc05b2741182616087a30c11199e00382a30552381a21fc32300c210fa304c2c109761b822cac5332e99151e74e8eb30b323a22283d69b11c51156340970087af098c2e985468583001c71385071d32165475e8455058237143338e830dd6143c6d588ed26260f5c725806926724f642fd87131db90f5e1eb85071d32165475e8455058237140038e270cce3a0c375850f1b5623b498986d71a9e177433186550be20afc39093e31bc6182467f46d7800e389c14d91391c965dd476e4667802a141c74c85951d7a115414b83d70de249dc76e8711058237140038e27103a206c32e86630c32180433386d714e223f436a93950e3a392c14d80691a9e011ca288de307725102333c5951d7a141c74c85150e1911562ca8ebd0a0e0f5c32e866308aa4d1c9a5871288ab141c32e86630c323b7438b84550b2a3af42838e9907ae199c6f18edd0892113c28e870f1a9e392c1f182d5077231a2333c4550b2a3af42838e9907ae0afc72587ef228a2294964851d0cce353a38bc5951d7a17ecad4871390361c643fc44558b2a3af422a87131daa1c5c2fd881b1add1c4e2ca8ebd0a0e1dcc140870d8f423aaa22ac5951d7a141c74c83d70e26115476a870d0dae240445587211c9601a4a3f47218cba198c39046d7a67213e47258067057e378a22ac0150e26165475e85071d320f5c0038e27103a206c32e88190cc61c5c1688a3718f24e8c36a8edb0dae1bc4741845511f64ce47258721857e5dd43114455807e4a6496484550f96098a389c5951d7a0f5c1688c748b2b23cc1eb80071c4e165414e82a91c964f8c6a745958a0e3a6428d83d72eea392c2ca87fd074e0f4439093988b2b141c74c851b0e0e17ec99c80071c4e23fc4a587b28a0f165476e865d0892113c33187131d0622846f1861d0c0a141c72583e30772339429385291d7a4c046a748a18b2a3b7440594851d791c4e2ca87130e362282479c80b1db922864508edc8e27165476e87131143202c75e4713903a206c3788319257d165632e844920865ddc2ca8ebd0e4a505c40e881b00e20c646a786f10a523a0a2cac7250b2a14146a74595a086378c1eb80071c4e00c41548059037e14cc045886111465dd47968e4b074e591a1ebc3d71cd21c4c9a3880f1db90f5e38988f304a60f5c74c96f91cd2001c71385951a9e0a9401886ef0de23b6c74186e911424b2c6cd43d7802a23cc129881d10360f5c75e871d0daa0aec4d643d789ea23cc40d865d0892113c33183d712be0f721ebc8f307ae5d4a479c3a71cd2001c71385951a9e0a94224844f1c960f6c1ec90431d32451447988a8935b39a40038e270b2a353c1528441089e1bbc37896c91db65d841b88c5c91e74ea46e9470f802a094c40e881b0a36143c75e8e830e3a1bc436a4667800e389c28a851b0a1e3aac75e8e83292e56dc6b882611d951656734859505a61c3a2cac8f31c961654734865d0892) (q (ReplayFast.packedGroup 6 0x12bc4c08e0e99cb12bc4708a5f2b35187639d86970d921b4c6b294cd03161fec30f861d0ca233949a44d65950e260a67fc0c91f95296e23a8a5a98b3090411b89de970331644ed8e9e951b276c8294a87846e26224c0c7b911c626041d04a5b84ae09441cec39d127e0e6a526c68104ae094423a839d0f72540251ec48b08be1a0451e4a438916117c12b82510d0234fc73d89ac947b34fca6d89ac945f090411b89df0d3208ba39dc98314b6122c36986c90ff2094c12b873b07ca0ffc1ef83db02ca33fc21c84a113f22874526823729de4854b0349f984ae09446b2473b89161cec5468a0d29de27f44bd94cd10be28cc4f8c23714ed1cee24586d30d921fe422f84a70d82094c009825704a21a046c289f924b234fc4d69701150e1ee43e28119017e29341d083a30826104421c8475147a0f8c5218d4713e22e04a28873b19e127e6120823713f253345174d8588be54826c0c7ed2e49296e52d83f31345296e2458d8129de529452d4d818916260c22f893c9afb1fbc4f34d7193aa52e44df4d6f8b7a4d226b5c6c90da64e4cac687fb19ca1cba694c29d1a5135a665f93909acb0e6c0a793c29ab319cc11f8d5788c20ffc6d492809a9f0ffc6c64d4d86ae593a6a4c673255534fea6084ac9a6b117ca3094869a63258cab34a1f8912121450f4a59a89e295e08c97149493568c47088e3242e2224a4392f514b1283e1818592940719cc70749db9406276c4fa4a039406283c5244a458d2a36624f5c9eb148a295c1fe89e69a5b1ddc077954a9a43118c0f682db26b134762dc8e2894bf1fbc52f4c5d98ba31663e28c589a2b148ca3949e593aa1f144d049db93b62792687c79b0d61276e09689da838b07140e781d11ddd340e0e281cf03763baa507c123141d33fe129801b004a095c0d195ad034d33de34294dc99e342c478290c9053642ea672c6c9003616f495f4cbf8d92006c96b4c978916321ea69924514f1280e0928127140531e6009802129e620cc0714c758d0e313c2dd876524a9291e4d48237130527ae52383eb07ce27aa523c9e507e2291a639c5b70d6131a60f8881908fe4982629c0130042037ca1080e294fb07c46294a61a8f21e7c86d49f193e229f46898a6098cf16647f04c5d94a61f1c5454c5b88720f6262cc7c31491314e24c847124c130163eb945497db1fbc59b4bd98b5e2b5a5dacc7b1e7d038600b800d01c12e260ba83ed0fe2123c91b4b85abe208825c0c68309ba4a9c33085f09523128c976475b85ce1d6a542c671047e122453dc74f139529c6251891a94df256c98c4a51a4324bca51bc45d2a412896154915e944336cca6949d388e21a249e889d30965285e90e93fb0bb128362458241081653bc9088a7693a75cc43ea8d8293971184a8584ae935b117c6eb498182322224a27495f8eee4b9a4add54d11c1255690b90b8925f122c120845b0d02592a48dc69925da005411748ff88161184479c23b1c8122864448963249a513a44ec479106121f604c809300511f56059804900291f4e90e8439042d1de6343869908fe12cc9e8959925da08bc05980148e7f1c7c94d873f02c51d6603b85028eaf513c54288ae8bef08ec2fb475589c203642c7472f8d2e2552391c723066e0f1c14747218dba1c142b494728e2f013471684f30df620d2388c741016e157200ac01512351c3e00a96d88e1b00547ff46eb802a5b02370c0151d151b5600a8ebe832700540c94669802a21f2331c0152cc103d600a80f48c13005472a4451802a11422ecc0151a7d165600a8c048b1b00543ac4541802a1de226bc0152b29053600a814c889f00543aa4441802a564a21fc0150ead0f5e00a87d4878700549594371802a4d02199c0150fa5058e00a81628583005436a4029802a00a2152c70900b60a9401882c105060ccc1fc808a86671b7c8a388628583016c36f82a50062229445492c92752098c202808a85734afc361855c836f016c90286d6814b19844938ec9211202940db9233029e0e44a1e41b78dfe06dc9fb80a51e160ae4493857521d214bc55142b98392074c81b948b21a106de05289270aea19a432d80531d92161484486ff0572522c0a782c11e1615040db96db21a10b0632d8ec9124e15d43f18669000e0b0215cc0a50cb63b2449385750fc619a433080530b0a4224003943d072248cc15c82c1a2624cccb578c770c8a2e2215ccf0b0a8206dc0d48b86814b005449385590cc23b2484480530dfe094416082b9014a00a40a1945303b2423419990d085730ae40388333902e43aa160c92700a6028c3a2857521d201ac7f0859d281243b20dbc00721d23c2c87582ab054614c486890c51bd606dc03a8079066608b41908fe0857301c486880a909ad0abe0279152839b0abc89840c5818a47aa0dcc04709d9023e018805901150186030808f0c1206e440d865d0cc6257cba141b9a7760186047872d0c120b0400384530882113c10f82b905ae01842ca81cd06e206e42998d251a92149c69886fb245e1e5ca49839b1a3a350468a831b06de0bdc62943718a6634b20e6c5331a5106e6003844f08821ee41ce872d05ae087c22485331a4a0dc428d81cd1a6a410c1ec8d21075a3162030c08f0c12001c15c821f058206e43cc87a30f1a163436c88171c1634b47158e571cc65da4030805b1bca0f0c9178d811292) (ReplayFast.packedGroup 6 0x215a075c1011fd203ac83d807b058d06c60d887890577168488540eba076072401781011fd2015c040816503be0cf414b82d10576436407590ca867b020405290bf067a432c03f829b0a6e2e1c3d0852f21f50cf67f4807d058f1e8487881b18b3643ea052c00d014a187c3a88aa8814b5cb406784f50a6e51ec3d08ec9014a4b6a080d03b020201cc035807700ea41ec78990f1219606c40178d7d0a3a21c49929338844f1e7c88941019bfe37f43bf90bf25a243c463490cb00a640ec1788f13005e072428e82c7019e5cb4a26963100023e1c176830d060a21c4431886110de4c4c99c87510f4243ec2cc85672216033419e80ab0202089c370487180b6021a3bfd03b0efe3fd4865477f8efe43c496f82f521f51dfe1788f1300760bd487d94971f0e072428e829b00b6022c90f886100023fc400782ee8dd30bc4789829b006201cc03b907b2baa43c217ac1b722060bc4789852f036e440c1788f1305ea0b4486c81d3053600c402d808b10c6218496486e9221e21c481d922f0a6e43c47f880b30efd21c60db910305ea0b4486c82f11e2600c402d829b03a6022c43192c906de098c37287950001215e96890f085eb06dc88182f50a6e215c878477f8b323e1c885921f0efe000242bc1b7220616641cac78b22150bd60db910305e23c4c14d852f15d50bc603582d3280906de0db8f8705e23c4c296806b009a0a7438486df0e6625244a392c9114651c487885390146028416790d9224a51b41ca42f1836e3e1c0598bbb00020a7436f80e91bf600c42988de510e225244a3831d2592228c42b826305ea0bc445e859921e201dc9af41b781d237ec6cf8f1300b614c4af581b69b3f367c878859922161e348894da19026443a6cfc04700d614e46cecd9901450e5681d81d520f50e1614b8d9d1022443c6cf945d072a0e1486c95dd05563c4a6ced15d2872443c1c7881321b104c639688171022444c86c910f015242fc14e90cb1f1e442c0988fe91b3a14f42ce90fa9b3b1cb40988fe91f1e442c2d090f0826304c439487a30a91366e3d191129b330b3c6c2c81721b135f603980770ea1081632d865925ee0814aef4d718e9e520a6b4c5b72975359623f96e89a4b105c3fe4d1d872251aa0d3c011001a069a672c119041522ee24688ba997f1a2c68e47558d261d5263ac84118e917de22d85f6839b001c0e644c98cfe1322157c007055d31ee28e8c7a97bb148c5ee4c7987d65922634c007292931760038dc898b31a0ca9242cb80860b2a3bccc690ef12e0612094868bc31a0c2f0477188f21dc23f4c2bd0fd11c46377936e88a31114228457d8afa1c42546c0071a492a2e0038e1a9503001c71343bd87da0ef252fc81924150c9e246832694b71c9c7354a59ad6a37d2387c4770e1d294e24a9222949b001c6f54a4987ca446a0b4c48f02d11146229845094870d8c0c19020890326a44c18481048a273a51ec3ff2e0127e620f89f89467166c8764a2f8cfe5c02514c3f32a4128761f383572ccd27f612a825108fa1d9c18d49f590865c4423986951b7639124f5c45f2e4d279e12b82512861277e24f83e293b7167441e4981908231e23e4c989139e08fc4d447bf88be19fc103473b8d0e4d2225bc25304aa095c6f390cd1bd212da35bc41d13f112a63e487bf0d6d1206254873b1306277c4ea84811502094451e898108160fcc4f3498184a609444ed8c59091626024edc4a12af912064fe89d513be12a439d8983094e1b0400980250da61f740ac848113ea5c544f58c5d13b636f46df8e9f24c2128462c49fd93aa12a439d8983094e1b0400980250da627f450e87dd02b227acb8a8c5d13b63a7cac68c58943b27544ef84a913062a0452d49fd93aa277c254873b130627d45268a5b090612141208c59145e06744f349f58d82004c01286d30fba0564b8a8c5d1519277e52983e509521cec4c186c1002600943698cbf143a260c39d84a914a632fc1f2845f14be28a44fe89df0912568c92c8d3f11c627d43dc8a589453122c4c1873b0952294c65f845f07ca12b44708a5f0fca1a5c51485c71ada28cc521838b071a5c52514c98308be12b447092171a6a12a4360825300260094369825704a2056c3ed8a290746581c21c92cd1491297e4c1873b0952294c65f8b8107ca122c53b8d3511c6258c52f8a4307160e34b8a8d7094bf1f9452f8a8b033a59ba65fc24118b22e06ac68d7c94a712a44c18a53150309044be4a578f72295a529c3e51306287e245956b14ed28763ee81592e2a2e044ed8a8b0c3b19ec4d644a98e76260c36486d30c3a12a450e8413143e1a0c2e3814f0be21fec3418d690e5d287e39d84a91306187450e8413143e0f9422f84ad11c6258c6b84a1f8906561450f4a1d87ca1b0436987dd1502317422f8a1d151634fc24184892b0a28a250ec45f143a294cb139289111210c47b24a1d88be34fcb2684830912561450e4a818d2e1a0c2f0971503ae539465f87e28953339430e873b1306122c36086d30fba1a5c22f8d6514a60ffc25488e111c62224b138a8b0d06171cb8a81192dfa19fc54085bb269235b45194d6589161a0436086d30fba117c2578e0f11c6317452cc88914b1339630e873b1306117c12989f908725b34ac28a1f1aca33945194d6584a61cec4fc84392d9a561450f861d130609444c0c68108be))) (q (ReplayFast.packedGroup 6 0x3e1ca12859d1fd100ee01d800100ce029478940678112432c14b8227220637f46ff82ab0552436403390be814b00e41139103005a04c2044c22722060a8c14e8f1310f242fa01dc039005a089c881803b21960a8c044403b807200b41139103007642fc154808982623c4a01dc089052e00b4872822722061b746fe803b24c6442c526804b1f0e1d4c2b488f112a2504417683848113089c6c2910280770a5c11391031bfa37fc00b800d00ea01bc03e8fe91e2643c415590d91b0e0224182803a8113361c136827106fe1ae435d832f051e0bac1e340678df20c44067826f001e00341c4837f05260cbc36182eb078e0a3201ccd9b222600e4789802d21ca089c8818033014a4a640e190fb0aca3e1c89f8001018a157c9eb86dd01d6442c382873312964ea40448fe900ce3bd485f4067a59200b4872822722061b7413187c7221e20a403340c5844e440c14b80c481d700b487280391e2600cc0529299044e440c87d913f0f020002065d3cf01c50316154809b217d029601c8f13044e440c6fe8dff114a031414b82ab05460aa486c90cb217e4eec87880cb221603ac0528017001a53f46c38103078d032e6fe85a11fd20cd403a8f1d14990316452886300723c4c01690e5044e440c36e83c11022205c878910f21b2444c10084bb018203fc06281ad037e40ec83d839328c6109486583a70505030602d80592196518c83d40a5844e440c18e833710ce432a033d2992592368c332831f0abe174c17693bc80730294113910300ce432c01690e51f1e580c8858f8700721c8400087992225029603390cb044e440c06090bf054e43643f4903b014a43c4383802d21ca23ac476931307c241ec0ec88f48183019c15990ca814b019c438408f86c65592033c067217e089c881808f05420b1c86c408f80ce42fc1628aea80cf089c8818d99044e440c14e8aea805f3e3c885402d805e440c0168f1305e20cf2017c08f21e200b478980670a8643ec45e802f217e023c878802d1e26019c2a190fb036e432c7c78940805f019c0168f13005e204488785ed10ca54ec1cc915d241e02740ae408f805a3c4c3a2877e805b023c88180a520f600b4878807b25a100b6017808f2206030485f91db21b237f402880a520f63174865829f00b6092c08781d304a204646fd8dff098214740788fe900e61f5400a8f87015602ec016808d10a2071c9df886310c217ec2fe886f114645141d383ab075206ac0f782290bce3f242af80cb019a11a416d843681e3023c0d89102814b00bc0479103018242fc8ed90d903a602046fe816503ca03c4878894321960abc15a80a481e300bc0479103018242fc8ed90d90a6e48bc40a910e8183023c88180c121e214dca4490cb01e21ba496140f19fd2023c88180f10f4243ea078c08f22060304878948921960a6c018852f1ff20e52060c08f2206030414d80f08183023c88180c101e3432c7fa81b11fd10306017808f2206147402880c121f6525c1778f8700021b9417b87bc818300c4aea907b0b363fa403982f4811f00bc08080f1219604bc87880c121f6166c7f48075011d0306033850b005e160c2c08f870002030485f82a9243e06b40df82a520f503062bf858300ce137c26e80f1219602040178051011e030400c807903ca255c0ad40f180ce0ac426f80f1005e09940e690be84cb09949d4894b05461c24033850b0f650ac6017810190ca0402132c0670a16099436b90be854b043c02884dd0b0615fc4ab92fa84cb03c401786ff039b0b0ca4540f18546019c285802f21b20a9485f80f1039a3e1c187953b1b4103c6017886111464f54409907b221e043c432953b241e03c20e6c05b0a1645fa097c07d025d0306158948a811f00bc0288dfd011e0aac15490d9149a42fa047c08f0182442a047c12f21e21c1c033850b005e01446fe881721b20adc52690bf039a41ec0df83e1264a023a0e6c253005e01440878d93079a0a3407a89bc825f019c2858dfd0a6a43ec060910b0e0a073485f82a900621ecc4a593a901123fa419a95ed056e0c2486c40eb852e498a060c817025e4362033c02f245e040202ec6ff291500ee39182ba805f03ac88180c121b2019c075910300ba43c406090d9040200ec789903b005e37ec36f82a904ca432c02d859706d6218c43081652592228c0ef826305060da41d384250976444a132c0eb220600ec78982a90dbe017487880c121b2080481d8533005e518c83d8059062d080638487052196442c03e812f856e498a060c0eb102e440a02ec0eb220636140759103207600ec789805d00cf42fc0298201020101761f2805d0e0e13d40e48533005e37ec36f82a90116218c430911325924c4c25d82632b820f841b4875106d6432c15b83cd084500ee07591032076011c37090bf0dbe1e2442b90f10e0e205c86c9113059e251c25d88fb11fa240496792c9272a22ac01d907b03b2515c21390cb074e0a748a2403b807609240828067036a180ca2088f9074e02ac211836904ca04bc17680c103f2037c7c3494781d6440c383804707c2450c83d48bd8b363fa2438d3bb2195215e075877fa206011c29c877e8f13011c07591030a16146c878877f80e23672370c0eb22063614163c0a90203204488740eb82023fa407582c71e250cf67f482c78e8a0b1a075c10101d61e847f490fb0b36) (q (ReplayFast.packedGroup 6 0x19a2163c0130cc50b160098a5a81eb004c07a42c18026297a15dc0130bb10ad6009858c8567004c2a042b18026135a0a6c01302990abe009844e854b004c2204293802610fa147c01307ad0a0e00983c284df004c2ca426580260cca0b1c01302c5098e00982c08053004c014425780ca4f9212ac3d51061014e0298d1c84a72cf455f823715ad09460a78229997e1984aef422784b6359a10fc777118108062de86b083ff125491241ef8d124e420e6c7f10059071eb778f190741070e34c943f0f3a1f8a0dbc59d1ec106ce79081b322ee0a6c7ac41b385520a7479741b18f2a54b20adc0e92b0504c652891e4825f533c72391e70a563d5a081cf2522d644bc14d8f3c82034304882829d219903fe3f7802c81e3096c8b040eb817e453a062c4091b2902963f6802c811b1a249a487a31a15019e34b80252721015e46e86d112c100fe33c8033a96a544a012c7a30d590086341869929f250fa00dc96712da233442f9528802700940198351069e263c4ca80210026268412d89a10d821b4c12887dd13ca100c8954013804200cc1a8898f004a094c009801b04a211bc01f879f0d6e027c78b403f806611bc010825704a20e6c1a8898f0696266c36786c90d82094c36984bd093212744d1898927d609e425b900122d6087479282cb21210086019834f0026008401f80df132a0d444c7834b1336094c25a84b90976015c12d89a1081e268c13c80671c964982033c05505ee355202bc25115023894930403f80660d3c4ca8351131e07c4238803f1342096c02b84b509762a04930405780660d3c4ca8351131e0d2c4cd803f1342096c238825300ae268c53e8499043e12f43cf8a8a80af094c128827907d2445201fcd8b007e26fc31e897c807f11dc0a38c53269900ce012803f13360d141a4898f00ae26544d489d504a6004c00d82510042102425888e31112258c46e92f1137e26e40338d8b1306037c45795f505ee1d248608eb10f3e00ca033c6c10da609444d087dd13ca096c85e405793aa26a423086c10da61204204806713121f24244823b0d12015c4be92410cf21f74a9089bf1f22271a033c9d51352120403389cf0ce6122c02b4067935210244ea84610916548402b89c70cf235ac4df403f804a00fc24089a9090e275423086c10da6019c4c487c904761a244be924113421f741ff8d8d263226fc4708f9112de544c4e34067804a275401f848100ce26a42438461011a25f42058a6e811b2754052808d0cda19cc33e89cf137203062dd9348814b11dc4fc408d93aa26844f2808987fe5402033c025007e12044d48487063a27544c78353241e26e433e805793aa1024a8089e50f86362c4df403f9352009497289d4807319cc4e54025804a0d241a8834d132a00fc4c4899b004200e44208d43148e03e201cc0250692266c1a889a9069a265401d89a3007e262424382530f9256fc470921712de581c69181650fca0f7c20c8038807f26a44cd803b134656344e384a10036008471880fb0d3256244e7862d12f900ee22e83f314dd009601d898f00260944010803f1352009423e847908fe265406f89a113060fec12d90b31f16091406489cf18ea26e2012c0251032015c93040258076263c1298013003609440f9865f06b200949bd80a280af00fc4d4803b131e015c01284a30942266c4d1827913461b2412986d308121fec6d84025807e00ec4c782530026006c12880250f92027c6b04057890600fc4d4898f108253cc4c0883306a626549e884091372128c4c18a871a8d00fe01d898f04a6004c010834b069e11cc421971113ea266c4ca80df097a26e44c184990192268c13c83f71f3500ee4c7825504ae00ec23984b5099500ee01f898307ca26a422f803b10821a1ca9094a1138d00ee4d4803f1306263c1298013003609444e7803b048a027c678879f131900fe01089f5250655c423f955113020e4c214803b939e26a436086d3007e091401d8982807f0f944e7803f13065b7c22f84b111c6239c4448909041202fc4fe89951ac626e43b286a30c6e500c4df8eb1136100fe36086d30077539ca95803e804b273c4c489a909121f244c786c10da600ec01294e7007f1f84aa84025937e260c22f80251342279c08c9726804b004c012836907f604b40b090328077094412982571a3626841fd8a608073273c321897c8067028c678402fa84e2532016c227220600b48728527044e00cc016802f0a9e00e2019c227220600cc1008d84806700b4872802f1e2600cc01d8227220600fc45288a925324ea49eb88170c7a4364060808a807f089c881803b005e3c4c408910f007e3fa403b8057011a06b40e981bf0392436483d903b01820e4ca31810f2196219c141831d074e03ec07e9023001e08a4307815f1bbe4dfa02bc02d21ca00ec1138067220500fe1139103007600b4872802f1e262044887803f27ae174c02b8067a752252c9cd4057805e3c4c01d8227220600b487280571b9e40ec83580ff1f0e06b40e981bf009243640ff907a807f00ec1139103005a4edc872403d988a08ba017c03b005a439411391030dba019c0008d9b21f6158c01787331a2a06cc4a4803d007e3e1c94c903b217e0c3c269953b0bb6443a017c22722061c24382802f2195019e03387852215019e01690e510f242fc01d822722061c146cd90fb0366) (ReplayFast.packedGroup 6 0xb6c0ff48098c6e27da3f4c68f24351f563dc839e8f930144917923f1ac91d4e2308a6e82d305a446a87528f7b38b46b247b3802608ba3c4c6950b8e1f5c0aa85f28eff06740c889e08e434884978413f8b9e065409f92348e2f128c07a822a8e1b24d42b646f78506453a370c471093a0c7a305c47f0d2a1c5c522805110ca13cc37b8d648a2700944e843bf84f20efa0ccc2db1185009637080250332144c305870d14e62a2443987208e1b144c305870d03321dfc3178a6c8eff0664439862f1072288cace89ee8c17182c0128199140e18bc50a475392ea348a305c5130efe18bc0cc877f0c161d4c3c48a748ea707ac26284c30d02231431789730ea51e26305877f0fda00940cc87892ac21ff4016862f10711e26317863313dd1e0624b82351481182e3bf81eb2e62059430586810d320664391862f14e91dfe01289c88ea7544c511460b898a130c48e860a89931f0c26445a3aaae15be2ce95fc8a2715bc4d544c187724e5a25fd44f0d024e92227c7e50dd1009634b844f0d120094355444f8ade26ac34b86f90a26066425f84c50982130c4dd89b3130a16b436e81eb13ae113c46d890f120e168c2b587770e9e26741a189968e471a1c42286ac8a2719b4356856f0a262114502867f14c5144e2898a190cfe2a0a37cc6970e7d15be2b786850df21a5c39146f98df218bc4e4456f8ade26ea39fc6850e4716ec35546eb92c62224a278a5721091ba634b93b889d3053401484e90be11b3e030866a8d931a0436445ed8a02140c35c800d09dd178e27785e08adf15bc2f685e28adf178c2b786638d321b722b7c5ab0bc61bac25f884129e6262c4cb86632a5a1d242b7848b120625bca77953f1391198e0f684c50986261437486628bc71c3436789d70cfa262c2f1897e8d9f1c3437586cf275e4adc05f89d7033212fc3918a23143616b46b847238cfa066425f84c5098607b446388db12d6241c978856d0b5a28fa367c72313ae262c11b86ce8e47280450c81ed0986131433e88c711ce1ba4aa746cf8cfa1b3a390c62f0c8a27ea387c61b0e4a0e92386c6990dd61a0c01287e28d83131426186c08e0f11ec44780d10966035c19e46dd8d0e1b7237cc19913651bae37089c08dd308dc4c246e1833218ec4d946dd90821ab2368c6bb0ab907361d381cc8143011c03880a08adf59a42b746bf848234d20ccc5bd0d7e066436846d589ca563a369c2d1059e154a368c98b0e76275a0e6c7fd039910fe26e843f0f723804b8e874912324bda367c1eb0916118426284c311b22314470896112e612b441188092a2d17f646285fc8d93122c23089ad14ae34fa35fc19913161a6435f87e313811afe0cc898b2296261434081eb0d7e1314261892511b91afe2de89ab0d7e1a643f189c10c4e18f44e48d7312fd1b06a5794c48d7f06644c546b78f7220943a48e008cd321143438d4a8ccb4824131460b898a13043f6860a8333066410046638cfe4e946b1419990820662300c40b14ed17b642086b08bb327b4532952b140906662de86b10332275a2c6c5bd2721066642381990b1a26ac2ec85e30cfa19e450585ed1421178e11d81ed098a130c46c88e10bc517b623085b70d0608ec9c88eb5142917664d5846103da1804227867d0bb205ac4dd85ed13911766244823b0bb11806244823b112a238c11081c10b2917f64b994ee8bdb16dc0f745e3881616522ecc40b1709172e06980d900e200a22cac4612b4516360f684c5098608d434088d9118a221c44a944f046a06d4b0345818d121aaa2bfc40b24b115663e18e0e89af485c44c88e112f2568c40795168333275c0f681990b7a1ac442389ed0ab2135c5324559898a130c33c862711b2299c4b0939129721a2450244d78ab207b43f184d70cb2544caef897314c619f4227455983da131426181190ab229940a484d7140a544c34094ae8ab312fc26284c30cf21f0c2f1454191b256d2269c685257106664eb85bd0a8219b4340867d0cf24e4435586590332134c3a4931512c225bca89857f13f5134e32d85bd09a615622bfca7f1512110450a455993ba27cc4fb84dd2d7d06663dc87c50ab215fc4f9819913ed15feabb938d149515665058199142115060f684c509862364462896112e64aac4038d228a5715640a645138d0219f450544d789ae211c35844d7a726299a269c985138226ec0a4938b0cb2577a265c46125562024ad144b98d3653920bbc35d29f60e8c2088176896f46a47af829f22f912d625a91c70a26476225ac52b0a3e46e2240c48d2a85113e26184c51189110626e868b029223a4114913d0b96172414980d306d61cd42a9443f8d163a7c842811912d64c9c89e443787e60fe41f68ba287c31a1c41a43d78d32064c11743d58ce6244a1e1c96311121a04afa82f72e0d0f0624584610ce612b44078815296a545a179c43305e61afa1d5c47f2d950ea622e96ec834f069ca28439b8c0a18048494159805205640af80d12cb10e5623d82168713110c9324385a126180484c437f86fe0e145b5812d17710e16091812717f10dfe5f58ba5024a3332009c0130fa90dae009887c86b3004c39f433d802629c2199c01312350c7e0098a16862f004c4e9402b802600aa00ac01300290c26009908085eb004c38742f180261c32177c0130dd50bae00986d48327004c0c942cb8026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125c593845b095e23844b7883d0ee6485cafe80e92c0e059441d88e5115a238c46588b108fe1a543f283ff294a2cd41a4926715e209dc3d5825b055a2014aaa95e31acd03ae24b8b271682116c25788e101d61b0458240eb964e2d042548b5f092e116c25788e112de238c4b188cb11624bc45a987c5294a2cd41a4856f01d512a624b845b095e23844b7883d242e57f42ce8e368287042c5938497138a2b0c232814316be0d2c5a084af11c2238c90b896f1112581cafe883b107a589c02f870b16b212a45b0849712de20f43b994f310822c1492b8b530eca20cc3ad85bb0f4a10e421e882d0e3a590a254c02508ca12bc47188890d02383c4e588af289e1cf4056885909511d36b35966c8287042c5938ac308ca125c1a58b41095e238490b896f2bfa1ecc41e410b892e042c0f884770e9a2d7c34495771552050c5b088192bb22cd424f835d24964b4c22b8b0505b20b9442b8b41179a102c22e88e111c60cb492f8b8512de22c4074877302ca20ec3f2926705160a24177828f05d61d241d182592c1d215e4229612828755dc554849706962d04aa78461037a23844718b35242e25bc4b1849f06ba581c41d90c702ca1f941f283e3051249645ac8e1d028621c45a992f10f570d14582474d82161d345b0869524824bf23a6c49706962d0471b954f11c20f0e90b896f13b657f2085cac307862d7c0858b6108f20d14582849706962104419885682170d145828369138a042c1a58b40821700943408469092e07b4adf89cb1c1e23843a6874b05e6485c4b788852c0e20ec41e810b076a1eac385887487872b0c1a28b05092e0f0c43088431682495c5a9863725fa18fc3b28b5904a22d2a430c479158620cc1a5885796a6495c5a043c386921a745b083c3104b0d2c42443c3958619d41a28b0508d2125c1a58b412b7e27ac70788e32e6604643dc83c316b217d42c290c0901310fc5ac47b38b3a38fa360d21725e619361a28b1681d72c9c5a08af10c9a19f40758b528c9b0ffc3e2848b2a0103ae2dd8b2701d62b6ca668aa9125e452c56140eb89160ffc233950f07fe1f1423388b11196258c8429305297a2b0c3a48b5901d604640a4966706fa5554554835504b22c1411d87b301ba11ec470831b088a431a075ce87160a096c0758d668adf483c58283ff0c9a046448a80bf0ade089c578456f88322aa42b787b28c9b0ffc24b955515e212ac2b7c8e112de0d24a628b168a2700943e2805f2c3a497474f896b020a04a442e817d115e507c44144c5912a25cc69196070fca05944cf44c38d0218dc3518b590c7e16ac21f8b4a897f35e4b0296a116bd0e7e1cf8b26885702fcb8042058df613aa012c8ed004a144c33a84c5098656444b9889512661a8c2d1842b11e208146b9898a840b12fc2b7842b0a26009433a88ed098a130cac889330d4616ac326889112e618ac31f94a5146216bc53f8a7314ba480c9188a4f08ca081225fc56f085623c428980250cea23b426284c32b2224cc35185ab03d6231c4b5864d11221b044048d7310ce11b425f88af210a209495d8119017e1ee43a496f325b618ac53f48098ade144c012867511da1314261959112661a8c0f588c712d619344488a350c7e11b425f88af210a4aec51181190f72388451346c18a26009433a88ed098a130cac889330d4622544b985a28adf10ac4788513004a19d447684c50986564449986a3112a25cc42b8d730b462182215c8f5004a144c33a84c5098623b432688912b2224cc404862b0c7e27ec4f785c70ade10ac10381192bbe385c4f9456f91ea00942898675098a130c4769591126618ac4fd88090d4622544b9883d0ade1b0247ac6430a2523c64d58513004a23b426284c32b22238c4b9845f0916545c40784ac91db00942898245135623b424e88ed11e223d4ac289c891eb23c428984c509860094ac88973294a23b412189e92b1a27ea478c62b0a2523b601285130472262a416c68d04ca20b2326c0250a2619d40f584c509861932474c2410c0112fe01281eb098a130c25f417588be08dc0ba8b8491b708dc2449700918b173474a48c3846e4bca3a0c7412535230613291f4917b201c41148ab891249623d9c23b24fd176624e869b0f662132012c0250bb22742106c20d02a61f4c00982bb00ee12e2119c69b056208ca2ecc5d91309214622d95e68bb3176442847c98b06182a3dec47f0f9230c43de8a4490fb063c941887181a6036401446ef8dde1bb46b24829842a10e4ac245d98d1e20a443885d90c7e190c53a89ff02923b3c541867110e629a47c88dc30b8e13142618d8b256e29549b68c8d07fe4e3c51a81ed047e55e4ad145d9aa56190c31f882910e227bc2ec89e102830504ab8477f92e62414b34892a8d83278441d94a50fca27a43bf966e8bb318fc32189ef0ba6131426181ed054a27cc33888d912621b0470b89e3047e0d2c2ec487190ce190c315952b13f521be49a86a290cf18ac54748098c862022431c04d26a5218631b8a2a90af18ac42b4829905218ac4e444418b72110242bc637151120a64148673098a130c42882151f2210e422c87b92b0a208c4b088d903da262a428c637138104de05981df026e010401448298c8625fa0a0c69b0b8e05040a987d31bbe0ac401484fd09711f4e34d85c70d1e07c4116921d0fa60ac422494469027) (q (ReplayFast.packedGroup 6 0xd1c0a1849d08e62c1425e8f292aba10846928b35164e2bc4b3587ef01e1050e203815b1682122c5b083470c9a2d7c34c846102860d343d18af1081212ac471896311ba1f8c5ac440782b62d042458b610c9a2d7c0a18347069a2bc42038aa9299a50fc59a8b5907de2392203c143068a2c5c1a68af102b62d042458b6108c2101c962464d82b62d040a18b6110b219320adc34f02872d840a18b41068e056c5af848b10c22aa4a668021166a2d641f988e58cf23652430c347007209040468ac282b72d045828039048e19cc1228aa91586122c4308b2701131f14044414396c20d1c582846b06962c5c16d815b062e050c5618b530e9e032417f88b512d257d20adcb0506962c5c16d834711ca12ec463815b06a22bc41a58b17068e2cd43fe87ef07ee09e42b7916891cb2d7c1a8834b16c20d1c24e88c72aba2c9c1ea8b35082e3ca421d8290918f4bf45af456faab60a3403c8bfa868f00e456d856f068e2d0411f8b5f29e62c142b78039118e2b6c1a38b41046e2b0ca958b5929ce2c9c3e383ff250602fcab88119047e2d7c420952d0e92548a1a3c34f0ade11cc4638b0511ca2d7cab08845166a1ff41a387ef10662b0c5828b5301ca03247e948e58ade231c56d803904722b0ca9596a0868f231c2b794e7164e54ac5ac87c708c64a0c05f9571023211cc794952d166a1d241ab83ed2a920dec57888cf068e22d4a988b168adf2d844638adb0072125c47288ed168208fc5af9577164e15bc95b8d4f16b115be46388e515b600e44768b41047e2d7cabb8b2708c2125c2b78b3507ce54222b7cb05118e239456d803911da2d0411f8b5f2aee2c9c23084970f8a35fc1ff874f1b1a12ac5a98b5911c2238c2dd8215242e25bc45888cb087610e435895172aae15bca16879f0fca16748d048ed869e2c1423588c711ca21cc5ac834b162e36cca5e48e595b600e45618237168208e45af8847069e1ac45828ac30f3616ec5a980e519fd231e56d8aa9007208ec5a0834b069e2c5c58288ad81de220e3bb881290eb128c548822f030203d2433c68927a212cc02483d789420f5c05992ec90c3362c9a6942f16b202fc5a985af0aaa35c42ed88c882b7056cac448598072091c5548245158608fc56d92b716b221645108b2690b3483c5a9849527d249049a6864f01a20b2c116882d81d21d2e3bb85af298d12fe01c824715520914561952b16b2539c5939571023208fc56d8495241e2d4ca6287770b5e15543bf89731222232c07495890bb6287459a439d8d2a372a19ed4b32979099e2d7855525e603bc3bb922a8237102c35f40eb88ea099c1ae839c807303ac56d803916be198c5b080eb15b600e45af811b15860c5c5a084610d121d2c55484bf160a11ec44784b301ae034419e8333162e128459a880587e21eca25fc74b155203ac56d803916be046c561831716821a641cf8b1709462a4411880f3097d1d2e0758adb00722d7c08d8ac3062e2d044028b60897f03ac56d803916be046c561868905ea2c9c18b8b4109162d8453c8c8711c62d644b186f725e22d4c06c83d70e95046e5b084bf1682046c582803916be03ac56d82ad166a5334554864d02362c144978b2708ea11b4a62877712e6497c1f283f11a3e0d7459a411b80722d7c0758adb02362aa4402d4cd0e970ab459a411b804a1a04245846d03d6271449782ad0c02102c4708d3f09aa26b492f87c10f761d2c179811b0eea56aa25fc34f16c22c140758adb00722d7c47b8b5302871a142dd8a2c8073050c01c847f097d1ece3bb925e898710a41ef439f89161174963403996c219cc0a18039160a0e7c5a084c30c991eae4028e168987215c3d9439f80720d3c58240398ce6050c23584c31682122c3608b532d8a5bb401c954f0f7216ac2d8874911c62d2c4b1839e8d8319cc36044c3828611c425fc63716b2085497e439f9c022d64a698639164e50bc5544143873e050cb6f8ac310862d0424584bf0c6e4bf45ac863f1696385c5a9876524063ac459380bf147912fe245845f01d62b6c498893b12de217ca529517095a180493f8b350fca0f945548def164d0e7e25f8b052dbe0e7c5a98e17126225bca62864c873f2b0c1cf8b60897f2d8456188f716a60e7e0a1869d1092130c498893312de22244b194a5289e421492e8b3502321ee41cf4143828619343d58b6102861dbc5a985af092a1eac5b081431bba1a345ac87672dbe2b0c35189331112589c59384bf2dea2d023d5cac308da5b7c3d58b412dda1eac5a08ac3105a2d4c51c88e30781215e2d787772dcd20b656187ab1682130c402c57307811eae1a7814382862d045828ac309161eac92b8b528f57050c5a0848b160a20145b08ac310661d9423c8b2713d604640968b5904521eaa404c93b10be49fa0a1cb0502862014b888b6082872c140a18ac2900b2b0c47b8b5308d25b7c4028b1706962d0440485b11696122cb6f8ac32d8a27ac01c85df02321d241148b58901311a4b764805adbe2b0c24a94c50eee25cc973888912c616ac2d890851696259440447b3a41e2d4a3d5c63f16951c2e4708961095a20546a446c1a5e24a4470b40eb81d603e458b43b5892e07b490b896f076a2212289c46f06ba347c26244a986ba104468b42ad88c246ba0a1cb5301ca3862085d6070a2657f2075c10b02860d2c5a080eb16c2) (ReplayFast.packedGroup 6 0x4cc27e809303c6266c20987fa8fd349fc58e470d802626049078b3d0ce2066c3218aa11b8605242678a451c2e16bc2aa80bf0e191b0e4848e168c4716bc5a843958b5e2a9210ccb3f168a534c58f407f8c3e04dc03b86230729004e907801300fe34cc10c81438286370a10cc0132dc101feb518013802611ec361868f1a661fa46e181491f221bec10c80d10eda01fc9b687b102665594311407f9a6611ec3478149043203443b68f9128a60aec3e8836b09fa04cc03f95b903c51fa6361868f241e5aec23d819b1b1612cc08c8643153a2a846e68aac8d87004c36b958708861b0c31b8b3f16ba356459246c380261b5cac3844303361fa427e82bb0ca2193c6b688e10d851fa600986d72b0e066c3f487e502664eac15d47e98886348c4bd885f0d87173c31b83c1167d0aee23d814728a61b0a09bc65128cd004e23d82bb042a1a74424819b026e0aec009807728a6188c9a645cf8c6e2d7215dc01300ee11ec15d86d680d7563c9b687e88027483c009806b2d46370c6998143a9fe3e4209bc7df131d01ce56c8ad311ba2b7a009c0e908f6004c03580731b861a3c0a48d331f2208649b680d10eda187a039d20f033604dc34d8d892462062c03988e50b9a173c30f80d10ff60dac4cd41378886532c3f2861f032218dc4a040739b1219441ca406b8d3a212423d819b0dae050c0358073057501ae074861f09721f949a1907d00d63c540df94cb1529004e285869d1092066c2fd899501a2035c009899728a61db409b499b8d721c64279854e932f362c36b4995a69a387436bc63700eb190c553401380260bac879907d00d601d478a90cd0e2a4ce46e3890121b621ac1c786d72181263e9979110931b0d741f1492b925600a24c5c6730cde2d724c4cb3b24fe2c8218cc7f70fea0c62186c30d096d2616ab78bdd1c5e46d24acc8190d36171cb3784b90f9a19ac39287fb04ca501c2ad89588a230ae433544b5896a14424b2c4e7251524ae1b893fe8f6f17343db4911803e173ca2140238322008a437c86f12551db60c789648d870864311c0d1122105660c7861b00e2077a00ad58d0d36483c23d81f10b8e1a3c6c593511a661db418f8ddf0966056400a844900ee19ac311855d0d961b0c3fd41958d36128c90e822f032a03d2193c7ef064d260ea6c8ac0885b0f5455c419b83361a74216897f869e5d52216c19b085a25fc1a1969092ff10b41a1847b042a25fc11f89818c6e2cfa4bfc47b042a066c221497d87aa2b424b2c1850051254631b8aa6929b2b3411e8a9a9293190c54a4947954a08f456b49438c6e2c52216c34f085925065ae8b2507aa2cca49ac49301de1d2a416c87308851f4e0c2813903c115f6014836b226510b623d819b2d220854216823f088718dc56c442d8336483c5698b0f092603bc2be419b868a0d3c221842d241e24d41238a9b154a19c4416958d153e11ec34d921d045a1db4222819503362a9c3e980292b32035c9f48aad04222a743e5811906ae0f9ca74482d890e483c4168aa4841b08342594935954224d40748b0f2b1a2cb4246920f0af924d6ac68b2d0d364874116876d088a2cfc3e982b12b324fa45a287af163d1f4e06880bd0ca60e523d7c3eb1a991db669987d28afb2c3c3a58b3c88875614221842d11ca561c0c5882908f6563434d834d0afa108c09f94e72482051c9a6865101a200a403b86232b920c3c1d1457dab0e062c216876d2b0e56341a6955b085a1a74ac28483031620a434d857d10924a0cb39935e8afb483cb67857d0fbe4cbc8d890ad23020eb45968b1d01122ce23b6c13f028e04dc9a6457d83e61a54941952d1aea15f43b687ae924b18dc599442d885a128cac2869d0686253a216c34d085922eea4793b886531ddc19494c489031fbca5283f712ea25dc46a88bf077610d4240442dab1a0d3cacb958701d25adc4928245156a2ae420487ef294a22ec4ba88e111aa4c6421683ba924b561c0749585090656345968b0f0fde52941fb827912ea25dc46a88bf1da5248e00c800d02bd24764208f8892370a2c4ef4609a4ce0a2c30449198512499a3bcc28707c514ae251877884533ac465f82292df614aa489c34128d5244606b802882fb05f4005d39500151d763b6875d04c5243e3e381272ccd241e25182df08f6239401e871701ea0b2ca2f921c807b060409c803c91fb4c1c4ba48f9808e079a47ac5bb1fb923c621c8ec68adb13442b648ed8806089a472c47b2d0d1ade35b884e918f19cc351929125e10c361558f32860b0c14186845690c3051c0f04859828a035cb9e48558b7a1f8a3abc81b25b91c1e3448706804b00943ab400b804a002a425c0251095213e01289228d6f009442a464d804a213a289c1bf20f912fe8ac911924f5108623b8866880f1a046db437b81ea57ba1b3c0d90ded0d1e71e87f8858f1adc41141438d1e0e52078c40f0a2500e601c83470cc6050a01cc14310320d1c0f9803916be03c4463837b1682091425f8ac3162e539cab89283291a128c163813906ce4f3a1bdc34f01e32d7c0a18039118e03c45a082451586539c59383ff028600e40788b41048a2b0cab8811929ce2c9c582845d091612ac47088e312de232ca8b87e506f61ee4aa8437b88ba0d1c1be8a1d06f6096c59a835515e20624250841907b903c60a1884301e1056e1ae95fa81e3))) (q (ReplayFast.packedGroup 6 0xac34e831b0263000c4c040698d1a3012031c549008e1542001c34500265b7c015819b0006018c3b4813300d2171c0a78251248e50f4b5387d10eee03e488696e724e64e3c4dd40698266000c3b780630056004c0988068826700ac03180030026066c34e88492dba16ccb6e8131ab1a066cb51892502661f941f9853a810f053caf04069833604c42214063800600ac34e806310925b7436b40638abe0da40cd82ed2dc21b5c31b91f509ba0824af0400380265b7c0158369033617ec16f81ad05c60c843f283ef0ba6171c0a7903d069a491c24595690606433412584e50a1609ac8798d890e2a4ce403480fd11f624047f592cf10d6000c20490db2e0200d4031808720fa076478a44e5ad4e5a9427282792d6112e638c942a87df0fbc190c19b05c60b7c00996df005600b425c85c7029e24b49c783210ad604dc30f81df0a72563a2b5c165032215ac2458740864303f47f5869d0b7e0c842d890fc8e831c345ec8461101e2e1225cc19b05be004cb6f802b069a16cc0c584b885c700ac34e831b05c60fbe3f2834d00265b7c0cd830307de56342d943ef8a760fbc49242e380561a7418d82e28ad71a8c4aa893b15be349c56642e383360b7c2b5802b0d3a4a94009884905c616ce4c7844285c7062c171456b80561a74b51831badba212216fc0132dbe066c16f87e50ad65a9216fc19b06361b5c2e3856b05be56342d942df833643f4b7082df0d3616ce07e8feb0c864ed22b5c64307290c6e01586d72dba0c6a181caed10ae2b8a099c18b026e0c0c3b485b90266164c2b5945308ea039c4958445249d15ae06a80fa8a77287c16044b98336187caf6853b07be12e229dc4130971139659785b31661136e39287190aa10b8e3b396df08ea066c09b861f2de213ec14782e31c1a12e64a08910885713ac37d8a5887331f644b243618b8e186403d93b886371a7442442df805a186429d834d220a109c40690da84d71c9423a87fb28561b2c1b083a30bea1df4135947b0a6a0c443d242098732439c26d90c082531a44177402b8026066c01596df02522c7c55d84650c6e2cfc2e3842b126224cc90b8889120a258cb7e8dc10412046455080bf2bc22cf42aa85af24ba2d1423e868d0be6563c26784e50ad61d2425c8ad3132e0b7c489831a89731a340f989a88857385c59e80cd054a2d12094c19b0e82202401580132dbe12e43a081290f56066c70b87b308560a944ca442b95be2d5c1ff84890ed210ac75847b38336385c0668d5915ad04a63a0802b0972171c009819b03e61a6c3d587b3103211f4346866b054a04a4499893b1112217c9068dc110a21fa408c89b1017617ccac7818b1b124e3c2ae87cd0a721c9417187fb26d2078a094c68d08fa07ccb6f819b1c2e0aec3b3818b02511ece3d587410972171c00996df0056066c3d98931126624ec486888910be48346e088510fd204644d880e92bc2362427a884b2c6e2d5a425c5550b5e16923d9c5c70336385cb1b8b570c861da434595e11d622ab409e80d51b1213f427447ab8e8200ac25c801303361eac56388092dbe385c1528abe8f575b7c9408dcd12d6046448495e11c2e2afa3a0c013156e12e4b6f802b03361d0459582a51646215c1a28b0a8e8303343d58b22897308640cd863708b60ffc1a287b316290b0631b8ac0843318dc5924129868a256441a411d8e820b02066d1f5127e5782015c77f00265b7c0cd82ed043226cc4dc802b13761224b2f848911c2238c90b88892172088cb6a920d00be02b4094811d019900ae10c8013033600ac2d88988805726e44d985ab2dbe066c47188892daa48346e080bf023216bc2d88b47154626843b4859125b6062c25c966f2de6155c01540cd8b5e16c406689af109621b24ddc5b115a926e62d88abc936716c4590421980265b7c0cd821909121a8c49d885f2cbe38fc55b4219843210de31f8ad4843326ac0cd80132e1e086421b96a284335b7c35189331276222410c885f1b82171c42887e90e1e26c6ac68a9e8fd3501c3f449ab8c7e2c8221bc1f30ece1a3423e8ddd106a10dc4d4c18b068a256221bc7a3086d268e09689ac8e1f062c34d870f271d10deac684368eff18fc59d42199112258c10c877f158e2d74b138b2a93432af45a496271641255635188931262255459641f583ea570a4cec04700a2077a495c92b01aa00a20f4c1e915822a9c0918b249337258c03941318c6e2cfc58a813116b9265e9798b0e8f1315442a586f109e51dfe99792aa8ebb1ae4279470d8b5e2d5a361c47b096510de1fc842521a50fe6361843707f11b0e21b86c2833f067c0cb80288d87102c1ff8ba087f32e9c2028cbc80ff33d466487c3198900561fc8c648027483c03f819b002a004c3388ad701f20d145894013a41e004c386807f291a00543e687891a66122c0cd86c31b8605240a184cf148a03443b689950efe545c41e87e50ee60c0c30f84fb04ca1d74702499596462b5c26bd27f08b60ffc47384d724be2424afe859d0d451b0e90780130e1a01fc3c4819b0576265436188e6932b190c93f8a9c8577190c552401588f6085400a407f8026483c0cd948d2d461b5c15d807f08860d144c7c63701f22c524a0c925294a1b0c4bc49118c6e2d4203fc0090d2a20640f8869b2462062cac389112c7601fa15dc6950f9e051c15d800d031e) (q (ReplayFast.packedGroup 6 0x35141a68a96896b12d43c98aa711ba25844b7805700725634a528a9e8f272ab433184b5859226e46c5848b096a2ab433e8089153912d642094f308fe4a0ca968d752a7e583443186b10b7a4e7c3c988390a0612d24dec67d25e24a045c649b9954e26f455689b90b7a18ec41c49bd8c4e00e434b86dc93730b243448057272200e24d0c74f13424bc24d9c409095526c63f78baa935f07b4aba49a19c1225a2446c487011115b633b85550b5a15b223dc6770bf90c9e3bb888c843f20fc4bb88bf12ea2354193417d88f60d3c23d8aab06962a94423817d062e2a5410f80f91715087e10f8a9a92ab343ca96447b92aa0d1423d48a18d0617ca23dcaab12aa53cc23d8bc3173e4b945d7447b88f62a82364c46d114111ee5558955069a26844d7867d08c2122c54a8a9708f6102454985592a422a9c3648038935f03e454d447b88f6219c1568a9e934353cc55640eda66203b24aacaab12aa268455249a9887a0b9472249a195422a644d0848b2b7e238c4b192f115592686420817d13422104a9686970d0e1e6c35449a18072268424594ef12f6217c813834916fd268601c848b2a3e56fa2fec5c30bf9255655589a115362a844d48955153126a64d48663155926a654c821f152926865d78b95073e2e7a4aac67d12a905e633e8a7a8017002c0bc43f588d20fd24cfc7ef1fa5265e33f96d482fb2564b0a40edac0e57f4691810501da1fbc0be4995805a201c4059100931f46ec2948f52931310a44a0842692cb31845da44c7898e100c9c1495f8fbe441a4acca9301922a62012c105004925562438a7a863f11ec18f494d82ca1ba24a3c63d16a124c62378df8922724b43cc9604917b0f6c1b181a28ae715cc26648099582358c581416d82da05ac5684347880a2c7a162c2e5058a0d1a3d5c2e512811e5e91c8d648efb2bf46b18aba8edf18b401c470ba5e22b1a265c62d057600e21dad59926c255c21d8c7fd01490bce245966508c20ec41da82f32be90f06230848b07821c2c471896f12c622f4a8b410ba4ba258490b810a8577000c15d4395892e5a62174c46b0679000e321839505d21a6c00184cb2b1a1d0432184a3243a1dbc1d588088edf1a741a5894e899719c43be83a90efa132c3a086430ce21dbc5c7477d8996190c3388913174e12443cb8a128eaf117422d8af889975634174c94905d2251c00142e98c86244c265874100060e5424b86710d464b9c509969912621dcc3f280e9242e581c0b287ab05d224c490b960702ca24ec42f896f0fca1df4504879685d311fc34a8e4505ca4a0cb7581f11032127c93389410eae0a2c8a49551055e0ba4132477d8efa2e44b1c902716fd1eae49d885f1266222454c8d6314122da2265c7410ce20e5424b86a314261eac499893b12c6217c2658a0917350a1e14382d6928f0d2cb484941893e4cda49fc8f715bd24ae55780c91595244e1a580028ecf1174606474b94122f82200c4c708024e0a31cc6371605000e3a587670006251c552869b04862afc370863916a1223607781fe8e971d2c3b38003129a2a6c34d89130dc218e458a41f583ea00a23a5c0030e962232489c243156922364468767047a2522404c8091559223649a8a9490132a7c4048a9887eb358c064888c877f0fd41df48b3892a22ca487c25b05f11d9e3b382ba8fb31ddc2d892e68ecf16bc48787d90ece231c58d490f8fb21d0457b484d8c8618dc5cb474b909a03a43a549018c7e190c5bc47678b5e24043b3952d0f36240487e47678e8219c4351893311121f643b38ab4920b571455a49019086000a43ec49516e51b5634686d485c70144171474b892a1d2a330c49126ad123e205890e82eb123c0ba41a783b2069a266c6711c2d071633084cc826707140994861883a21820c2c18510f907362fd81cc90db13746b4486b8e8200e2050c5390141007611f801c90af117c69f485189122e12266c6530999213e11f97388fd31d0458040038fd2000c42782471549213e3f487410006213c5894809a9664bc2001c55b00051fa62d780028f572ebc5db88c71721000e40480030fd21eac3218b9e8f571eac427c39f16011fa63d5880900061fa4338864307522e2a41ac4872b7d203633888568b8b171442748098c862e745d787e98f561f66338849512bd1ece22e93188f575a443d582472b1a1a6c54d8a9f0f662a92390c4610e411ece1f984870fde1d2ca6280e912ea25ec11688d510be059493447ab8c862a823cbc7ef174d1df6a528b8e8edf1fbcb5247679ac62bda2adc5af16790ba62ad82e8809709d4027804b148900ae5f1802b19051d061a780028e2b2c6c0778ade8b9b559c56f45b3893237e22b5c04709e514ee13582df013d13965679627155d12de34584e70be10c0e181861e87df1f1c62843219d86267a18dc64f27890c3635e927c860717343fd42e185c202f2171d2ff245e20d216fc047008617c2135c06d00e253920cbd3bb291e0f7a047c197011d0946a3c825105424ca2128d0bb053243220d4c0472dfd066e25b830d1e7a0a8c8b5415fa90a1862099c1a91dda072c78440f7ad0203dc0af41318ce619c465a402b88ce11945fb40138a66149c7a040038336004c0158003026604c44968abb168a0944066877e84a3000c59e80132dbe066c70b893112de53141a28b0e84131e5cabf82b48267) (ReplayFast.packedGroup 6 0x250c469803b0072285450c85c715a6285c480814f010e50f43dc8bc710d6286c2438be314064bbc2d88c48943719cc33a8bd692031a2c2e3890107321f462dc91f509ba1f44abf85589433285c5698741182a266e4cd88e2942f1d94b028442942b5a44a17957a928703e4469cb0b026307fc01d88d3026228544398942826327dc0ff813111a62bdc4a18a1711ee18ac31f80391626021c5884a1790e62ad2469c1ff0076234c587823f048a2f3c5e386371831234e098867307822c3a012c05f004a081a098c8d30261285656682391569234e58d8daf128504c60ff803b0262234c11f8239195a539c5f248d3982e30741228a14826307fc01d8a1911a632b4315863f0c6e32ec6598cb9010e32d409884cd0b5e24ecb528bc710be203c98b8be891a7234c50b862b0c6e32dca73877117ce272c6534a19983a18ac31b8c1b00d2306250bc62b19552856a738bce90675c44265466588f220ca2acc2930cc900ee2ac803b142a28145874a158ab207fa500c6c52c49156650085590c862a72509d36112464f22508ca9d04862ada505d345167d281ea268d608ab31564500c03b140228166b989fa940327dc4fd8afd092a1ddca628977117e561c4ffc0e926e925663a096ac8ab325642ac49f98c4e2cfa2acc6430ab22a4a2ecc2bb042f1a4c7b585d9042d25664fe89f925fa1b5c4ac96e093f327e44fec2bb25f927e633a94c512e6258c3218aad08da208c3dc94b913fa2a9a4fac6430c562dba03ac62b10a62f1421f8bca807700ec585803b00ea07fc4fd88d380d2250a0ffc643153501d601d8b1b08c219cc1e08247048a2a6c55a92411b16193c58a9231067a2c3201dc03b00ea07fc469847f042a0862469cab7048a0e7c315886b15f107fe54e88d3073e2be4319886a807701d4595846103fe09144698ab713ea00e401d8af9256e086201dc07505b600ec3f68b1d2cf6294a4fac8292b1a2c9419e8b1c83ff01d44f98b2a80eb01d44fb89f529ce27e412281ff156527e63158637007201a41cf8b0293eb1b5c97e8951057527a622e8ab292a311e43eb95a080eb27d423b80750e8200e44a8821513d2104c2e7846113f125464ff895113e501d623b968d00ea50bc9a682152482193c91885cf1402561c4fc8038940357449ad407593fe01d44a8c2470ab3362c4a84075890e19cc2ac8d8b00e927fe3218aac93fb5b848fa92fc93f3015ca9083f3166527d64fa824513f227dc55949fb8c5600e24fcc245094e565c0ffc2db0eee00ec0ff967b157127d64fa96df078127d656389f5161227de315886a93eb0914243925713d62d5c315863f0c6e046401c8b4f2bc22d724f9c673078127be4b182c693db189401c49e9828e4d343bd80d701a2193c165822d2c3e0772469c247153912361ab848d2cb6234a4f3c49329d920861ab846311c62084465965293cb1a04b3284d52c8a5c02274c68b09d10bee231953d05f5278e3a780c92bae4bc2410c8e111c622144b188208a8319e42a042fba6ee0bea4eec9dd1e464554151911e93c310ec97549df8876045a4eec9dd053a0aa479849dda2f20a6c7ad498f931e2774153829922ed27768a882a12239263e8d19129053a459a14fc9dd053e0a841558f2e853f45dc14f8f588027277c009898e93bf1484296852f1e8527768d18f3b0546459a4edd02d037e3bb24ebcf530a363d2a4eac05109dd274e03d81a2918b304c4628c2693a3335c8d849cf821e4cd2094c75b0251272e1f989ca8bff118c16d85fe93971fbc4e248b38fde124445989732959272616d87ed14a5271e21d8c5a827b0d8c09e94f4938b58444f849bd85b622124cfc0e91105256e31d8ce88c034a14300432b917e1254195421f89221fbc3bb821e877b0ef441d49598fae47d2462c25b181123063ad9267051623049dd487d8f9e2312127c3ff049d1dae3b5812890c70b6c41a95e92c1d012e23f86952a66012a41fc70f2b0d1e0ea4f812d2c411b56014814d0da917fe3bb85fe8ebf256c3d947239196238c3d9429189420a42357c75f0fc115b62459678896b0d74ade43598276052c014417587e605d2127c40918c50936126824f110905f60be8aab096a0d642b683172b1a211ca9f86af16da2ea45df8723297e2f0a357c56d062e0d3c0728359108e54fcac68723155a256455387c30d5e57247e846af933e2a7a2b6caa50ada0d64423953f0d2e1abc5568a93154e52e44b0896f298a0d2c54d46af869653cc6bc89bd01fa4ed454d80e512b21e0c3bb8f6e8adb0d64423953f0d2e1a249e9834b0b1a1abc05f88390b5615b23c9c79b1af115b655393b5153615549b3856c8e471a5c3914359954a211c41f886300720d6434c9731069e215484680e512b21e4c5514359869e2a5424b835900721b8c54c435986b219a4556435990c6211c41f8683155a0d2c23994f301fa03944ac8039276a2a6c3f687771ee60d647b74863907e0d2c18b80391b1627141a7887d10c52716556884712a921f624b887c8b8715543bb85c293831f144dfc467006520fe01c8627154d170e33b87ed0b8652bc41f49bd8d0e211435749b18fda26c24dcc55503da125c23d4863a98626f225ac4b5154115062e185408f2713dc7dc46e38dc653ba25acaab02fa2a943c984b510c600e49c987a32a7d218e245846129de25cc4b192f11532)))) (q (q (ReplayFast.packedGroup 6 0x8e41b4841d069604c4001849303da2b1c55994ef08d60b6c4b9887700660d543dc87c31305099e4da8011047e099ca738d8b2d25099e4da824d8022086cabd401186d20044180423392c225ac90b885d046504fe444813e8467088409fd21703da088c1268024822f11dc20f8117000e3fda08bc41f08ee0d74a4c81dd28de09a4014401186920042080c4890785021e04e81e480d30094b03401180ea0044043881908f2040408b80691461045e1a5811700ea004404394e70886206423c8101124a18dc59f89cb158104ee5048aba82030d742098100810f021c6c5813a810f01d409d814f010e18ac01c834b0efe287caf08b3c8277021c1a58980820306acaee4087810e362c08b808702021224b46801100ea18e4b51898b109e12bc4709217044603a44fd945306d657bc4888a850e1904064f98ade810f129c00880750d3a04ec4fd94530466053c2e3924704ce04fc3458087096e5ae4051818f00e201bc0f089d910920a2c93b810084cf08cc24496df17c6213c257863f11c2238c90b8963044603a41338ac715664bc455f4267911203942e396df2daa57341b5870d05ca02f432986c884671224b6f8be3058218e4b5185cf06d6244425788e111c6485c44482232daa03a405f82328277129c08b807513f6110c0a785c7248e30ac133401180ea004420e89fb027601a44c082ab00ea27ec09d806929ce00441f284890c72117415684ac855701d44fd813b00d2045c221413b80ea0044209841d07ca045c1558147248250bc6c581df0cda0594221835f0276156c449435f90a2118422e8a16855727ec03a8011083a0f94155835f029e077c0b28635143e1dfc0438b3c8c6b2f8c428435f855601d4008841d07ca26045f196bd055b214447181651112077c08c920d05810aae4fd80750022107408b863f08860aac61f8c0f17a230dc47b808718710aae03a811700220f94221814f13f6171c133c4b111c622244b18adf1a921ee4a1e835e827718dc66f4103809a53fa008c11700ea1a740f281e70276052c1568103104a206423c81ab0022063c51693f90d721c74747938682070ab403a81e70296079478a90db020618d41558266855b01d40f381170cde206423c81ab069601d40f3814724660ab45738ab113962ba23add42727f21c742a8466f80ea079434e88250c6a55141454635832227ea156c637180d0a2e5738ae9055a2bd20d5c35d28de07741ac40118356004403c8a0684cf289c88241dd83ee1eaa0c4d6bf063621a2008d387266601e40d593f90022519208bc4a300ea099c1ae818912a6104ca3790210516561491895890cb203cc1ac81dd022e1c5c02293df07410ece1cb83b283c702640f1439990122d42133c4a300ea561451841578efa2cf203ac07506d20d1418040758c5601d41cc81571b16099a1ccc91302af01d415d8bc480eb190c0ab89511b160e6442985b900ea27d21ccc1570732254432189b51b161fa431f8bad07822ef21ccc5c707321a2c3e84157936a5a4c321884d02ae19bc31b83c11791055e31a8bc502ae5a741b4830108f25c44ad0876b2d261f3c159848908ba1d6c14784fb1aa63f6a337c6730cde2f2251fc49f0512263251ec28b1319288605280389433046450c40ff94421ff407f8baa8e4f509c39393028ed71ae435d876a94734c84b444a358d2621ec17a4a31944200e2516ca07266528aea1393f90e4f1c9c30f496592ca318463d8c5e84cf132c15d826716dd288e7e48a22944f01e49704a2380a20e8a510c5fb0761066e037809e8207066ca268102943311a433a820682af16cc0ab49b586d20d2c18043038606186a119c2e527fd055e1b4830100720aec0ca86d7027f171c0ab40f5894604fc21780f52bde08ca4a4c2eb0421250e31f8838927f2ddc5bd805716f920b66c5863d15b1209e3138ad88fd319cc33a8b708b6717ec97e432188de16ca180c62b0005099e41384cb173223dc5e5400380722034469832104ce24d42af8003083a19c423788d300761d043f4882d15be125455781eb08da2b2cb4a82db01920c044b5482d807620b23f4c7410abe000c20e846f29ce210c1a880e51e524c8c5578acb15a203241fb8fb086032174672830084cf203413383208b9f0b0447b85ce84cf234c01d82670fd10c06978846b0e9e0c02442c7390aa11fa63f48741105a2abc49f8aca905b157c41680028fd336bc2214321901a234c4428949128608e44da8abf083a11bca738873028e2d445ab87e908d60cf4598835d03220c824dad42f04721d044568ab2929325244424943928622124a4c8d30e8203e411e88ad1531221640688d30076221456b971115be1d0420e89490b8e1a2c0a780872466078416f818f13692526a62897312c62b2cad38ad8910b00ec4a4430192c225a444288b506aa3f54180490189962eca406c80d0071209e2658bc0901b20344138a1911a5209e406890111a626044138d8b047224d45fa4a1f8e822aec5a288f715f9209e46980f9101b288448088d30076288c4068d8b2af520361228a1f101a3134b8182bb15ae1d0423b8147042202fc56c88271595288e480803b11a6288450f880d189a0f0250fcadf101b0aec0348a1f101a0914b81480d857601a44068c4a944300ec5694a1fa9ce0aea50cc23f01f1240601d8a151201285e31b8ca29203) (q (ReplayFast.packedGroup 6 0x96c17d411793f6006c00e802b022e2b5c11f848904323e443dc8a0316ad045e4fd845d003600740018117047e122410c81491f22370c52287cd009a038c0a180b7016a2c8c1ff965f11c2497c6a9877309f6099415787468433006c4884117803600ac56b401b8036045c00e41c592c225ac48480bb81761a8a08bc637167e11043bf401b822e00ac565800315f21d5c00e82190292006c34981f104462c2440c847f148a034c0bd91af24fe0ffc01c8afb11c2497caf085c7030a354c09d92170ee607142748077280223049798af68447006c08b802b1596088c10c801d0ce61a8c22084ae8447122400187570c91086631c8117803627cc08b848908ba006c00e821913f63f6c0a495e10b8e354c6b693bb0c26185422e91af091225bc41e8773242e088c07488ad0c7e2c449338b2e8433045c00d801d0432238490b92f30489086600186370431091622e8003242e25bc85c81650c6e2d745928b15235e012c05d9517124a1f94b5183c30b725c345774219a4fe2c9208bc01d005618dc56c8441086d006e015801b15fa08fc565401b803600740158637022e2cfa0bfc8ad161d045e2208942803700ac001823f159e007408b8adf0ce6006c1a4888d1599006e11f802b003a000c567811715be1174109869d2c3209b412d83fb003602fc0bf8ad9088226ec05785830307370c4fd417f88ba534c6c689690866529a00dd3af122a2b6408c87cb0036534a09ec01d2a56260208bc23f004f54ac221401d827a19d4013801d01d200ac08b957b15a6156c1ca4157827600a208bc157027a009c08b4157805655ea09ec0271575039e8ef91bb0ad23eea013c02701ce091400e80e90912088c90b88e102fd009e01580e7004e091410c4027803a00ac07e80e7048a19d40158003004e238c473888912124834b6a84e5023202fc56c86a30b5658b44dd40278056039c1228003159e009c0158349159104ee0c1813c81cf0074074802b000655ec2d484890446485c470965f0e95007600e802b2af6039c2ad8abb0cea1a8c499888902ad039e015801d027655ec10c80e700062be459185af096d086633a8acb17b20ea209dd57b155e2acc55f84cd1276217c09d401d805655ec00e8abb022f00ac569867500062c7c57e846306be589c1038b3f023218ac01c95e10efd0076015957b000610b433a801d15962be408b8b0305ca0f0401c8b09054a18fc57f401d885a0db4015957b0006086400e8675078218ac5958039054a26aa10cc003003a08621b6c02b085a55ec1cf8acd08860db456f8765045210da1b6c48b00062b3c22f867503d60d2456489eb2d8a0fec1b689e4885b2acc015957b0b52117400196df085a2adc31b8ac1092600e494a83c107fe49fc2e38ab9158e497c4708d6d03221dcc6a98613118116a60158aae8adb12543ec44d787aa042a080c57324fd007633a927f003a0404470435f910e222490b896f126605362d186a2822f122409689ea81cf19d426b40bba42e25bc2d1402b8c560d7c07381170c5600e441480bb000600ac34d818b27721f940a6870d0ab6122ca8b897312de16bc5808b23157e07ac1229629249227920a6c0e7022e18ac01c869b03164ee43f285c70c3613d4ac380e92b0a31f4241883b12ee216c2d4877710962c4a05dc1170c5600e405d80e7822e18ac01c958701ce171c34d818b0c361a2c387807701f613742dc8e7e81cf171c34d818b0c36128c073870f00ee03cc0a640bb8d36062c9dc85c70c3607cc40c868d280215b4a03813d0e1e01dc05d86d48adb1a6c0c593b903e6171c30d868d1032500439287fb0d96157405d9586896f19d45918b1f019209149498996896b5c4456342e585ca2bf2257c5b115fd126eb848ab6892758d455b44518e4a51120a6c14d2bbd0dee0b283ed06ae1982174c3e926a90b96122817a8303116c17441178302045c01d8637162a2d74160d4c51a6225ca0c0c2c1022e00ec31b8b03162a27ec94180bf2ae204646b9958d167e0b94599403d842600f40c0837b059500f62518717045e04e401e865913bd0b9616d845b07ce1c8c3d98a1d11c61ee44588796858327ec6b9818b058219d431b82e500062c0c5928b3f091649fc93583ff11c22d746a3970112de2d4405f96a32a2e16e434887650fca283a216cab3073e2ad21e1c41920510ede313803886bf35cc01c42e987ce15b2172c2c1048a0b945028b3e85cb09140f580030c4a00e4ac68d7318fa2cb457e8b1f11662c3a156cab7055710b4563428ba98a117424583e712790046553823d15b1000e008869f136a000c00880f5057600e426595971b160a2a07ad5971b160da418096910d3a03d401c83b7048e0a2e3128aa684d311443a3400386d209a41458d8b0006110a145c9b500220da4abd82698076045e251811684cf11744d9415b8826056a098c8fd1b4d045eac289fa800700440988d8b0436000c50a8267047e08f408b8b91176e2ec415d846b120209363e18032822f0044098800304ce051c6c5823f06d22d1459f8afd08d60cf43e18b2d0066104c25a8117101904c6126800384ce09a40088d8b047a0da434e8003060204c45568a99154e0ba454f413189362094498400386d20d2c0018131092650bc1558d2d05150aae20e835109690a2e57d8b390dc62cc2134c0110436158423782670022) (ReplayFast.packedGroup 6 0x135cacb802a802300441a5801109ae006c07984e9023a483c03a8003163e00ec01c958d0d360654257823106cd00ee31684e88023135c00d803b029a07fc015814d023a08f40e28673159e2b34233862d007253144b9896329a6208c00887b923ea190441c414d8ce605346dc8a9a829b071454e403b81e600ec26b801b154218b401c958d07aa2cb2079c4d72d2200aa066c22f06f6284200dc01b158e006c0669711023a10dc54940cd9576006e00d80cd05620aac079814d25f903ce15882ab00722c6c24a803b06d203cc556811d18f2483c947869301a60c0459c933116123dac14189770eee560445f89fe856300ac56f823d086e2ab2066cb45003703341ce9711003627f20a6c907003503ce00d88730e8227b45ae40cd8056566494180cd2d222a8408e920f01a62bf407980390d360654158822d133e2c3a079c0cd0c5a2a82066c01b256e2562015c0f309ae00ac25b86430c6e18ac01c8aa7155a0334b7040f389ae1b5c31582ba805700acb85407581e657ba015c6430056135c03a8aad0c56559c33983c1007225844b58aa10556485c4b78909029a2a52015c02b09ae01d2015c02b0c56156a015c02b096a110c15dc039058e0aea25ac02b096a1332015c02b08861b5a015c4cd00560d1400d402b8c8618ac0158443153513960478870858f0a94b7041ff823a085c3b7402b8c8600ac0ff803b09ca135c2b984952dbe2a4c3bb94c50ada119425b92e712e62a8c2d58963058e5c44556457383fe00ec272802b09ae2a4c553964d0c562ab42adc0392e221262274c4d7154113960ff802b0c5600e4155cd73055500ae0ff862b10d600aa266c17b154100ae0158a99073e2a82180c49d0d2611c49478f6b1252284a0ffc1ff159a07fc26b81c5152a2b3c266886b159653141cf897315a6258c18085cc899b07fc26b84cc83ff03e431581fe89af27dc00d44cd8c5a2a52265c89912f253ba0ffc86b003607fa25bc49913f512d695b801a895f2a8459f87af1659126615d87410035110e435801a886f0d3c00d4431852616e42c9407580ea2a72216cd2d16610fee0778b1a87d301b40d143c387862b2a1eed1e905ee3ef21ccc46304b60e621d4c43b2e090e661ab83e90f0508ae281908d00ee08aa165c2cb045906662aa8198872b1d244314239838a0e5411c8b66872b071401d8b7486f3062c0ef413f827e238a174c35705d103d607a807482631fcc09841ab882606aa1afcd0313b50c7e4208954860b19e4a7b41018cb60402180c1ad10650b966c58a34855711c42ec4255800e0c1210cc699063d085e2388216838b0da4180411d835a132a035c68f00d50406329811c8177206c12a401b838a040400d80bb01f20d2c57b41c5805602ec565410baa4e042a080c0bb0056040411c8aca820302ec00d82e510e62aca05dc2190176071415580030c5608e433a810104722c8c4db84d716ad0aae17282190176071400d868d1086557c3a482391bb203e41a58b1284533884aef85c90fb9071610c80bb05ca071431582390cea00e41af8a192bc104061af8d628177071410c801b05ca00ac0018379017621cc08086c1157d0406339881f10e604041ca82ab0f8a27044b384170072233404a819102320794aaa809d156102ee17281c50b720de42358673058e25ac484896112de006c43982290ec2207c10c802b000602ec43981010556348ca89841709321f9401c91f503221ec41ee437986f2006c172821910e60d2c55f893515690de6172801b10e612d20e2c21905ca006c00183790c7e08e433a8b2107322d3c0e2925c873308e442197110d1a557c5a387491bb10e569408ab686f3006c17288732e1d099612d87312175086600d8351072a08641d4846300360b94439802b14360e6413287c5250225844b3896f119a2b24201825b2aaa0de408c84350862278ca778ad72bc200e2132c2650433006c1a8801b05ca21cc0159711224e039442182190d1a11cc00195351f320f0e12d8ac8875300ac10c43998056006c1728873155d0e56015843686db0dac913802885cb18e400d82e50c6e00ac0018ad9164a0bec4c58b5d250225844b7846303da125c4e083d51a4600e459987e50322105c24c83dd06960d544de8b1485f711c4ab8928310860d4408c80bf2a5a3ca457787492a922cca172c0030056006c31b8ad9164a2b04b6f823905ca5c445ae81c525010b9656082392dbe0e6444489330c461a8a132c02b15bd09165678ac92a922b4210cc003159d04f61a88c0a820304045674117a872506c0f3410184722ada013c46b25e252f466a401d87da343200dc02715fa007400d8027022e086409e81490c5600e46e184cf048a04045a242458ce2291405f855b10dd0866013898083070d24636413d8036009c59e4117804e006c00e8b3d022e2d1435089810292453c05f8d71099e060a08bc027027904062ad88c6804f0914080823f0432009c08b4245804e006c580411780062be2080c02700562b2a013c027047e045c0018101043315cc244823f2cbd040611f8573091208fc41a826711a60d245724027804e045c015800302022b3a013c11713f600ac001869d159e0ffc0138adf2d2a1d3c39087c512c2259c566896f119a086412283d515a2588c1e14245832225f210cc2192c31009e01580270039088e1f98cc08433))) (q (ReplayFast.packedGroup 6 0xc3d183490306188456e4185aa5607e43de803b0096009c01c81e5031e06440c28267049e16fc009426785ae55441a4958b0529093e0018839270e31da0fcd2832ae254ac127952d1c5a07e40ed879b0aa5093e01380392ae204e4a95928303f2076c12784fd10e2182c3d1855283f34a0c05f95710272566401d804b004e00e42be80b32b0e09bc0ea809d03860aac2459551038b070c3dc81c52c32000c58381f911c6099a0e2c1c5095a07e447142ab800630f41118fee84df4a0cacc9571027215f405b952b0d2a20640f881e527da093e2a887c90a9d091e001895b19e5058ea968d7508fe1a5401d802700724f9c6e18009ab1600240b18e110c3e583495f42458006322c6528d8d1941090e2c19158847f000c668929519cd089e01581c5091612b447188b11196089c11ec7a30025089e0018c9b19a2089c63b423980061f7c4e84231ab161f843d685050c3d08ae39a853f0a8a187c6e1942b0fea1f82111c003192a59fc66341ff800623120fcc003119622c45948b07044e2bca0e2c0032cc5070e001824f198e100c637418780062d320c1c0031936311c4568cb082ff000c59483ff168505160018ce907fe334201dc34f007504760018b2916862cdc1f3811c8277000c5948b1916862d8c59b967716b504760018b2916c62cdc1828b5a81b3000c58c932d15b903367028262807700ec05dc689004e019c01c403b868a00ea01ec34d084500ee0018b2916322d0c22d848707fe4b12013c0272aee0332013c03d030e009c09d803b007a2cac02b8b25088218bc590403b81b201d4013c03d01b21a2401d85fb023a04ec0bf8c830306122c0e281f909462a4405d87ed028a545c93d8973274e01344b194bd1ade08ac01381c30bea25943dc8c851b1e332a013c027191107e660686e31845071661494cd044654820c1c48916562c8c3718af882ff00f40e2413b807a2c7a08ec0d9007a00ec38392b702764adc08e413b959e2c8c592848b135d047660f8cc31372331205dc69910e900f601e834b007500f6b8480bb023a119c3e2813b00762cb4569814d007a19f459e413baa2627044ba86790cfa23545c48cdf19ba11043178cda823b03640fc80bbae120364a668ad303fe1f1401d80d9093e02ec3449513138225cc33e88b1119604740a492b7275e02fc09d8c9111da0d24635411d8f8a544c4b98963260a1d2446588b1138219e424b94cd023a05fc64985bb19ee02fc476818282771cfc09d8659256107fe01d80d9093e2d1405dc68903e211fca9594f300ea21044d480bb1aea1abca9641f980762cb45a283ed0a563434569411d88ce483c3138c3b023a33b20abc1ed0a8103660018b2901b2055a0c6c46709565404325882082af5c2401540f39e363f647f9403b807603ccabb8b0b01e655dc01d8157030f21cc0c3415782ae07e40c6846101e655dc01d8a2916390636079957700762c7a0abc1f9103e03ccabb803b163e06342308057164635145928ae502ae4eba0fcc0f32aee00ec59581c5aa56061a0c6c0f32aee00ec595818d15f2268405f93af030d0636079957700764adc0c3c627164905369e68822827b000c5a18b5513422c1a07ac00316c503366c580cc81e700ec313803f00ff000c6c58b5a807f000c594403b8c4e00ec079803f062e05340a49709195100ee03f813d007501fe2fd803f007603cca66831701ea207c1b487fd0fda189c0a681490fbe01fc66f8c931dae17fa0bfcc930dc633b20a6c6890d3249ec47884b281eb00fc01d80f3062e533434c881f06d209bc95b88e5002e061c165807701ea04f6233947c81eb17ec3fe87df00fe1fb4855860323b903ce0018b192e1200ec0018b4310e64cc44b98d5f16b5022e285808a80775c2401f80f3062e00ea079c00301ea2d8a01fd709027a21cc413803f027a11c44238f2910e603cc0a68b151a5a2cca09ecad3027a05fa09dd3af042a052409d8871031a077c03789e082ff05fc57e41578426034c20c922902ad053633c89c0827b03cc90792b7027a33b433e89c0827b03cc33c92b706d2207c03f89be807f04f40018add000621cc1b480f3103e335c2338003007e2d6a09ec003187a03cc23387c5006619e433e8cf319de11043178ce8823b19f401940f58006189ca958b5a81e75c2401d80f3163600ec079847101ea211c794811d186a1ddc174813c823b11c44238f2907f60d3c69689c9191d03d600188730c4e3442079c87301e6189c58a40f3aae211c44218f29250654b41a8839d0e92046405f836901e6091456540f383da11c44218f292ae235d41c3881903e24a0ca96830b08ae120c1ce971110e610b407985c305f503ce6968afa81b321cc066c0030c4e2d6a03ac8411c2100ee5a2952b13f100ae5a1800389ae00ac0018247047e129cacb8a95007600e424c958d0d3603d454f8a9d07ce033454d819500ea08c406c9599122a1bdc5568119060a2a9a066c02b0006091c26b84a7007600e424c80f5153a08fc54a958d153e0f9c3a0875f153100ee26b85b280235c2401c40038022135c01581f92b2e158424e82430c5600e43a0958d0d36000c0668a9e803702640f240118036135c008803b01e600ac08e8a110686000a08ec02b0ac20da408e8a9281e700ac07981c50ac2047640f82ad2b1a1dba079c02b16ca0b0411c403b8022) (q (ReplayFast.packedGroup 6 0x28cc7f344439e2206fc83b44418ca2512a21dc40b086f300407c8c56802b102c00a442d931a130a1d1c3a306ba109a1cdc39b232d0fee82481fb1f3d0fbe21c920086bf0fbc4c28bdd138507268c4919b0aca3eaa0dacd0306be07240da8ef2818b19e406243e18df60f821f7c98507de14942868f4c87df3d0c28c91b687ab11846a243c78fda10244e243c18ca641021c3c13727210516375814486f710241b3437782ca10244284367891648f21add52100710d0e50680388667563418b4329893e182218bc63300710c2e2308850860b1a1c44e4301809a4ba217fc125099108ce34085d30cb217cc119951a85f71e0464c42f98c7a070a174c1ab1fed0b56234953705fd0b363348acc858f21b432d938a83970b1c0e981cb1dd50b1e77b81c9205d0b06015823b038505a60b482bb869608f20b4c03f02d207fc10b82131a4208fa0b4c03f047e085c109803b02d2070a156c46305b6096c1bb82f882d309140b44217855a35cc10b80030d361b8418b82b18c7a088a156c3170072009c155c63303850a5631980028523483cad7426f8bd20d6a0bfc02b02fe0fcc11f417f84de070c0bf83e5028e00ac20481c507ca0a541488213095203e411e429186ba0a4214ac35d07ca5d54148d58911de3c3c0748277065208f20a3c027028e025401c415b86ba056c148426f881600aa034c97312f2532c4448963113252e403442678a8a011c278424f857a066a118c52711d6247c11842478c0643aa0bec49f0fee28f2001c00302f909160018bec8487000c4e6423f80062cda11ec003163108e60018b548463000c323422b800616d2114c00319cd089e0018d008447000c5ad421580063412109c00315b907fe0018b0683f3000c56241c580062bca0e1c003155506c60018d088313000c67d4185892e1bac4b988951a4608843f2894c8307053c3eb85f282e305c40c1829d212a180c8c84183a2c6180c84541718e86448a0b1c7df0f6d05262898f14828b238c474414389161152070c0e102e104fe3449241001104f634b84d282771a649768ddf066504e640d881d04c504be344877a822f08dc24581eb0d02599490b896f2c0e57f469195570c0e167c46c4103846e1224340845f13e2214409f88e081131a0404440bb8cf60ffc05d40d3846e05ea05dc237134502460488c250f8630a2048c7c507dd002605d800880d701ac6bd91a5101e47e2035c7b9100e35ec40a91a6801300ec01380390012034c081806b025e000c048958d19c2045c11c412f9f22370c38885450e8a27640a1409180060b343ef8cd722be444409782d5012104be16682d3025d045e16a84228207009c01c957125061bbca9581d5020635d4115816282071bbc3c88d65045608c2069c0270072040c08b806b01a604ec00187df19ae444441c863b16b5045e00480270072045c0a481e703be064439c8422822f009c01c8009022e56340c581e505a2108a08bc0030206335c3ef806b001200ec888873903864fd4b0c915f03fe088c244824504b600fa081c009036201ae3cf8009804e00e4004811700d6040c0ec81db02721a3c7c885c7042a4ebc6e182df08761bec9b684ef2aca172c30f41398006045c08181db00d60f9400487df19ae04e48fd8247027a33446848d010916363209ec52d0a4e47bc8e68243008e5072081c06b004e00e40a280d382923e449d78dc30206084c0ef891501a61db2035c117001200ec0138039030605249d78dc309c601ac11480bf027a14e44ec413d83be0644211834900062d8c09e8b188307000c09c8117001200ec01380390fbe335c0a2809d0846506cac6915f012244420a2c0030012335c3ef8139004e00e408b803b23f6051409dd58d18fa04ea0a2c00319ae1f7c1f281451ed244440c8841903be50e45129618828b000c5948b4316c62d6c6198d8c822f009c01c8145022e060c0a1c68f0292171c9d782df02861f4c0f0818f10e1060e001813900121f7c66b8239102e47ea08bc145027200240138039013a070c08b88290471045e0018027007200ec0a2809d022e070c09c8009025e0524035809517da46ca0a2c00302720024013803903ca079c0c8814919c208e209cc009109104be00181c30fbe335c89590d701235864b2a803e801300ec01380390d2a11fcab892832a5607e404881d7025e00246ba412faae202440ed81d72a5607e43de9283017e04e401d847f004e00e40a295a110e2562c097958d0d36561c03b8302825f56843dc83e5005604bc113823d10710516ab8809103b654ac0fc87bd250600ec025847f0d2a2064013803903e20eac7229587016a00ac0978423078e08f4001883919e231da097c419047a20e411f409183f254acab88027007202446ba952d0dea04bc0ea8230825f00ec0488d752a5a1d24a95958b0f7207e43de9283017e55c408c8e112c1a16fc95f8183025e05120c1c0031b2e33a464d952319a10246a9581f90f7a55c409c803b250611fc013803901225634ac3818b07561d94ad088712c7601dc3d18188812307e494180bf2ae2566401d804b08fe06140ea80910386028c7ec82ab2c1a122c0e295a081234a0cacc9571027206140488029016e00ec43883ab03aa54ac0fc86951032009c01c8183049e5544ac58504849f187cb1d95508307009c01c81f1030650043ff83de8307) (ReplayFast.packedGroup 6 0xa36423953e82ab061c2af821b1072055459787ef2212348c01c89790d2e171c44c960702ca1ba430d830d0e4a50ac2714155843620e40c3810104ee2384146821b107209dc470888715fe2c8459d902715d612bc08c81550f7e2af2152c34515fd0a3693f8b3a84ef125c90b896f2c0e20eca89826582ca0992080c187043620e408088952c0e05944b984972a2620ec132c44f007104060c3855f043620e44448d63157a258c9788101242e238418f82ed03621a3c0f8821b1072362c669927f19d611c49e988731c8a000c05b86331a0e1a5c2e386ce820304044b192f1169d040610d88391112358c55e855f030e11fc40c821b1072581c0b2868f03e254ac001899125ea00e459786970b8e1ba43fb866b10820402127c13f157906260c4896f157a19ec67c95170fca1fb43f78039165e1a5c2e386e91ada067462042459996589c67c4243823252ac1bf422988161184479803882f312240bc421f8ca25c620fcc92b15ad06d60da8002834f15a42b3905682ff03942928f888263180c87740d98fda102c1b3407981b204c415f83cd00f20adca31875b08ce061c34b8441005d05a611d8241155d059e31e8b3e82b713bcb9f84ec8287513c6694131857a076405381d90a120afc031824e82532d2431e8aa282431f7c4ca40d98bd60362085c7fd29c200b206cc2bf0216154406c83cd04ee05941f2812102520852090c3cd0ffa036415f810b0aa253840908839005904a6098822882431a6415f810b0aa203641e6827702ca0f943f180390c4e04c4671410b879a076415e961b0f1d036615f83cd0a16119c15e81a681a3027c05380710a9101a602f88590076009c9a6803901a21db4430405f848607e40ad8213043e017c11f80d906d2042c340846d048a5294aec80688217017c0b440d980be07e411f803f01b2549c07a40d9903e049202fc0d90bf6017c094821f02b6084c0fc8243024200fc08580f5028607fc239803f082a1d340e24143869e017a06cc05f043e056c01c87ed05760c7406c412180be04a419041038fda271202fc1f90056117c0ad8213091205fc10f824314ee271492f885111c2238c3f387eb242e2224afe805f04ca0a3407a926b09aa215c0a18103289e1cf43e080ad02ce048435b428d84ca088c0ad8213043e05fc01581f914ee238490b95fd01d225bc22f885102ca497c3b989c50fca272c11f81290d1a230c2d185a1047a43f487992671bba4eec2dc835684cb05fc01581f9043e29dc471888902b6084c4e5823f0252436c2e98b81096a104c0e14129843e056c10981f9051a00ac0bf848908be0a94132803f051a05fc0ad8213005612240fc845f043e12b4470896f242e21244e5951324be581c11f80390ee605940be834506ae1d94094426583f2087c146817f02b6084c015848908be0994152d5f3047909960fc821f051a05fc0ad82130056122422f84ad11c62224b13822324d603d41b488e112de544c1a483450f3e1e8c01c81c503fe0d5c152954704ca061a146c2bb02b6084c07c821f82b65d542b2815b0426087c11e88ad03fd087e4bf815b843e07e40ad802b08be05fcac6835a843f0a340adc1f902b600fc23282bb069e0d440ff81c504b653144b988b112c654bc92e853f2e2203d20adc34b093a08f424a94c512ea25dc46a88bf02b60f9420e840f0836070c11f8245038a09e41df83bb256a059421a8039064a538a0adc23d298a25cc4b1815b08de12740fc84bd10860d4407a821f0d0211b43ea882282b70d941a58351043e56340ad82ab0071087e0e2823d043e08fa1b2c11903f2103c20d838f047e09140b4849110761a0423689731112258c10595f50976071411f834b069e08f42b781ff04f20bdc8904357aeaa07fc0fc802b147608e216ac84118fd0b06423820082c706443fa83652772058a0b4c0f5024b0494160834f2e22070c0ff81690696539c20e80e50a7e0d4411f823d038a09e412283f71f3655a47d7416983fe5c4411c8473108608fc01f816908c607e429f8351038a096c1cc82230d1a557c41887490f7254e446788b52a620aea160c125038612dc146c02b03f2117c0bf823f090a0914ab64125851a049407a8213005605040fc845f035a253c11f83f1055b00ac1228366828318cc322863d0072061c0a08222824b15b407a828d2e220d2c1a78125047e08f40ff8169007e14fc0fc835707d6048c1a882ad038904966d7847306965c4411f8239047a084c1118217093a0d3c33b81f901ca12f4b3a81ff024a03242b781c505b60b5413c87491eea0e4c417428d835a086c2b982c101ea15f4ad7834b073a54b46ba81691a8655c4a5180172a760d442fc828d038a1e5478b457d8696086c12280d88ae715b4160c23f035a0b04aec456d908603d22b2c31d0575051e20981468ac31af4ba4455b94024f7a2a0c2352b3914fe11c80c903f1149617695cc8a27159495493ad0455143655e8b4902362cea271c4e30bc5141e59f8241158113a692c8ac689c71784028971489af1fbc5f844cda78e1ab20f4c7df02ba07a49979052899302d401444c388ba141c25644b58056088c25a81f9025a00fa25bd4e7001108c62ee8230896b05fc0fc861d044512ce0d98567093112be2088936893302bc79b96711e55119e233852f0a5a14547a6446793ae14cc28e91ce88ab))))) (q (q (q (ReplayFast.packedGroup 6 0x4a607c802b007e017c00481c307fa116c24584ad11c225bca8b87e524be1dcc90b8123042606f4afe823f01d22464af786f705061392091c1ff047a03e4015803f00be00240e183fd0ebd042e07c802b090e00fc02f800903860ff422d82131ba257ca07cc34b047a03e40ff82db00be085c193821281f30d2c11e805f042e084c01f8069073a03d408592810cfa08e414880f882170d2c6d9823c82034a3400440f18c8a03660a2818701b2040418b40d981b203c441c4101830e0a3408540d9830e057406c40f18d3205fc19240d981b2061c091818915a9036656a8143030e048c09480f10202036455e82450cfe358c6db82aa8287050c5a341298246040406c8abd0252101c5a74129964203c6078810b82fe04a2078cad502160c8406c8abd01e2061c422814319fa061c422817f177a567437c8d0682172b54080818702fe036455e8b2f02160464a278179108a05520bcc179030d042e0858ad5165e061c0bf80d9157a5c543eb818502ab57645de4101830e0554080866915a904060808b21110e25bc4448d23098a537a0aac187108e061c0f9953f033e04040f981ed02aa3084091817f06420afa0aac1230202221c90b8889030e036455e8991030a055466741f3833e048c080888901b22af40f693451886055466641ed833e048c080888919a60554624419f830e0576423815c831b5a7c15e415d830e1a6439f834f01b25734b0a412382fe2a8a080c0d9157a58ac0c3836902fe0364080824302ba048c3ef86c72071048e1b4817f01b205740c38243108e53ccb8895cd01ca3df2080c18701b22af4232888b119a221c90b817f031a35e408694f32e221ee41a88003080a048c1be866902021e6c16a410181b22af4080825b05f63042080cc5518e20404601418d830e1a0c4238887242e352c624817f177a061c42389912a7e341a0bfc17f069e2bfa0bfc187031a036455e81eb0696067c0bf88391ae65334b98943f00722cbc0b2862707da1fc42468cae82ff0d4457582ed030e063406c817f2aa657320bfc19f0806096c0c6818702fe0da41a882ed1f06105c085419f830e06340cf883903da05fe17680d90d2e313c0bf41ed9072063459083210215067e0c6849d2aba2c820c6c0d9108e017a0c4c6f90575036606c81891072085c59d4189828a0d2c588821701f22b520bcd53f02150556aec84c5165d051606c8b3a822f351c21983f481b303640a2848b031a5c8a06cc1890fca051406c848b031a061c57f8ad5115a07b45888155157a1a04b32811705e6485c4b78039165e57f4b03883d0d2e03a42cf81650ee6499c46c93bb0b8105560c3818d028a2b5406c8aff02f22d1c0f98b212aee2a8c0aa80d9193a05140de8b2f085e061cabb8d8b05ca21ec114819f147d07ce06c814502aa32740c68187094e0da40048aa3192e07cc5a44189831a036457f839f1622128c0c38699045e1fbc3f68b2f033a00e20a2c155169d03ae20880ea81b30554245818d030e2d3c23080d9028a2a8c4978c9714f22af45a488e112de07cc56a8707031107ce2458a7911c225bc1fe85f71a460994428414581b20da40aa8b4f0916063401d926b157903660a28b2f07e6061c59080d92aee2af40c68a7711c225bc1a28189a98a2c420a2c18716420364abb8abd08ea05545a78461091606341ae84131a3e234206ccb2105da063455180d9028a2b5415280f9162105160aa8b4f091606340c384a703122af40a2850c831311d40aa8b4f08c206340c388670e0e2cbc4028b1081b305545a78461031a036401c4155830e055422e94f315fd05560c38841067a07cc343848b031a055423c892d060a4a6c3e782af168e2b545a4855503da085407c86770bfa2cbc5888039095205f41bb8aea82ab061ca79833d03e6129c0c38189027e000c5a38ad50c7a05545a44189ab9a2c8455e848b031a0ffc93f8a2f2e020624470433d830e1a1c42086650b7654940c6803902f62c820f9c18d030e0cf4941959907ae2cbc08587ef005a01d4a79959925061a640f9868710320eac0719423016e184219ec18d030e0cf41b280e52b9a24721b2d4f3030d0cf60c385bb0e76061a127c68726f1089e3f68038842b06340c384a72bb2272c127800283632584a5c418d830e20e434c81b1299a2cbc36e818c836348ec0c381b10cc620e20d8c839031a2cbcac6848b094e06c46c58039001253bc921818712f6219c42f8459095506c641c818d165e56340d88699299a1cfc00180390c522d220d8c1b1042a015c113418d830e20e434c818d17fa2d3c19e8b49287e0d5e3d187e2831b20e434c818d2aee362c192863d16910c9639f8002863f116c3f7848b063d06362538009164212141f9832500062ef490787c5031a2e4a192c45b0fde12145a7831f8f8a0ef215fd4e1034a1ff461690ae857b0af4408880723f90af68fd880b240d0aaea798c8482870c7c0aa81870abe086c41c82ab0286000c15e86970b8e35b444382be863f05540c3855f043620e45a7867d0556050c00182bd0d2e171c0c28d6d157a25849408d8b16410afe10d8839108a24b464f8abd0cfe36dc59042bd843620e415dd59d0071050e24b821b107221ccab08417157a19fc15d803929de25cc4bc88891132581c0b281e10232053cb7e81428577086c41c8185169d0aae10d88390216) (q (ReplayFast.packedGroup 6 0x7dc0ec88190d0e11f49c893690a7a187a061c237163e04b4232867f03d6082c2ea895c8157002c2e982bf045e0b64129867f0012076c1f28ad308be17740558acf0186082c2ed888b1ef223341be83c329e61f7a061c22f057e0b6412980110012076c2b481f9159e174c21187c70c4e00e434b94f301731f7c0b19069041241b2055c5dd045e0afc16c82530cfe0044004841315a202ac0fc85d329e652cc03940ab95a6117c2e9820b0c4e224401c896d0d2e4dec03940a98882186a005c0b903b6174c15f822f05b20044049800903b2189c01c869700163ddc0fc80a901c22b3a054cac908262b44515904704f20d14566400b807202e4008822f023e04ac09681fb0bbe3ed40548f8d049207647bf8093035a2b24567841328a62b44515836b1f3a02ac13d800a81730afc008809303b208dc19e86270072030c09681fb0bbe2c7c6ae8f7f1ab63ed4209838d28a608741c1818914560dac7b68f9d017209e422b8339161d030e0ed82bf03b2004411782d904a6189c01c8237134e0cf4049800920623ddc06380c3060a104c0c48a2b02e605bc823864d04fa23ec15690550a7a1ac40d3879920b50c1600486970ba600440ed8b1f01c31f1c82e937b0fbd004611782bf05ca004403880a300121a0c16f85c705f1004616c822f057e076c18280e1064a06e41a387a100210b96148819c80230b941aa8253002206760ce8ad886ab41640fd8fb285cb0b941488bd4868f0afc1178327864e084c558833d846e2ba2193c21315910c960ec81db064a1e9c17c432580120b640ed804702b60be2190c04705e613b2182c1d90012110464082f885f70bec11b96b285f706743e18ac685f3099401c42f38d061b6a177c6970882151c1c340c5818a2b7a16cc009045e076c16c82e9007209942db81bd104d0ba637c800885b3002416c86f900710b96148819c85b3002415f81db04ca16dc0de862703390afe09f8008845f00240ec942301d21a64117848309460afc7ec82d907ca1a64a6680210dba35bc33682e505d22bd46ca8aee85d30ba4062848116650ba62408b3885cb2b8c58d80c516290b660ec800928461a64a66822f094603a45748b2d09022c3a15fc1d900121a6411784a32ba2508a123c24720e90aee1f2952085631fb41b342af8a161cca115c50b04550ab628584f881b314a406c42ab8a4e0362041c08301b10a962d680d8852318ec06c428d8a460362141c52f01b1099e31880d884cb18bc06c425b8a3e0362122c51d01b1090e28d80d8847f146406c423d8a2e036211cc51501b108d628780d8845314cc06c42238a62036210ac52d01b1084e39880d882830504221415388260ba209dc153027504066f8810083ff148c28941f388ee25220f6c1ad0801060e34681828397049417741c58de2099a012c46d0049070e9ee96e5002506f622095de836b1bc44ea41af8a4203620afd3b90b8e057a0cfc73f001106765608237167d062659682371571061e34b84cc82ff1acc9c841798c1e18542c3407d8e5201f434b92ac82d3102c1a3415d88162cf20aac16915a608d455d4127808e049a0a3c06d261e4be40d1413383ce04cc0014145835e07040e5414383be06d20a0c1cf03763c02009c0130aa60362094c5671ff5049e97f83e109dd04963438008800f001c4938ec90aea3c1a091c4f701b1047634c800882230c6c085c4d3001103e62dd80088183002434280c081eb2bbc57a805715d1005600a840d08120fdc5d34015802a2e0a03fc55108ce0362034c07b26e5012e0e48fa50ac63e9a01fc54d06be0362015c96501b1004626880d8801300ac004803f0386017c0088008807f051c02f402b8056017c004807f007e03d411f94a512e6258c31e95a7038601a40ff402b807e03d411f800900be00aca5289731b16258c46e8222807f017c34a80092482070c008cd8b0561002607c80110446017c00482f88023004402580f500be00fc33e920f047100fe008804b01ea042c01f87c500be34cc07c802b255625844b794c5091653bc11e81950071042e07c805f0056002401f82131ba2483c6ab867d0471012e02f80f90012070c0a0801102160d1411e401181f200ac01f801101f200ac091803f00be00240e183fd08b6047440f81430222012c34d83670fca04940ce93b88097044407c802b007e017c00481c307fa116c2458123023a050c25688e112de485c025847f0d2a20640ff81f10426348caab81bd2bfa581c3f28773047e03a40b29639025207144d4825b1df642ca088c0f9005600fc02f800903860ff422d848b024604740a184ad11c622c4470896f242e11fc40c81ff03e2088c09382131a46555c0de95fd076a452494195710fca1dcc11f80e9022202fc24f963908ae071416c890e824f00fc07c805f005600240e1812707fa116c2458123023a050c25688e31196207c0ff84a306ce1f94092819d0f8e123caaa83550ef207120a1cdd12b32065208ec0f900be00ac00481c3007e03d40a18223192e049c6e8958d0239050e07a80f90056122c01f805f0012070c1fe845b028605940a284ad11c2485cb038213033a0ab20a2c05f01f200ac00481c3007e3744ac6831f047d050e09180f900be00240a18df71ba1050e02f80f501f200ac24581ff007e00240e183fd08b612b426188e1047225bca8b87e52cde) (ReplayFast.packedGroup 6 0xf24a09416f82de43820ccc4a7157e04fc001823b15ad04b609f8ab2824f09dc4704123870a180c1cd41099e1206fc837402d805a073c0dd8f02817f16f416a4091812208240e6834f017e03bc3bb822f0eee03bc24b82a5298d02fe0e6820906962c4c15280bf06960d3c57b820916261d3c1a88ae3039a002442381090f361e8410991f6821302fc1a5834f15ee0824589874f0012211c084879523d904261a5835115c607340048847021102fe1a58209039a00244238351017e2b8c5898b1b054a35e43ca879b0213084c8f340bf8122125c10d8209039a0d3c1a580bf16ae2c2438a8108817f0d2c048821b01fa08240e6800908e635e43c287950f3603bc3bb901f20360a341119013024e3ba2048c209039a00241a7834b06a2024405f812315922b5c56f82a50eee35e43c287950f36084c8f04123892a00246c1866901d22d5c58481098eee0a940cc40bf80120b3458d4091801202fc4cc8ae316262bdc566867d0e9e0a942aa846b042e360c4828ab501d223242b881eb0122240c485949105ba243444888b90f52169c2d2820b05fa1dd409185d7021209742e240bf80121ddc05f8d8301d204b4152822f90262c02096c0091b0603a43bb84951106531c58040bf80122b5c565867d0e9e0a942aa846b05b6024455793d3017e237a048c74f0cfa04b445b809084130024423955283ef19e412640d181a2004a0ecc2db13ce0cac44b4145828a219400941cd858200220d8cad915be2b5c55782ff1595069e3588008831316149a7809b253d04c63448027294200e2096c4692ab1047e2048a6e82070fec14c8fa8811f002434b8039011e27e2048c0c90e9e15c2047c0911576002434b80390d322b4c0818aa1023e2d14a89926f011d047e00486970072210410082648207002434c8ad30d2e150401c409180121a5c01c80270c662a82047c0090d2e00e432c80271576421492e87b9163e053c45040898c3e14f41c3400b8012002c160800b083a076c00481d9108e1ac42dd80e101121ab4692865906424d8c3c988470d621f7c04740898016002442386b1083a1a1c34187df0112023e3d08847057902260ec800b0012211c0708d24801700240ed80910112002c34b873f0205002e0488089008e028c038800b001207640ed80390ea2047c39f85bb0cb204b4098408983b6002400580910312023c04441898d064d8c32c84410b8e1ab49ee879d02f5023e36e88410d2e1ac49ee87a102f50226048822f011e002c15f800903b2076c04484130312019c098418983b60afc005808f045e0224209809100120764063813180724f743fe8750812308bc047800b057e00240ec81db040216f4420844101224d8c044841302621cacae4802d070e089a044c7df0e562f5461d8c51184a122c0444091801216f422082011082024c04c822f011e002c0ec81db0a7202a401c87510ac21ff4359841306ea2284048413197aa30ec0988c2e830704dca5041319336261a048c091026241e20bdc0ab21d608d487041738556085486f416f835e43d20abd0e705564412096c5610d62104c27888410ab650f208fc56109dd040e023815a8157090c15590dc811f023c05593dd011e002c15f81d907ca040c3f287fd0ac2104c93b8039048e124c10980108207002c0ec8751007102ae047800903b202ac070d4a1018f194409b948f190102ae3d182ee811f002c15f800903b60f9404780390402210405580c7039a0f940818bf302f6104c5f740c788c20ac2055c201108200e40d68abb168a54446c8846d092e2cfc341823310a9023e0ed81d90012024c047869700160afc1f2858d26f6194409b87e501562aec56088ab158d02ae4e28b3f168a35b40d84011938a2ba2005c2bf001207640ed822f0022024c00580ab011e2b0455780c395761a5c2c6937b026e2b1c3f28d191a4502ae01c82bf045e002c00882d90012076c12985bd0aaa1ac40558841158d02ae2208abb155e118433e815700662b043dc88a0811f1a0c054958e8017002c01c822f01562b4c22f82ba80170044049800903b2076c054800b0d06563a005c009057e08bc16c800b01ca02aca79819d011e104c5698ad1090a0314564408f857e08bc0ce8009002202ac16c800b01ca02fc5678423293a023c448896d00e502ae15f822f002200240ec80ab033a0edc2de9391070e1a1c3f280b881531a5c4a28539015102ae008809305b208bc15f800903b61a0c05580392726150cac740ab8d0602ac341823704a619fc4a28441023e031c2f98b1f08da1f5c5a2400b857e08bc16c82530cfe0044049800903b2076c00589450a7211046408039018608dc08f8b1f01c2031c0c1846d168903860708038823f08dc129867f08ca031c070c6270339031e35884410d0617cc3dc803310822d12061c22f03b2002415f82d904a60044049800b128a14e40ed8441190200e456986b103d615544208adf091611eca8c819d12e61a0ca8e400b857e08bc008800903b6002c0ce8683015717c432c8854801702ac15f822f05b2094c33f81eb002200240ec84970016104c0c487ef01720edc3438697272214f441d861b0aaa52c205cc497046e49c45a2400b81560afc005822f05b2094c008800908460edc11b8b1f0f8e04b42e981db0d2e030c064856915fa02e4047c0990126076c047837106d6))) (q (ReplayFast.packedGroup 6 0xb6401388492b420b8a02fc06103221fdc309860d257e005c006879f002600d40ef805f0b0e1624033ccf70011017e88c84ef0576179a008cac900222ac201ac0351d3608a469b40358506085469d402780121a5c01a805f06ae002401387de80bf00244208035801254fc01a8413025a1f7a01ad3fd03220382013c05f00cd008e09d811b15ae05f455f845f027e129c0138b23001200d45ab847913962cc401183e502ba10240018aed0ee212a45a88b130cf655cc1038119108253cc7fb929d160209641ca402382fa2afc08d8ad7004e2c8c4e58b3108be04fc24489b700120d9c15895a3055a1f9401c88e111c6485c4b7827711122d4433d9481135a5c04001812b015a008c0768b12806b05f455f813f02362b5c24484a7004e2c8c4e58127166205742048aed095203ac5898035160105f60138b23001255dc001813f02362b5c205812716ae05f447095a308ba08320bec02716460024abb80030816049c5ab881902362b5c09f95d916620d74ace803908ee07c490b896f2c0e57f4a8b955702ca03a43f2877310fa06040ee8941147e0b9c0be832905d60a3c91681ca8303046c56b813f242e0e74afe4127827e046c56b8489001249642ca812716a104fe25380271646046c56b800904a608ecabb8002804f046c56b800901222cf401382370331009e0488b3d02362b5c004813f004e2d4209fc0910012060455f813f0709060608d8ad701222cf40c080bb16a10606004811b15ae02440138b3c8237046c09dc0911679046e09d8039052a04ec01c811b16460024a668181166104ee08d8b232b1a2cc41f3821916ae04ec115800284335634598811b1646002410c8b1318fa14ac0018abf0482088208dc0090d321b74004811b000655dc55f845f299a2cc41f9835b045731f41be411b82362afc6c589468237122c1158b570236244c5a8422b8482129c40f815d16ae1a04245845f001226b435f885702322d443dc9715056200e2110c60100050866004828b041b53cc580413b801224bc3d78abf18f22d4434480390b8e04ec21c820d27a104ee344821925da04ecb2e927a830b1c141158917055d05d6004801d0072024457e817504422a6409f8ab304de0614581800905fa0c7c56589cb01762bec57c837b15ee21045848d2b29790dee18f8acb0952008c57087e506f50c7e00494cd235e2bea17ec009046e2b2c63e8af7298a25cc420896311ba2c220c2c09115fa00241108a99027e2acc00e80390d06171c0c2823705f906160ba80091082007401c809104422a64004813f1566171c3418b09030a0bf65658d6f107d08860488afd02ea007401c8221073e08ec565958d15f6090455980091b162be418f82fc873f18f4581422182ea002411082fd90822c22110c09115fa122c2058009003a00e434b9259160621540784175803a00e400481752a7e2c0a0bac09115fa05d4584968d003a00e400494bd12c225bc31e8a99027e2acc2458e4d046e2b2cac694a515f505d600e8039001204b634394a0821b54fc0044027824e49fa012c8470011007600e809115f900760138b090012015c5818683003a2b2c6b78264803b54644bc889912e622240138b0900ae122c3f6801d094e264c00488ff153204fc5598681046e088401294ca804f007457c802715f654644bc8899021a2b2cb198a990ee2189c581410d801253342108a99141a2aca013c3f305fa007457c84a7001204fc6c58a990c522c0a00ec027161218cc54c801d15fa002409f8ab3073e2bec0ba86631595009e00e8afd0012122c319962f025a2a6200ec009021a18cc54c80271566119400e8b090d0236440a68acb299a2bea00ec63315320024ab0866915f60074565410d80121ee43e2810d16110e7e559839f141a2a621cfc009299a034c56540c996ae2b1c0648b08873b03bc589439b81de2ad411b8b0e807755dc01d43998916484ca8b438f944613ca099c3a1035204ca1c6c97100550dfe004957700060dfc11d8d8b167e0024abb83858c7a000a1c1c7c315bd0dfe004957700060234416437d96ae1d4c5894377a2960022046c08d00110dd6342935c86e3470436691de85230a4456c436b86d63d0412291b486d7036411a8f4a86cb5004a64435f8d4e1b3a1a7c59d18cd0d2e4ea85e7068f1ae415d8017257d0cf61d18428865723dc5a2432589121afa190d7090ece5482182d2e30bd60f6a17fd0871dfa0a6c84742fd84de548215bc2b705b90b6e16d824304523d3a16ec697284e00bc64042db9eb209148ea42d98f3e004a166c2cd1e8a0aac7ac42cd81b208a48e041c98f3e01fa094c013139e04ca025c1c90252012a15dc6bb09ce1572137c45f13d1017e02f8685018e07ae0788002818f017c0c88413018e07920b7c1570d4e05cc0b740b98172067202fc13500bd041e3278651020d04d63448008820f4d2c30c4035906a0b6c471846d03d622244b18877289e22bc84294b9006a041c09a87bb04dd0ab675689f0854b5b8c87a428d8b32166c804427d8b7a0022066c2b5019909ee7af82ab1e9109e613c900f0556405a13cc2350486404212ed69f00d50936013803884931ed43fc424782f6014447c421f809a00fa07dcc59043e1a5c2c396b4816702cc9a1819501f508ce34b8f06845f1ae42824217813a002a109d365055d082e00684f08413) (q (ReplayFast.packedGroup 6 0x43fc1cd90648127010c02082e3005e075c1ad82ef03de017c0058027073a028cab182dd24b60114049889f072a0e0c057919922e6418c152826a81270bbc0e8861902da50dc0bf817a808700bc02f800b00da59cc038809300de561c0138043046a05ec13c90a1043a0a42021c72d015609e402182ab213602a48b640438556460a020c02f00be002c0d680f301320104021802724a207840818107209a412c44f82ab209d041e2fd81870e5a041c30b8231101646320c3c219030e185c8c181c521a1061e0c39183113e461a0c3c1a9113e1e740c341a9843243548d385dd1f52135a081c00b01e6010c0f08041043202640138045005e017c2fd81ad0352509c30b889f03f6090c123823102064b64135c2990bba2f7a081c26b02060942135c5dd15dd091e40b821921c247141aa916f075e2ae2121c243054e0aac82f9047075e2b9a121d06720920ebc14c8ae683f7086412381fb207e0aac82241fba5b2090c0fd90b5046242ea123cf9305563e32121c247226a090c89b4247855617748ab83af17e1090e15083af17b507162ee8091033906a63d0800b0086010410c8099004e00bc02f8247102e05fe8db90611f6e17740fd8bdf07ee2fc2083d183232208c482640f384fa028a040c3971055017e0e881cf041a171c13582df06da041c051402f83a200bc106826b128900be023802f0dfe1b9c0bf402f838a07440d0804700160204017913b224642dc02f8027073a3f6405180f30eda0b2c0379083222e02a610e82a10151017e0e881a1038a00bc89d810b035220448a0402f83a20684267800b005e017c121810b035220448ca4243899e07440d0800b00be4344023839d1fb2028c3b682cb200601bc849821d22c60a74564402f838a07440d08047102e43ac0178027073a3f64051876d0596405c03790a1043a45c414c80a9875a2ffa017c817038a07440d0800b0126150c08580a905de06a40ea8191005e0e848eb9061048645c2142c5851f9203541ba424386de0a64b9a41a1808e01c40d042398c9a229414240b781be039405b835a846b187c38c81d1060506be0d78215048506be11a8239035e46da11ac23523750e760078017014508d611a91ce8487090c15591b4873717740ce43838ac6008a179c6f102fd0b660e782f3006a003c28842d795762b1c56084891c9908b62e3836c83b70b5c1a48e14838f08340f7893905ca031e08c83290fca049410680c700e701ccb908ad2832b07540ed81d10086065411681c72cae0582008ce130021075e3cc81a68297104c0eb814b03b60ca4186817f05b10bee17d838303390e660e885e482db0e6411c816c8733461411a918e872b47040d791de84bb1414a47825c849f0e142e381d505e500261278008809f013c004401b80360022063c0c700110dd61ba8008807700ec004435f86be002216ec2dd00110e1e6a88008856f0adc004416f82de002207dc0fb001102a60548008826304c40044385ae360022061c0c30011022604480088313062400440bf817e00221becc8100110dee47a800885e70bcc004436da6c60022119c233001101f603e8008837b06f4004413d827a00220a3c147001109de13b800886c74a7c004435ba69e00221acc8a10011061e0c3800882b7056c00441ef83de002216ac2d500110d5e271800886530e1c004431faa4a002217ec58100110b1e163800882ff05fc00442ef88820022171c3c100110b866b78008825f04bc00442018402002203ac07500110b0642a80088577163400442b5897e0022156c6dd00110a56375800880430084004428f8e5e0022145cc75001109be639800884db5c540044259989e0022129d3d1001108aea6680088443508c0044219a4f60022106d393001108263598008840f4d2400441e3a6f600220eec7e30011074e953800883a31a5c00441cf8d0600220e5c841001107062db800883331ab400441978d5600220c1c6a900110606352800882fb1a14004416d835e460a087c7ed073101260878209009213220b1d32f12bd05762ed819c827f01c49b94123807206943fe8122824f1fb40b6909882132ba456485f715c900ae2a7802a818b031408481d1024d04ee4478008826f05c41538299211d04b65468d291a79042608480c52e5104ae00692e8824f3bcc0e08108820f0754b0b40cd80ee4b02062c1cf0102074c084408782ea008c6b1870a809f009c0c8827d070d006e0c8802704fa21043c6801b0582021c0f783df0fee1fd43f28447299a04f42c681e5012a0f0407e86550cda024c0548353056a0334027830f060e594438081610f720ecc24180c504a210dc7078af4818b09f40f782c1033a031c56480c515a5031e160827d03de067405c80c2809f009c0c881e5012602541ef87f70fea0ad4170836d06b20d8c02783ef07b1013e424869702c6021c013819119b2031c02781e2818f4224013827d03de5334a75826d2c6203f418785911272401c011839b0096220456440878322021c013c0c70f46009a063c10d0322049c00481312942060c0ef81e5020e031c3fb968b257d049e0c880e181c20022075c22901b2471a013c1a70322009c07581e5020e04669c8800881db0a0c11c81af1e7d03ae0c882ef0011017e8c881c52305009e0c88027032e1064005402783224eec02f83df082e278409b838703be) (ReplayFast.packedGroup 6 0x4610b827d027a08340c8805900263f2403f861700f2062c1f281d703de0734018804119e20042020c02309664c6a018c3e504fa04f4177820d05aa07bc0e68329271e064403c80590062004c3ef8fc9083e010476f8f9f1f260a6c008405984fa0e1a020c80b102e010413e872d00fe3f4c0e587df29a20e4420f8413284e03b2018c27d039a06b47d6821700fe004c0838ee11f82202c7e7811b0ffa075c30b860d09fa3f1c7c080590116509c2118fa12d560a8c018828525a9022e14b82c300631b647ca803101164ea44a582af0e120adc7d0411b842e3b840d683a707a20f3c20984191f023e8484480592bfe0a8c7ca88a900624ea40454107902209f47d6821700fe201c7e28fc30396085c99784130ffa185c0a581de820b4cbc4fc862715822d74599845f0299040e3ae92ac81db3e8c7718fc31ef63e5c384859705521b7c10940eb8ffa1c7c3fc87b507b1039e3cf818281b304d415d40ad84ee2382041c1ef0499017636180e30431013602680510431016e77c82ab1df9014e029822901b239c2029cd3b055634ba01bc40d2615006e3f68bb2800f112438980b280030004122801a8003006c00080070506474200dc001000e006c7a78f551ece1e1c2cc8f608037001c000801b1e9e3d5411e8f588037006c111823f23a9006e8ef825b23a1001e00087a105b5000600084cf009e0b32000c0e7000e040c07593bb020e046c8bb824b00b600dc14b808303660a7c764805300ba5cac13690651f7e14048468759229a532438190a7203a006c00083b9020a02b411c4037a77645dc0be80370506477c2ba80ed0002049484680390c0a429a092c0370bf60744335860f214e0ee412b88a7272a502c4039065245e47ca08dc10701ce001c08180372dca4b0c00696c7046615d4106410781ce03e408d80ea81cf001c08180eb006e039c8e0810702370a0c8de41078f3a472a073c5ed03a2039c0ad800f001a4afc15c86b909d617941ab41039d5e39dc378830881d7001c7a28f590de21c6c07584d909dd03ae0be871b0de2350401b96e525860e940e8800d1dce13c411985751eaa060c3c381b6800f00dc39682291e8a350410a8f5510223d8c9178ef1020605f42ba80ed2776000479780eb0bf60744003866b0366183c2608efe82071bec10284ef001e00342f682b9073103b60be857506c903ae01c908d0c0a3bfa073c34b2231031e28185010d72082a05bc21505063d72059c429131a109a055c03525d201fa051c1d1039e171c05140a981d609ea051c35f0331025e58f8d9115a502565668b0f16362c54244857e81270e1c0d74061835e50cc0324035806a04ac9614035811217b403085c703a2073c01a866b068e13bc4ea800d05b1022643f84eb037213b435c84d900fd02060be85910b1e1e4432d818280cb03b41b5405f82aa0b22027c79f0f42069a020c80b1f5d00be0e8819705de1524104830d0c31002e0e8819f0016001404e809709de13b4117824e803745dc80e832323e1002e005800500360b3c020401b8036001404e809705d2093c1a8802f03161e8c070404183a2010404e82ad04b9010e1728156808302740e885c706da075445d402f8016001404e817b057e0b9200dc005070e0d440e88197013a05bc177883f041a07bc172400b85a6001601780430082001403282ab00361cb404c81d1032e049402f800b2342467c95086fd009e572200dc01b03a2065c09282e303ae0d6c17781ef00be002c0d68091004607fc2b1808105f602240c880c6811317ec16e872d0462205c0089051235645744c7408181320744918938f2b0e5724059940c80371cb42a484fb0132069c0e88197024a19540f7805f001649e449c861725421f7ca1581e10dfa0e5c055801a80cb00140218041005e002c0328081102e433a040c0810e5a152427d80990e5a07440cb81250cae195417181d706b6069c0f7805f0016008c40b804b016e024417d880b2316463495087df2856185c37e91ad00360252040c09905c6075c1ad800b2b0e02cc0118817009501960028043008200bc17781ef02e620fc0488326800b010c020802f05de07bc02f8089012646dc8708005107e0244172400583ae470405191350dca4384005918703a2065c0928655034e07bc02f85fb035a0264054861703c2427440a91c30fbe02041b480ab22de0a641d680051136097c13082ed016e3eca002c0651146506413f8005063a086c10e80fd202102ae00581e10e4e06ac7f640a9801602a48c340a38016461c05186170153203c8e240a38016461c0f0915d102a470a049c04300820e1a044c043008200bc049838701320b8c0eb835b0112024405195870166046c073856306e1028e17181d706b6008c0e8800b00be07bc0cb81250152075c05580a2815302a437e92a1234102ae00581d522ba071a054d0f502ba478a044c5490132017c0058091011243d402791a103a2065c09281ef0c2e57240f08195018d013e0d3800b03a2065c092865503de064404a804f00363fb4081919e8113069c00580910a9213ec04c81d1032e049432a82e303ae0d6c0f7805f0152075404480ab0fea006c7f680f30e02040e04081530fbd03ce13182b304d1006e4e3801b02a6290c0b040ab83aa002c04881d1032e04940f7805f2b9206540e340a98016494401180a38ac6)))) (q (q (ReplayFast.packedGroup 6 0x15602f8cf080a7042c005404583a257dc27e813903e900160058297000a07040be871b0a6e1bcc13185572412026c1b14005801613d414b805300e214e40229683000a4ab435c804d04e1014e00581c1052e004c26f84e11242033c033404d86220c3c535400b80160a5c8b280a88017013402a805309ea0a5c054800b014d02a60268055012e004a029d3bb27ba5324846803900a602a430282ab04523d1a02ac7a12dca07440be80e6809b0a5c9fb8097052e013402a86ff01732484033408584a6017a02ac29703424eec24c80b902fa0462026c29703424eec04284990e92015410a82831a7a02ec05f94c9009902fe14181a1042a34f43cc80fa817705e484640b9a9924234026c04d007101962a58064816f05f409c92ad04c600642ab933e815f3f2409940a985fe18147ae917b0536455a051c17d032d02760da8210812f09f400080f903d5020e136936d051d00d6009803500fd01e613e800100f2000c04981d71fb901e60b480970002017c09d8083007209f403c809903b901e604b800100be08649418083007201e43ef932f1246402c84b816b104d025e03c827d000204740ee81e301260ddc0b481e8810701e413e8001017e0aec1068135010656341fc81e88107000404140798002109403c958d01070aec09a805e80f301e400080390106017c08e86330125020e041827d06ed020e10c813b012e020c000842900721ce414b83e504fa0804161878d013a4cbc07b87df02ea028c1ee80ae8147028c7e6859d1ee1028e05191ff0b3a4092051c2f70ace45548ad86d9030902760ee82c700060266047823b0641025e00083490851024e0008087833e000a041c799040101ce2ce900280d716642d0900480b703bc571405780fa4ab403d83e280871144a8a807e80670a4c0794011aa42043c204931a8003016c04380330002093400881cd0132010c0be82e100ae125ca89896f0c4e2cfc0ce96650125015e569805715b1010e0118097010e19f404c801100661ce413e809d00263f2404181cd00d6000412687ed00e608ac02181048133021c00880330e7209f404e8013039a073c26e82e10046025c569848b0dc60d345654097810e00cc24b86e301270d340ba40878066004439c827d013a004c0418001049a07345638b45091653bc313897316ba22244b181cf09ba0b8456f8237069a021a019c011039a020c0198b4500020934563845f1a8a2bd2019c09300460004126801104fa19f404b84610132028c11b82ef00ae00cc4e08ac10f722adc0a783588147360404b4099812e020c008827d039a0f5407a8ac9023a077204bc011039a09f404781dd13f1024e00881cd0126023c0cf409381461184008817d05c2020c13e81cd01261a0404b95190fda25cc4f780728127024c0088001049a09f43138ac1029e06f204bc0a308c20044041827d039a08dc04c809701e9028e008817d05c2020c000824d039a2b1c56f8b45078e2bd204bc4090561024e008817d05c2020c000824d039a024c5638adf168a034c5954093812e0004126801102fa0b842458093155e58bc5674093812e0044049827d01320004126849a813308dc21f4097802205f41708001049a073404b8aba812700440be82e10106000412681cd01262aec5a28b3f2a222b4a049c01102fa0b840418001049a073407a84090fda01cc4e2808b8c4e2b02041c01100f3072c100406b802209f404e888480b7000401c405380b608a417f404d850602dc10a86051df900f601181750e9e03245638adf168a19fc46d403b8636065a018c38700fd009e032830100fd004617c800183a2067c0188011000207c409a8083020200ec15a804d0aee028a000c011006201e4275820510fe009c18682bd00d60094000842b007900060088027006201e4275830d037244641bc800103f200c40088079040a21fc15e80250396456488c81b900a626540ef818b05f50006018801100f2081443f802709d60c3415e8025039606e4b5a8001004605d43a78ac701162d1203cc0790219022e4e58b3880f31e8c10640539dc208a47e04043883e076a018c0790062004402187a30151010e01887a300f20044029813101c2062c048804280f31e84018c053002200c403c8065258652140f78011004e0744177832902b20794b45841f286d01e60088031113e024a018c013006206ba029c1cf0b8e17bc008802703a2014c25c815e80a700440e88079055a014a03cc22d071a0e12029c22d029e073c2e385ef1402004401381d10a0a4afc0298013002e063c1b080f906e64dbc36894008083125c997804110ae00ba020cb5d165602ec563402f89d22b02008c27d041a04f4008802f03ce0794020861700b2004c02896ff00d5010603f854b00a20bca017c27d05de069c04c800b09ea0df40c8879f005d00c627a800a802304f413e820d042e00441948031045601641868013133a13ca018c27d05aa083410b801103be53440d3814b05de074408c8655027a0b8c0eb81ef006209f419487e5041a0b540f781cd033a01cc05c80c2806300c4b28820e80634cbc011816321f2159c7c2401184fa04f410b8059002207bc1a680e5069201fc30b818b02ca008c018890503f207640ba4011827a09f4106821700b2004c7e4807f0c2e01e40c582d503de073400888032dfe265498d82fb13b9) (q (ReplayFast.packedGroup 6 0x3c04681350012025c00095cf00e24f8421e833f0f1a0c7c09f4015800e000421c800f00e24f82007c001003a000c04680d900b5001e06c8033002a0064031808d0012025c0008007001e10a426380470f160cdc01280eb089a027c03f4025917a10b2007c009068a00cc00a801d011a04d404b800108ee4f840078025034600fe80595e4804b0d7423b800103e2002404b842d066e01bc197400f88ee07c42b0800f05d607cc0bb80e317a6087a007c00f003e0b12003c0d90066005400c801d011a07c400480970002573c198833514724d0c21680530ac20094214838128260e2c70e8393071e001c01f40258012025c81084db049100560f88009012e000421c84450892127c4c4801506720cec0234019801a036400e808d0012025c00083452c1a012400c8e1d004a10a42638289085a1d8c075804704921cd40214019803a00241a2960d026a0064006800112ad012600e8009068a5834006801901b200040468a3907d2007404b800100fe1e243c58e1d08520122031c09700c60722019c03900020074001808d0065018e3cf80d90002025c031854903361e3403e40258002009203ec08d0002586c1f495cf003a0024045926707120d1424f856107b24e242b58e1d085101ce54b8ac904762ba2014c001152e2b2469c8ae8803b025c0d380770052013c0e8807500120d1404b8799063600740008095152e1374078401d8002025c3cc831b014201f40e880390cb60624524801c8053013c03b81d1007200241a280970cb601ccaf7808d000201fc053961b07d21d54014819b034e1e341c480810039025607a80388117025c0008427002a011a040c00900020f943b1801480ef025c17e4073811a04d404b80012b9e01cc0d3879f00fe033403b93430b2501ce04680012b9e5a1403a80970f321e5412c81d101a2010c03f8759288a13740c6406f85023aaa035c039000200ca02dc1a50189009621380150245002604880088043073c2e3853a8013016c01280090042059a004c097004a023402d8001006e0474004806b156a1d4c563406b80b6122c000803704821afc22f84ad11c225bc03594c5162901ae02d8241004a122c000803708be12b4470896f11c6047404b800900d600e414a94c5163501ae506805a80cf2834045405b804a02340008aa1152e2a4c54d845f023d009604b81a70f3e025c0d3802501fa0004033800300d61e3402d805f06fe04d409d842903da065c06b830f008e074406895ed0072028478b810880b7025c0d3806700d6000400181cb004a01cc02d8ad315be1d4c566405b81fa016c03780811aee3f7c71c8427079e0f141e582551cb902060778b0e80df0cb425880ad00dd016e21b805b065901ce0008003004a103421d406f81de0252035c097034e00941a94067812e069c3cc8097034e067c0e880390cbe1974012800106360dec1a9972b06260c1c907805f00d61ff41e9940f04a2019c54b406b80be2882019c427002a1ff40194067ab3a344c6004053842251d421489c6809b4b8c93c4049898e011e023918f00d64672023c28d00e6464a022c1d105f100ee01d8097214900ee2d581a680635004957400b80f6402a002c00b000a025c0184033834a049a005c17d00020a5c02480332c36002c95e8119028e0882019c297000200cc00580052c360fa401c809106a6483c02f803b252e1d4201dc2970002012400580a700764af40488353241e017c3b48005008a0134535805300de4f02022c2970002012400580a700764af40488353241e017c3b48005008e066c033972b00a500ee02480450e6a1cdc054403383a20a5c00080490145002e14b8001009205f408c800b00020a5c024817d040d002e00082970092002c022817d0f2a00ea005c0050016000414b961b07d20124053854900c64fcc26f8039006621e405c400b852e0004b0d80a7009200141f2800b01020d143cc879f0f1a1ad42a48063084e137426f93f303fa027c8a1849f24ce0cfc22982e7063200e42e880670b12007600e8a37011d020614b80010092069a029ce611cba166c41b40498382029a022c545014d00ce0b88033054e0a8483f9116806700cc09b82990c0645c2019d13b0c06421a005c4bb034d0016019800b0382001429b8080800b00cc005804509be012427d8729000901260be82630aae10c2002c0010016024414b80450342001478b8429084e080c26e84df00660a2c3ed84e1038205f40248fdd26ba02dc39284ff05e201542508193016501260058091052e000402281a1000a3c5c213842906ba014c10184dd09be00cc14587db09c215e4149872509fe012400f85d10b0e04744e980b31236111407e80bc8093000414b8f170852014c101802905e201242c3811d00a9012621381150226278419e4045801600cc0e981c105c500ce14b8001017e002c00080bb0136011400281c1052e0d4c00984dd09be15ec2c582b300661ad43d287250e5213fc0e58f1700a61f6c2138429093e02cc024833d089611dca82833e81770a5c00080bb017f01c49e040bb81360014005826f021601f425d8f16815305f42ac409b801614dc38d81c102fa156429b81c10dda0442022c0450016070418a811080a704b43338a8b053638ea022c29703420014005853702fa070406d80d509be15ec02285eb01ba014c08e80910002) (ReplayFast.packedGroup 5 0x14005841100120b3c16881d102861b4c03f892300a2040a005c11d0cbe19743278425025e11dc1c0815104a6002c17a80b528260d24252400b823a005cb068341094a003a004c009059e0012004c009001a00540058013008a1374001802d03a2089a006c0150016074432f865d0cb6193c3fe83cb078a002403f8013006253242288017001a137400180050822069c3c681410032003c03c4019803216747eb81bf1dc9006683981bf1e1900260e8818100160be40e080090005005616880048023074418b400b809e0744008800b09ba0be2008c11d03a206941e8844d0072193c008818100fe01ec4e9900b003e017402f80a48023002c08e81d1034a0f4400882bc8017074408e864f0cb217c4005802a8023004404b807e8023074408e844d0df613bc29a81a6801300240a4400f8cbe19740654009837600ea003cb3f154e28345604005812200740278019000e025c000803300be0014004800f03a204f410680930252051449c400f80120014019804f012e003c00a807e801f001c000803300be01ac07f4009800a001c000803300be025cae78009001e00543c68024801f00cc00080090072001c02f83b0801300cc000961b000a001c02f804f03a2008404995a5270201b40268026800b00241a2800f006600640038001027a00e401480050d8a10a4213835d0012127c02f804f012e0b8c0cf8e750312004402b8751228601fa008c019000e0004019800f027a0014362804f012e02c473a842700be010c1e78e611cba01542ce859b0a721e34876400f800e00cc0e58097001e008c10681dd0072023c5f180108047003c000800307ca001c019805f0396008c0ba803d03620b5c08b832a8067000408e809300660ccc21340338182001c0e58009003204741608001012600dc00780e50046235c04b81e90f32012c4e780ae804f013c00c809700024fc403f4025934a0d3c22a401d812e069a00cc001014e001c0048097034e0b8c027807f002600d40cf81d10a06031c00b800d068a1e6406f92da801f0d1400440078012001c1a2800e800f00740038001014e000c04b847f08ee006401a92c300c2099c04481b5010600e200cc01d000e000405381350031003e00e81352d1e003a00cc00d012e00d4055806503860744073400f8002001c053801d012e00d49618061004e0272003c0070002003c214847700120d1400e81352d1d001e000800f084e10a41ae847700120d14003801d011a04d406c92ad255e246c01f89d2801f001c0468135001e0aec00ac009093e00042f58015147201a41c48304802b17ac004849f000210b481087250491003e0039427002a))) (q (ReplayFast.packedGroup 4 0x1214005800f16ba1afc0068ac6801f025c1068009001a18f42308507235d003600180768013025c0008aa1001208340b3400980020c5c5504003812200040028349001a0054008800d0012074401c811d0026017c007800300ea005c02c8264802f074480690070ac220042ad401383a2004a00ac1d1007204749da800f2b39004608e80fd066a00440e8811d147203a4006800900720f7c00a800f1362348c4bc8899044a2a7a00ac1d101d2004e00684970072132cafe401183a2047451c968501fa03a400680090fca1ff42b0849f002640844e3941504921c64008834104ea0a1cae98085299500460e880090ffa047451c80fd002640841248719093e50542b087e52d0a03a4006951504e63c5c0084013823a0cd407e401180e6532a007c23b011d00360e88039023a18cc54a4009823a002402f83e503a200e4047800d2b3a1fb44e28a92801b047454a8a0d155d002600480448017025c0e581a6801300243cc801c80130024005800d0c9e074408e844d034a0f4451c83e50072001439c84110fbe4d84361834902424cbc008893f276a003c00d902a8023074401c811d01310036a4d83b48017196c327800b0382164c06e800d0012074401c811d0396004449f800f03a200e43138bb0801f5a3455381f715590036137800b812e) (q (ReplayFast.packedGroup 3 0x454f809704824d140ee8b32800b003c002800106a2001c006805f0022002c5508a0b1575002e0088007000200141a8800d00be003c245800b1c9a2a9a005c0010016003c0028351000e122c008800d00be004c205848b08c2568c1b3830b0082238c3f2816508220d741d48d1f005d004e2bf8ad8800f00141a8958d00720004008808d0c4e001a008c003012e0772007c0030016025c00782fd158d003e000800b155a00140048b3906a22d142058097001e0834ac68b5d064a2b7a007c00b000a0d445a2800106862ab2004c0910006000404380030012025c0078039032e04d40e78066801f025c106800907e6) (ReplayFast.packedGroup 0 0x30012025c002800105fa2ae2000c003001e00240028091165a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39460 : (runProg 6 (evenMask 217) (s39460,get4 s39460 0) p39460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h44 h60 h63 h64 h72 h80 h88 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s39460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3050 u124 124) u127 127),(R Z7106 u64 64),(R u1 Z3 1)⟩,⟨Z685,Z4123,Z7844,Z685⟩,⟨Z1427,Z5197,Z1427,Z1427⟩,⟨(R u44 Z2197 44),(R (R Z6346 u64 64) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z141,Z3422,Z7309,Z141⟩,⟨Z959,Z4614,Z959,Z959⟩,⟨Z1552,Z5397,Z1552,Z1552⟩,⟨(R u45 Z2339 45),Z6564,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z352 u103 103),Z3651,(R Z7476 u80 80),(R Z352 u103 103)⟩,⟨Z1120,(R (R Z4804 u8 8) u72 72),Z1120,Z1120⟩,⟨(R Z1812 u103 103),Z5769,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2574,Z6775,Z2574,Z2574⟩⟩,⟨⟨Z539,(R (R Z3976 u8 8) u72 72),(R Z7631 u64 64),Z539⟩,⟨Z1336,Z4939,Z1336,Z1336⟩,⟨Z1962,Z6128,Z1962,Z1962⟩,⟨(R u120 Z2868 120),Z6929,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3180 u61 61) u64 64),Z7160,(R u65 Z29 65)⟩,⟨(R Z747 u47 47),Z4208,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1456,Z5237,Z1456,Z1456⟩,⟨(R Z2240 u108 108),Z6390,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3495,Z7364,(R Z189 u72 72)⟩,⟨Z998,(R (R Z4740 u8 8) u72 72),Z998,Z998⟩,⟨(R u93 Z1591 93),Z5489,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u44 Z2453 44),Z6612,(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z470,Z3729,(R Z7500 u64 64),Z470⟩,⟨Z1165,(R (R Z4828 u8 8) u72 72),Z1165,Z1165⟩,⟨(R u44 Z1829 44),Z5968,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),Z6801,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z559,(R (R Z3998 u8 8) u72 72),Z7710,Z559⟩,⟨Z1357,Z4979,Z1357,Z1357⟩,⟨(R u39 Z1996 39),(R Z6168 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6968,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z3304 120),Z7206,(R u65 Z62 65)⟩,⟨Z789,Z4345,Z789,Z789⟩,⟨(R u93 Z1488 93),Z5268,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2260 44),Z6434,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨Z255,Z3542,(R (R Z7410 u64 64) u80 80),Z255⟩,⟨Z1025,(R (R Z4761 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5596,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6676,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z492,Z3769,Z7536,Z492⟩,⟨(R u88 Z1228 88),(R (R Z4853 u8 8) u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨(R u113 Z2713 113),Z6840,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4023 u8 8) u72 72),Z7754,(R u44 Z575 44)⟩,⟨Z1385,Z5023,Z1385,Z1385⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨(R u60 Z2957 60),Z7024,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,Z7259,(R u1 Z100 1)⟩,⟨Z906,Z4518,Z906,Z906⟩,⟨(R u29 Z1504 29),Z5345,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6518,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3614,(R Z7447 u80 80),(R Z295 u72 72)⟩,⟨(R u93 Z1076 93),(R (R Z4784 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,Z5658,Z1751,Z1751⟩,⟨(R u49 Z2527 49),Z6728,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z510,Z3873,(R Z7566 u64 64),Z510⟩,⟨(R u93 Z1287 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1931,Z6072,Z1931,Z1931⟩,⟨(R u120 Z2772 120),Z6874,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4055,Z7804,(R (R Z614 u80 80) u108 108)⟩,⟨Z1411,Z5089,Z1411,Z1411⟩,⟨Z2156,Z6288,Z2156,Z2156⟩,⟨(R Z2996 u124 124),(R Z7073 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u60 Z3056 60),Z7124,(R u1 Z12 1)⟩,⟨Z695,Z4152,Z695,Z695⟩,⟨(R u60 Z1431 60),Z5203,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2209,Z6358,Z2209,Z2209⟩⟩,⟨⟨(R Z164 u8 8),Z3452,Z7318,(R Z164 u8 8)⟩,⟨Z979,Z4651,Z979,Z979⟩,⟨(R u29 Z1556 29),Z5436,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z6580,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z415 1),Z3677,(R Z7481 u80 80),(R u1 Z415 1)⟩,⟨Z1127,(R (R Z4811 u8 8) u72 72),Z1127,Z1127⟩,⟨(R Z1817 u103 103),Z5781,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6782 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z544,(R (R Z3982 u8 8) u72 72),Z7692,Z544⟩,⟨Z1344,Z4947,Z1344,Z1344⟩,⟨Z1968,Z6136,Z1968,Z1968⟩,⟨(R u120 Z2872 120),(R (R Z6945 u64 64) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3195,(R Z7169 u64 64),(R u65 Z34 65)⟩,⟨Z768,Z4226,Z768,Z768⟩,⟨(R Z1465 u124 124),Z5245,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u44 Z2246 44),Z6406,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨(R Z193 u72 72),Z3505,Z7390,(R Z193 u72 72)⟩,⟨Z1005,(R (R Z4745 u8 8) u72 72),Z1005,Z1005⟩,⟨(R Z1627 u24 24),Z5535,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2482 u108 108),Z6624,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z476,Z3738,Z7517,Z476⟩,⟨(R Z1171 u24 24),(R (R Z4833 u8 8) u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z1833 44),Z5980,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2617 113),Z6809,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z563,(R (R Z4006 u8 8) u72 72),(R Z7722 u64 64),Z563⟩,⟨Z1362,Z4993,Z1362,Z1362⟩,⟨(R (R u39 Z2002 39) u47 47),Z6184,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u49 Z2901 49),Z6986,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3313 u124 124) u127 127),Z7221,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4442,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),Z5275,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z6444,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z267,Z3563,(R Z7417 u80 80),Z267⟩,⟨Z1029,(R (R Z4768 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6684,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z498,Z3794,Z7542,Z498⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z4861 u8 8) u72 72),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R Z1865 u108 108),Z6020,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,(R Z6847 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4027 u8 8) u72 72),Z7761,(R u44 Z580 44)⟩,⟨Z1392,Z5040,Z1392,Z1392⟩,⟨(R u109 Z2115 109),Z6242,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2964,Z7029,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,Z7284,(R u1 Z104 1)⟩,⟨Z923,Z4547,Z923,Z923⟩,⟨(R u29 Z1508 29),Z5357,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),(R Z6532 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z300,Z3619,(R Z7453 u80 80),Z300⟩,⟨(R u93 Z1088 93),(R (R Z4788 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1756,Z5712,Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z6744,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z518,Z3877,Z7586,Z518⟩,⟨Z1307,Z4910,Z1307,Z1307⟩,⟨Z1943,Z6084,Z1943,Z1943⟩,⟨(R u120 Z2776 120),(R Z6882 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z618,Z4075,Z7809,Z618⟩,⟨Z1415,Z5113,Z1415,Z1415⟩,⟨Z2179,(R Z6300 u80 80),Z2179,Z2179⟩,⟨(R u60 Z3002 60),(R Z7080 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 (R u44 Z3066 44) 60),Z7131,(R u65 Z21 65)⟩,⟨(R Z718 u80 80),Z4163,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1441,Z5212,Z1441,Z1441⟩,⟨Z2231,Z6368,Z2231,Z2231⟩⟩,⟨⟨Z175,Z3458,(R Z7331 u64 64),Z175⟩,⟨Z985,Z4688,Z985,Z985⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5455,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2363 109),Z6588,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3684,(R (R Z7487 u64 64) u80 80),(R u65 Z440 65)⟩,⟨(R u88 Z1134 88),(R (R Z4816 u8 8) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1821,Z5845,Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R Z6789 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z548,(R (R Z3988 u8 8) u72 72),Z7699,Z548⟩,⟨Z1348,Z4955,Z1348,Z1348⟩,⟨Z1973,Z6148,Z1973,Z1973⟩,⟨(R u120 Z2877 120),Z6951,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3207,Z7178,(R u1 Z38 1)⟩,⟨(R Z774 u80 80),Z4231,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1473 29),Z5252,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2251 44),Z6414,(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨(R u1 Z207 1),Z3528,(R Z7398 u80 80),(R u1 Z207 1)⟩,⟨Z1017,(R (R Z4752 u8 8) u72 72),Z1017,Z1017⟩,⟨(R (R Z1631 u24 24) u64 64),Z5546,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6658,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z481,Z3758,Z7522,Z481⟩,⟨(R u88 Z1177 88),(R (R Z4840 u8 8) u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1837,Z5992,Z1837,Z1837⟩,⟨(R u60 Z2648 60),Z6815,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z567,(R (R Z4010 u8 8) u72 72),(R Z7731 u64 64),Z567⟩,⟨Z1370,Z5005,Z1370,Z1370⟩,⟨(R u39 Z2035 39),Z6204,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2928 113),(R Z6991 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,Z7243,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4448,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),Z5296,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6498,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z281,Z3572,(R Z7435 u80 80),Z281⟩,⟨(R u88 Z1033 88),(R (R Z4772 u8 8) u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1723,Z5612,Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6696,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z502,Z3813,Z7552,Z502⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z4869 u8 8) u72 72),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R Z1869 u108 108),Z6032,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2755 u56 56),(R Z6855 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4031 u8 8) u72 72),Z7771,(R u44 Z584 44)⟩,⟨Z1396,Z5062,Z1396,Z1396⟩,⟨Z2133,Z6260,Z2133,Z2133⟩,⟨Z2982,(R Z7035 u64 64),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3375,(R Z7298 u80 80),(R u65 Z118 65)⟩,⟨Z932,Z4566,Z932,Z932⟩,⟨(R u93 Z1529 93),Z5373,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z6546,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3635,(R Z7459 u80 80),(R Z321 u8 8)⟩,⟨Z1102,(R (R Z4793 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1762,Z5732,Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z6759,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z528,Z3881,Z7599,Z528⟩,⟨Z1322,Z4919,Z1322,Z1322⟩,⟨Z1948,(R Z6100 u64 64),Z1948,Z1948⟩,⟨Z2785,Z6898,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4086,Z7833,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1419,Z5131,Z1419,Z1419⟩,⟨(R Z2184 u108 108),(R Z6326 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3009 60),Z7085,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 (R u93 Z3141 93) 109),Z7146,(R u65 Z25 65)⟩,⟨Z722,Z4183,Z722,Z722⟩,⟨Z1447,Z5228,Z1447,Z1447⟩,⟨(R Z2236 u108 108),Z6378,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z182,Z3465,Z7351,Z182⟩,⟨Z991,(R (R Z4736 u8 8) u72 72),Z991,Z991⟩,⟨(R u93 Z1580 93),Z5467,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),(R Z6600 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z459,Z3704,Z7493,Z459⟩,⟨Z1140,(R (R Z4821 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1825,Z5960,Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z6795,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z555,(R (R Z3993 u8 8) u72 72),Z7706,Z555⟩,⟨Z1353,Z4960,Z1353,Z1353⟩,⟨(R u39 Z1983 39),Z6156,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z6958 u64 64),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7199 u80 80),(R u1 Z42 1)⟩,⟨Z781,Z4280,Z781,Z781⟩,⟨(R u93 Z1484 93),Z5259,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2255 44),Z6426,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3534,(R Z7403 u80 80),(R u65 Z232 65)⟩,⟨(R u88 Z1021 88),(R (R Z4756 u8 8) u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u88 Z1643 88),Z5570,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2506 113),Z6666,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z486,Z3763,Z7531,Z486⟩,⟨(R u88 Z1182 88),(R (R Z4847 u8 8) u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1848,Z6000,Z1848,Z1848⟩,⟨(R u120 Z2673 120),Z6833,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z571,(R (R Z4014 u8 8) u72 72),(R Z7740 u64 64),Z571⟩,⟨Z1380,Z5014,Z1380,Z1380⟩,⟨(R u120 Z2068 120),Z6216,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2946,(R Z7008 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3327,Z7251,(R u1 Z90 1)⟩,⟨Z883,Z4486,Z883,Z883⟩,⟨Z1500,Z5340,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6510,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z291,Z3591,(R Z7442 u80 80),Z291⟩,⟨Z1042,(R (R Z4777 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1736,Z5645,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6704,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z506,Z3854,Z7559,Z506⟩,⟨(R u29 Z1260 29),(R (R Z4883 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z1906 109),Z6060,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2764 120),Z6869,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z599,(R (R Z4044 u8 8) u72 72),(R Z7786 u64 64),Z599⟩,⟨Z1407,Z5075,Z1407,Z1407⟩,⟨(R u44 Z2147 44),Z6278,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2992,Z7054,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,(R Z7304 u80 80),(R u65 Z128 65)⟩,⟨Z941,Z4593,Z941,Z941⟩,⟨(R u93 Z1533 93),Z5380,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),Z6556,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3642,(R Z7465 u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1116 u24 24),(R (R Z4800 u8 8) u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1789,Z5754,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6769,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z534,Z3885,Z7620,Z534⟩,⟨Z1329,Z4927,Z1329,Z1329⟩,⟨Z1956,Z6114,Z1956,Z1956⟩,⟨(R u120 Z2817 120),Z6914,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z671,Z4098,Z7840,Z671⟩,⟨(R u60 Z1423 60),Z5150,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2188 u108 108),(R Z6336 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7091,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3051 u127 127),Z7119,(R u1 Z5 1)⟩,⟨Z686,Z4138,Z7846,Z686⟩,⟨(R u60 Z1428 60),Z5198,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u44 Z2198 44),(R (R Z6348 u64 64) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z157,Z3424,Z7311,Z157⟩,⟨Z960,Z4615,Z960,Z960⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R Z6568 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z406,Z3671,(R Z7477 u80 80),Z406⟩,⟨(R Z1121 u24 24),(R (R Z4806 u8 8) u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1813 u103 103),Z5772,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,Z6777,Z2575,Z2575⟩⟩,⟨⟨Z541,(R (R Z3978 u8 8) u72 72),Z7688,Z541⟩,⟨Z1337,Z4940,Z1337,Z1337⟩,⟨Z1963,Z6130,Z1963,Z1963⟩,⟨(R u120 Z2869 120),(R Z6935 u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3181 u61 61) u64 64),Z7161,(R u65 Z30 65)⟩,⟨(R Z748 u47 47),Z4215,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R Z1461 u124 124),Z5238,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2241,Z6392,Z2241,Z2241⟩⟩,⟨⟨(R Z190 u72 72),Z3498,Z7371,(R Z190 u72 72)⟩,⟨Z999,(R (R Z4741 u8 8) u72 72),Z999,Z999⟩,⟨(R u93 Z1593 93),Z5492,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u47 47) u64 64),Z6614,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩⟩,⟨⟨Z471,Z3733,Z7513,Z471⟩,⟨Z1167,(R (R Z4829 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1830,Z5974,Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z6803,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z560,(R (R Z4002 u8 8) u72 72),Z7718,Z560⟩,⟨Z1358,Z4980,Z1358,Z1358⟩,⟨(R (R u39 Z1998 39) u47 47),Z6178,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6969,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z3305 120),Z7207,(R u65 Z63 65)⟩,⟨Z790,Z4346,Z790,Z790⟩,⟨(R u93 Z1489 93),Z5270,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6436,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨Z256,Z3543,(R Z7412 u80 80),Z256⟩,⟨(R u88 Z1026 88),(R (R Z4762 u8 8) u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5599,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6678,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z495,Z3773,Z7537,Z495⟩,⟨(R u88 Z1229 88),(R (R Z4854 u8 8) u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1857,Z6014,Z1857,Z1857⟩,⟨(R u113 Z2714 113),Z6842,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z576,(R (R Z4024 u8 8) u72 72),Z7756,Z576⟩,⟨Z1388,Z5027,Z1388,Z1388⟩,⟨(R u45 Z2084 45),(R Z6230 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2958 60),Z7025,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,Z7266,(R u1 Z101 1)⟩,⟨Z907,Z4519,Z907,Z907⟩,⟨(R u29 Z1505 29),Z5347,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6520,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3615,(R Z7450 u80 80),(R Z296 u72 72)⟩,⟨(R u93 Z1077 93),(R (R Z4785 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1752,Z5665,Z1752,Z1752⟩,⟨(R u49 Z2528 49),Z6729,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z511,Z3874,Z7579,Z511⟩,⟨(R u93 Z1292 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1936,Z6078,Z1936,Z1936⟩,⟨(R u120 Z2773 120),Z6875,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z615 u108 108),Z4067,Z7805,(R Z615 u108 108)⟩,⟨Z1412,Z5100,Z1412,Z1412⟩,⟨Z2161,(R Z6292 u64 64),Z2161,Z2161⟩,⟨(R Z2998 u124 124),(R Z7074 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u60 (R u44 Z3060 44) 60),Z7125,(R u1 Z18 1)⟩,⟨Z696,Z4155,Z696,Z696⟩,⟨(R u60 Z1432 60),Z5206,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2215 u47 47),Z6360,(R Z2215 u47 47),(R Z2215 u47 47)⟩⟩,⟨⟨Z165,Z3454,Z7321,Z165⟩,⟨Z980,Z4666,Z980,Z980⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5438,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2360 109),Z6582,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z420 1),Z3679,(R Z7484 u80 80),(R u1 Z420 1)⟩,⟨Z1131,(R (R Z4813 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1818,Z5797,Z1818,Z1818⟩,⟨(R u49 Z2586 49),(R Z6784 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z545,(R (R Z3983 u8 8) u72 72),Z7694,Z545⟩,⟨Z1345,Z4952,Z1345,Z1345⟩,⟨Z1969,Z6138,Z1969,Z1969⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6948,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩⟩,⟨⟨⟨Z35,Z3197,Z7170,Z35⟩,⟨(R Z771 u80 80),Z4227,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1468 29),Z5247,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6408,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩⟩,⟨⟨Z194,Z3506,Z7395,Z194⟩,⟨Z1009,(R (R Z4746 u8 8) u72 72),Z1009,Z1009⟩,⟨(R (R Z1628 u24 24) u64 64),Z5536,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6628 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z477,Z3739,Z7519,Z477⟩,⟨(R Z1172 u24 24),(R (R Z4836 u8 8) u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1834,Z5986,Z1834,Z1834⟩,⟨Z2626,Z6810,Z2626,Z2626⟩⟩,⟨⟨Z564,(R (R Z4007 u8 8) u72 72),Z7724,Z564⟩,⟨Z1365,Z4996,Z1365,Z1365⟩,⟨Z2030,Z6190,Z2030,Z2030⟩,⟨(R u49 Z2902 49),Z6987,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,Z7238,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4443,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),Z5278,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),(R Z6448 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3564,(R Z7421 u80 80),(R Z269 u8 8)⟩,⟨Z1030,(R (R Z4769 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5608,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6688 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z499,Z3799,Z7543,Z499⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z4862 u8 8) u72 72),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R Z1866 u108 108),Z6022,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2743,Z6848,Z2743,Z2743⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4028 u8 8) u72 72),(R Z7762 u64 64),(R u44 Z581 44)⟩,⟨Z1393,Z5045,Z1393,Z1393⟩,⟨(R u109 Z2116 109),Z6244,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,(R Z7030 u64 64),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,Z7285,(R u65 Z115 65)⟩,⟨Z926,Z4553,Z926,Z926⟩,⟨(R u29 Z1509 29),Z5364,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6534,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z314,Z3620,(R Z7455 u80 80),Z314⟩,⟨Z1091,(R (R Z4789 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1759,Z5715,Z1759,Z1759⟩,⟨(R u49 Z2532 49),Z6748,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z519,Z3878,(R Z7587 u64 64),Z519⟩,⟨Z1315,Z4911,Z1315,Z1315⟩,⟨Z1945,Z6092,Z1945,Z1945⟩,⟨Z2777,Z6887,Z2777,Z2777⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4078,Z7810,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1416,Z5117,Z1416,Z1416⟩,⟨Z2180,(R Z6306 u80 80),Z2180,Z2180⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7081 u64 64) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3067 60),Z7133,(R u65 Z22 65)⟩,⟨(R Z719 u80 80),Z4165,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1442,Z5217,Z1442,Z1442⟩,⟨Z2232,Z6369,Z2232,Z2232⟩⟩,⟨⟨Z176,Z3460,Z7344,Z176⟩,⟨Z986,(R (R Z4733 u8 8) u72 72),Z986,Z986⟩,⟨(R u29 Z1567 29),Z5457,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z6592,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z441 65),Z3688,(R (R Z7488 u64 64) u80 80),(R u65 Z441 65)⟩,⟨(R u88 Z1135 88),(R (R Z4817 u8 8) u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R Z6791 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z550,(R (R Z3989 u8 8) u72 72),Z7701,Z550⟩,⟨Z1349,Z4956,Z1349,Z1349⟩,⟨Z1974,Z6150,Z1974,Z1974⟩,⟨(R u120 Z2878 120),Z6953,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3208,(R Z7191 u80 80),(R u1 Z39 1)⟩,⟨Z776,Z4246,Z776,Z776⟩,⟨(R u29 Z1474 29),Z5253,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6416,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3530,(R Z7400 u80 80),(R u65 Z221 65)⟩,⟨Z1018,(R (R Z4753 u8 8) u72 72),Z1018,Z1018⟩,⟨(R (R Z1632 u24 24) u64 64),Z5549,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6660,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z482,Z3759,Z7523,Z482⟩,⟨(R u88 Z1179 88),(R (R Z4842 u8 8) u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u44 Z1838 44),Z5994,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2651 u56 56),(R Z6817 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z568,(R (R Z4011 u8 8) u72 72),(R Z7732 u64 64),Z568⟩,⟨Z1374,Z5006,Z1374,Z1374⟩,⟨Z2041,Z6210,Z2041,Z2041⟩,⟨(R u113 Z2933 113),Z6995,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3323,Z7245,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4462,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),Z5314,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6500,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z282,Z3574,(R Z7436 u80 80),Z282⟩,⟨(R u88 Z1034 88),(R (R Z4773 u8 8) u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1733,Z5615,Z1733,Z1733⟩,⟨(R u113 Z2519 113),(R Z6698 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z503,Z3816,Z7553,Z503⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z4870 u8 8) u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R Z1870 u108 108),Z6036,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2757 u56 56),Z6857,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4032 u8 8) u72 72),(R Z7775 u64 64),(R u44 Z585 44)⟩,⟨Z1401,Z5063,Z1401,Z1401⟩,⟨Z2136,Z6270,Z2136,Z2136⟩,⟨Z2989,(R Z7036 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3382,(R Z7299 u80 80),(R u65 Z125 65)⟩,⟨Z933,Z4567,Z933,Z933⟩,⟨(R u93 Z1530 93),Z5375,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z6548,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z340,Z3637,(R (R Z7460 u64 64) u80 80),Z340⟩,⟨Z1105,(R (R Z4794 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1763,Z5733,Z1763,Z1763⟩,⟨(R u113 Z2552 113),(R Z6764 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z529,Z3882,Z7606,Z529⟩,⟨Z1323,Z4923,Z1323,Z1323⟩,⟨Z1950,Z6102,Z1950,Z1950⟩,⟨Z2787,Z6899,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4087,Z7834,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1420 60),Z5136,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2185 u108 108),(R Z6328 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3018 63),Z7086,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 (R u93 Z3150 93) 109),Z7148,(R u65 Z26 65)⟩,⟨Z724,Z4195,Z724,Z724⟩,⟨Z1450,Z5229,Z1450,Z1450⟩,⟨(R Z2237 u108 108),Z6380,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z183,Z3488,Z7353,Z183⟩,⟨Z992,(R (R Z4737 u8 8) u72 72),Z992,Z992⟩,⟨(R u93 Z1581 93),Z5468,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z6606,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z460,Z3707,Z7495,Z460⟩,⟨Z1146,(R (R Z4824 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u44 Z1826 44),Z5962,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),Z6797,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z556,(R (R Z3994 u8 8) u72 72),Z7707,Z556⟩,⟨Z1354,Z4964,Z1354,Z1354⟩,⟨(R u39 Z1984 39),Z6158,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6960,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7200 u80 80),(R u1 Z43 1)⟩,⟨Z783,Z4288,Z783,Z783⟩,⟨(R u93 Z1485 93),Z5261,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6428,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3536,(R Z7405 u80 80),(R u65 Z233 65)⟩,⟨(R u88 Z1022 88),(R (R Z4757 u8 8) u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u88 Z1650 88),Z5575,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2507 113),Z6668,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z488,Z3764,Z7533,Z488⟩,⟨(R u88 Z1183 88),(R (R Z4849 u8 8) u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1850,Z6006,Z1850,Z1850⟩,⟨(R Z2678 u124 124),Z6834,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4015 u8 8) u72 72),Z7742,(R u44 Z572 44)⟩,⟨Z1382,Z5015,Z1382,Z1382⟩,⟨(R u120 Z2070 120),Z6220,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z2947 60),Z7010,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3335,Z7252,(R u1 Z91 1)⟩,⟨Z894,Z4490,Z894,Z894⟩,⟨(R u29 Z1501 29),Z5341,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6512,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z292,Z3595,(R (R Z7443 u64 64) u80 80),Z292⟩,⟨(R u29 Z1044 29),(R (R Z4778 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1737,Z5653,Z1737,Z1737⟩,⟨(R u49 Z2524 49),(R Z6708 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z507,Z3861,Z7561,Z507⟩,⟨Z1278,(R (R Z4884 u8 8) u72 72),Z1278,Z1278⟩,⟨(R u109 Z1917 109),Z6062,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,Z6871,Z2768,Z2768⟩⟩,⟨⟨Z605,Z4050,Z7789,Z605⟩,⟨Z1408,Z5076,Z1408,Z1408⟩,⟨(R u44 Z2150 44),Z6280,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2993 u124 124),(R Z7068 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,(R Z7305 u80 80),(R u65 Z129 65)⟩,⟨Z944,Z4596,Z944,Z944⟩,⟨(R u93 Z1534 93),Z5383,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6558,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3644,(R Z7466 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1117 u24 24),(R (R Z4801 u8 8) u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1799,Z5756,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6770,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z535,Z3886,Z7621,Z535⟩,⟨Z1330,Z4930,Z1330,Z1330⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨(R u120 Z2820 120),Z6915,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z682,Z4099,(R Z7841 u64 64),Z682⟩,⟨Z1424,Z5152,Z1424,Z1424⟩,⟨Z2189,(R Z6341 u80 80),Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),Z7092,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u60 Z3054 60),Z7120,(R u1 Z9 1)⟩,⟨Z692,Z4147,(R Z7848 u64 64),Z692⟩,⟨(R u60 Z1429 60),Z5199,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2199 44),Z6350,(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨(R Z162 u8 8),Z3427,Z7312,(R Z162 u8 8)⟩,⟨Z962,Z4649,Z962,Z962⟩,⟨(R u29 Z1554 29),Z5433,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6572,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3672,(R (R Z7478 u64 64) u80 80),(R u1 Z408 1)⟩,⟨(R u88 Z1122 88),(R (R Z4807 u8 8) u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1814 u103 103),Z5774,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6779 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z542,(R (R Z3979 u8 8) u72 72),Z7689,Z542⟩,⟨Z1342,Z4941,Z1342,Z1342⟩,⟨Z1965,Z6132,Z1965,Z1965⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6943 u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3182 u61 61) u64 64),Z7164,(R u65 Z31 65)⟩,⟨(R Z750 u47 47),Z4216,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1462 u124 124),Z5240,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u44 Z2243 44),(R Z6398 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨Z191,Z3500,(R Z7376 u64 64),Z191⟩,⟨Z1003,(R (R Z4742 u8 8) u72 72),Z1003,Z1003⟩,⟨(R Z1604 u127 127),Z5501,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2469,Z6616,Z2469,Z2469⟩⟩,⟨⟨Z472,Z3735,Z7514,Z472⟩,⟨(R Z1169 u24 24),(R (R Z4831 u8 8) u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1831,Z5976,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z6805 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z561,(R (R Z4004 u8 8) u72 72),Z7720,Z561⟩,⟨Z1359,Z4981,Z1359,Z1359⟩,⟨(R (R u39 Z1999 39) u47 47),Z6180,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u120 Z2887 120),Z6982,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3306,Z7209,(R u65 Z64 65)⟩,⟨Z793,Z4422,Z793,Z793⟩,⟨(R u93 Z1490 93),Z5271,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6438,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨Z257,Z3560,(R Z7414 u80 80),Z257⟩,⟨(R u88 Z1027 88),(R (R Z4763 u8 8) u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5601,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6680,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z496,Z3774,Z7540,Z496⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z4857 u8 8) u72 72),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1860,Z6016,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6843,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4025 u8 8) u72 72),Z7757,(R u44 Z578 44)⟩,⟨Z1390,Z5036,Z1390,Z1390⟩,⟨Z2107,(R Z6232 u64 64),Z2107,Z2107⟩,⟨(R u60 Z2959 60),(R Z7026 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3353,Z7278,(R u1 Z102 1)⟩,⟨Z908,Z4527,Z908,Z908⟩,⟨(R u29 Z1506 29),Z5352,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6524,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3617,(R Z7451 u80 80),(R Z297 u72 72)⟩,⟨(R u93 Z1082 93),(R (R Z4786 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,Z5666,Z1753,Z1753⟩,⟨(R u49 Z2529 49),(R Z6733 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z512,Z3875,Z7582,Z512⟩,⟨(R u93 Z1293 93),Z4907,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1937,Z6080,Z1937,Z1937⟩,⟨(R u120 Z2774 120),Z6876,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4070,Z7806,(R (R Z616 u80 80) u108 108)⟩,⟨Z1413,Z5104,Z1413,Z1413⟩,⟨Z2170,(R Z6294 u80 80),Z2170,Z2170⟩,⟨Z2999,(R Z7076 u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3061 60),Z7126,(R u65 Z19 65)⟩,⟨Z714,Z4156,Z714,Z714⟩,⟨(R u60 Z1433 60),Z5209,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2229,Z6362,Z2229,Z2229⟩⟩,⟨⟨(R Z166 u8 8),Z3455,Z7323,(R Z166 u8 8)⟩,⟨Z983,Z4686,Z983,Z983⟩,⟨(R u29 Z1564 29),Z5441,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),Z6584,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z429,Z3680,(R (R Z7485 u64 64) u80 80),Z429⟩,⟨(R u88 Z1132 88),(R (R Z4814 u8 8) u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1819,Z5800,Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R Z6785 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z546,(R (R Z3984 u8 8) u72 72),Z7695,Z546⟩,⟨Z1346,Z4953,Z1346,Z1346⟩,⟨Z1971,Z6140,Z1971,Z1971⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6949,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3205,(R Z7173 u80 80),(R u1 Z36 1)⟩,⟨(R Z772 u80 80),Z4229,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1469 29),Z5248,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2249 44),Z6410,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R u1 Z195 1),Z3512,(R Z7396 u64 64),(R u1 Z195 1)⟩,⟨(R Z1011 u24 24),(R (R Z4749 u8 8) u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1629 u64 64),Z5540,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6654,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z478,Z3741,Z7520,Z478⟩,⟨(R Z1173 u24 24),(R (R Z4838 u8 8) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z1835 44),Z5988,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨Z565,(R (R Z4008 u8 8) u72 72),Z7725,Z565⟩,⟨Z1368,Z5002,Z1368,Z1368⟩,⟨(R u39 Z2031 39),Z6192,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2921 113),Z6989,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,Z7239,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4446,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),Z5283,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6494,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨(R Z270 u8 8),Z3566,(R (R Z7422 u64 64) u80 80),(R Z270 u8 8)⟩,⟨Z1031,(R (R Z4770 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5610,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6692,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z500,Z3800,Z7544,Z500⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z4863 u8 8) u72 72),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1867,Z6024,Z1867,Z1867⟩,⟨Z2752,Z6850,Z2752,Z2752⟩⟩,⟨⟨Z582,(R (R Z4029 u8 8) u72 72),(R Z7767 u64 64),Z582⟩,⟨Z1394,Z5057,Z1394,Z1394⟩,⟨(R u109 Z2121 109),Z6252,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2978,Z7031,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3372,(R Z7291 u64 64),(R u65 Z116 65)⟩,⟨Z930,Z4563,Z930,Z930⟩,⟨(R u29 Z1510 29),Z5366,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6536,Z2329,Z2329⟩⟩,⟨⟨Z317,Z3632,(R Z7457 u80 80),Z317⟩,⟨Z1095,(R (R Z4790 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1760,Z5718,Z1760,Z1760⟩,⟨(R u113 Z2549 113),(R Z6749 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z522,Z3879,Z7588,Z522⟩,⟨Z1317,Z4912,Z1317,Z1317⟩,⟨Z1946,Z6094,Z1946,Z1946⟩,⟨Z2778,Z6891,Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4079,(R Z7811 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1417 60),Z5122,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2182,(R Z6308 u80 80),Z2182,Z2182⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7082,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 (R u44 Z3068 44) 60),Z7137,(R u65 Z23 65)⟩,⟨(R Z720 u80 80),Z4167,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1444,Z5220,Z1444,Z1444⟩,⟨Z2233,Z6370,Z2233,Z2233⟩⟩,⟨⟨Z177,Z3462,Z7347,Z177⟩,⟨Z988,(R (R Z4734 u8 8) u72 72),Z988,Z988⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5459,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2365 109),Z6594,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3691,Z7490,(R u65 Z447 65)⟩,⟨(R u88 Z1137 88),(R (R Z4819 u8 8) u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z1823 44),Z5956,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2591 49),(R (R Z6792 u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z551,(R (R Z3990 u8 8) u72 72),Z7702,Z551⟩,⟨Z1351,Z4957,Z1351,Z1351⟩,⟨Z1975,Z6152,Z1975,Z1975⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6956,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3209,(R Z7192 u80 80),(R u1 Z40 1)⟩,⟨Z778,Z4247,Z778,Z778⟩,⟨(R u29 Z1477 29),Z5256,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2253 44),Z6418,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3531,(R Z7401 u80 80),(R u65 Z226 65)⟩,⟨Z1019,(R (R Z4754 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u88 Z1637 88),Z5557,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2497 49),Z6662,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z483,Z3761,Z7525,Z483⟩,⟨(R u88 Z1180 88),(R (R Z4843 u8 8) u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1845,Z5996,Z1845,Z1845⟩,⟨(R u120 Z2660 120),Z6829,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4012 u8 8) u72 72),Z7733,(R u44 Z569 44)⟩,⟨Z1376,Z5007,Z1376,Z1376⟩,⟨(R (R Z2056 u8 8) u56 56),Z6212,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u113 Z2934 113),Z6998,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z88,Z3325,Z7248,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),Z4463,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),Z5317,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6502,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z283,Z3575,(R Z7438 u80 80),Z283⟩,⟨Z1035,(R (R Z4774 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1734,Z5618,Z1734,Z1734⟩,⟨(R u113 Z2521 113),(R Z6700 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z504,Z3823,Z7554,Z504⟩,⟨Z1254,(R (R Z4871 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6050,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2762 120),Z6858,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z593,(R (R Z4042 u8 8) u72 72),Z7782,Z593⟩,⟨Z1404,Z5066,Z1404,Z1404⟩,⟨(R u44 Z2138 44),Z6272,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2990,Z7039,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3408,(R Z7301 u80 80),(R u65 Z126 65)⟩,⟨Z934,Z4583,Z934,Z934⟩,⟨(R u93 Z1531 93),Z5376,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z6550,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z343,Z3639,(R Z7462 u80 80),Z343⟩,⟨Z1113,(R (R Z4797 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6766,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z531,Z3883,(R Z7611 u64 64),Z531⟩,⟨Z1327,Z4924,Z1327,Z1327⟩,⟨Z1951,Z6106,Z1951,Z1951⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6904,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4094,Z7835,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1421,Z5139,Z1421,Z1421⟩,⟨(R Z2186 u108 108),(R Z6330 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3041,Z7087,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 (R u93 Z3151 93) 109),Z7158,(R u65 Z27 65)⟩,⟨Z729,Z4202,Z729,Z729⟩,⟨Z1451,Z5233,Z1451,Z1451⟩,⟨(R Z2238 u108 108),Z6382,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z187,Z3489,Z7356,Z187⟩,⟨Z993,(R (R Z4738 u8 8) u72 72),Z993,Z993⟩,⟨(R u93 Z1582 93),Z5471,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z6608,Z2435,Z2435⟩⟩,⟨⟨Z465,Z3719,Z7496,Z465⟩,⟨Z1148,(R (R Z4826 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u44 Z1827 44),Z5964,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),Z6798,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z557,(R (R Z3995 u8 8) u72 72),Z7708,Z557⟩,⟨Z1355,Z4968,Z1355,Z1355⟩,⟨(R u39 Z1987 39),Z6160,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2883 120),Z6961,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7201 u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z784,Z4290,Z784,Z784⟩,⟨(R u93 Z1486 93),Z5263,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6430,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩⟩,⟨⟨Z244,Z3538,(R Z7408 u80 80),Z244⟩,⟨Z1023,(R (R Z4758 u8 8) u72 72),Z1023,Z1023⟩,⟨(R Z1655 u80 80),Z5587,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),(R Z6672 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z489,Z3765,Z7534,Z489⟩,⟨(R u88 Z1184 88),(R (R Z4850 u8 8) u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1851,Z6008,Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R Z6838 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z573,(R (R Z4016 u8 8) u72 72),Z7743,Z573⟩,⟨Z1383,Z5019,Z1383,Z1383⟩,⟨(R u120 Z2073 120),Z6222,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z2949 60),Z7013,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3337,Z7254,(R u1 Z92 1)⟩,⟨Z896,Z4491,Z896,Z896⟩,⟨(R u29 Z1502 29),Z5342,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6514,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z293,Z3596,(R Z7444 u80 80),Z293⟩,⟨(R u29 Z1051 29),(R (R Z4779 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1749,Z5654,Z1749,Z1749⟩,⟨(R u49 Z2525 49),(R Z6712 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z508,Z3866,Z7562,Z508⟩,⟨(R u93 Z1281 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1920 u103 103),Z6064,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6872,Z2769,Z2769⟩⟩,⟨⟨(R Z612 u80 80),Z4051,Z7794,(R Z612 u80 80)⟩,⟨Z1409,Z5079,Z1409,Z1409⟩,⟨(R u44 Z2151 44),Z6284,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2994 u124 124),(R Z7069 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R (R Z7306 u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z945,Z4598,Z945,Z945⟩,⟨(R u93 Z1535 93),Z5384,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6560,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3647,(R (R Z7467 u64 64) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1118 u24 24),(R (R Z4802 u8 8) u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1800,Z5759,Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z6773,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z536,(R (R Z3974 u8 8) u72 72),(R Z7622 u64 64),Z536⟩,⟨Z1333,Z4935,Z1333,Z1333⟩,⟨Z1960,Z6120,Z1960,Z1960⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6916 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z683,Z4114,(R Z7842 u64 64),Z683⟩,⟨Z1425,Z5155,Z1425,Z1425⟩,⟨(R u44 Z2191 44),(R Z6342 u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7093,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u60 (R u44 Z3055 44) 60),Z7122,(R u1 Z11 1)⟩,⟨Z694,Z4151,(R Z7852 u64 64),Z694⟩,⟨Z1430,Z5201,Z1430,Z1430⟩,⟨Z2205,Z6352,Z2205,Z2205⟩⟩,⟨⟨(R Z163 u8 8),Z3451,Z7314,(R Z163 u8 8)⟩,⟨Z967,Z4650,Z967,Z967⟩,⟨(R u29 Z1555 29),Z5434,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6578,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3675,(R Z7480 u80 80),(R u1 Z414 1)⟩,⟨(R u88 Z1124 88),(R (R Z4808 u8 8) u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1815,Z5777,Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R Z6780 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z543,(R (R Z3980 u8 8) u72 72),Z7691,Z543⟩,⟨Z1343,Z4942,Z1343,Z1343⟩,⟨Z1967,Z6134,Z1967,Z1967⟩,⟨(R u120 Z2871 120),(R Z6944 u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3183 u61 61),Z7165,(R u65 Z32 65)⟩,⟨Z767,Z4219,Z767,Z767⟩,⟨(R Z1464 u124 124),Z5242,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6400 u64 64),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩⟩,⟨⟨(R Z192 u72 72),Z3503,Z7383,(R Z192 u72 72)⟩,⟨Z1004,(R (R Z4744 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1606,Z5526,Z1606,Z1606⟩,⟨Z2475,Z6620,Z2475,Z2475⟩⟩,⟨⟨Z475,Z3737,Z7516,Z475⟩,⟨(R Z1170 u24 24),(R (R Z4832 u8 8) u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z1832 44),Z5978,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),Z6807,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z562,(R (R Z4005 u8 8) u72 72),Z7721,Z562⟩,⟨Z1360,Z4991,Z1360,Z1360⟩,⟨(R (R u39 Z2001 39) u47 47),Z6182,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u49 Z2895 49),Z6984,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z3310 120),Z7217,(R u65 Z65 65)⟩,⟨Z796,Z4426,Z796,Z796⟩,⟨(R u93 Z1491 93),Z5272,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2264 44),Z6440,(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨Z265,Z3561,(R Z7415 u80 80),Z265⟩,⟨(R u88 Z1028 88),(R (R Z4766 u8 8) u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5603,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6682,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z497,Z3793,Z7541,Z497⟩,⟨(R u88 Z1232 88),(R (R Z4859 u8 8) u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1863,Z6018,Z1863,Z1863⟩,⟨Z2731,Z6846,Z2731,Z2731⟩⟩,⟨⟨Z579,(R (R Z4026 u8 8) u72 72),(R Z7758 u64 64),Z579⟩,⟨Z1391,Z5037,Z1391,Z1391⟩,⟨(R u109 Z2110 109),Z6238,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2962 60),Z7028,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3355,Z7281,(R u1 Z103 1)⟩,⟨Z920,Z4531,Z920,Z920⟩,⟨(R u29 Z1507 29),Z5353,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6528,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3618,(R (R Z7452 u64 64) u80 80),(R Z299 u72 72)⟩,⟨(R u93 Z1083 93),(R (R Z4787 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,Z5667,Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6743,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z513,Z3876,Z7583,Z513⟩,⟨Z1304,Z4908,Z1304,Z1304⟩,⟨Z1940,Z6082,Z1940,Z1940⟩,⟨(R u120 Z2775 120),(R Z6877 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4074,(R Z7807 u64 64),(R (R Z617 u80 80) u108 108)⟩,⟨Z1414,Z5109,Z1414,Z1414⟩,⟨Z2171,(R Z6298 u80 80),Z2171,Z2171⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7078 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 (R u44 Z3062 44) 60),Z7128,(R u65 Z20 65)⟩,⟨Z715,Z4162,Z715,Z715⟩,⟨Z1440,Z5211,Z1440,Z1440⟩,⟨Z2230,Z6366,Z2230,Z2230⟩⟩,⟨⟨(R Z167 u8 8),Z3456,Z7326,(R Z167 u8 8)⟩,⟨Z984,Z4687,Z984,Z984⟩,⟨(R u29 Z1565 29),Z5452,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z6586,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3682,(R Z7486 u80 80),(R u65 Z434 65)⟩,⟨(R u88 Z1133 88),(R (R Z4815 u8 8) u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z1820 44),Z5841,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2588 49),(R Z6787 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z547,(R (R Z3986 u8 8) u72 72),Z7697,Z547⟩,⟨Z1347,Z4954,Z1347,Z1347⟩,⟨Z1972,Z6146,Z1972,Z1972⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6950,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3206,Z7177,(R u1 Z37 1)⟩,⟨(R Z773 u80 80),Z4230,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1470 29),Z5251,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6412,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3527,(R Z7397 u64 64),(R u1 Z206 1)⟩,⟨(R u88 Z1016 88),(R (R Z4751 u8 8) u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5544,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R Z2485 u80 80),Z6656,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z480,Z3756,(R Z7521 u64 64),Z480⟩,⟨(R u88 Z1175 88),(R (R Z4839 u8 8) u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u44 Z1836 44),Z5990,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u60 Z2642 60),Z6813,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z566,(R (R Z4009 u8 8) u72 72),Z7730,Z566⟩,⟨Z1369,Z5003,Z1369,Z1369⟩,⟨(R u39 Z2032 39),Z6200,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2927 113),Z6990,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,Z7242,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4447,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),Z5292,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6496,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z273 u8 8),Z3568,(R Z7434 u80 80),(R Z273 u8 8)⟩,⟨(R u88 Z1032 88),(R (R Z4771 u8 8) u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1712,Z5611,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6694,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z501,Z3810,(R Z7545 u64 64),Z501⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z4866 u8 8) u72 72),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R Z1868 u108 108),(R Z6028 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2754,Z6851,Z2754,Z2754⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4030 u8 8) u72 72),Z7770,(R u44 Z583 44)⟩,⟨Z1395,Z5059,Z1395,Z1395⟩,⟨(R u109 Z2122 109),Z6258,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,Z7034,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3373,(R Z7296 u80 80),(R u65 Z117 65)⟩,⟨Z931,Z4564,Z931,Z931⟩,⟨(R u93 Z1527 93),Z5368,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6540,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3633,(R Z7458 u80 80),(R u39 Z320 39)⟩,⟨Z1101,(R (R Z4792 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1761,Z5720,Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z6753,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z524,Z3880,Z7591,Z524⟩,⟨Z1321,Z4915,Z1321,Z1321⟩,⟨Z1947,Z6096,Z1947,Z1947⟩,⟨Z2780,Z6897,Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4083,(R Z7816 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1418,Z5125,Z1418,Z1418⟩,⟨(R Z2183 u108 108),(R Z6316 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7084,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 (R u44 Z3072 44) 60),Z7139,(R u65 Z24 65)⟩,⟨(R Z721 u80 80),Z4168,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1445,Z5224,Z1445,Z1445⟩,⟨Z2235,Z6372,Z2235,Z2235⟩⟩,⟨⟨Z181,Z3464,Z7350,Z181⟩,⟨Z989,(R (R Z4735 u8 8) u72 72),Z989,Z989⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5464,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2409 109),Z6596,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z455,Z3694,Z7492,Z455⟩,⟨Z1138,(R (R Z4820 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1824,Z5958,Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6793,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z554,(R (R Z3991 u8 8) u72 72),Z7703,Z554⟩,⟨Z1352,Z4959,Z1352,Z1352⟩,⟨Z1976,Z6154,Z1976,Z1976⟩,⟨(R u120 Z2880 120),Z6957,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7193 u80 80),(R u1 Z41 1)⟩,⟨Z780,Z4274,Z780,Z780⟩,⟨(R (R u29 Z1483 29) u61 61),Z5258,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6420,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3533,(R Z7402 u80 80),(R u65 Z227 65)⟩,⟨(R u88 Z1020 88),(R (R Z4755 u8 8) u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1641 88),Z5566,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2505 49),Z6664,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z485,Z3762,Z7529,Z485⟩,⟨(R u88 Z1181 88),(R (R Z4844 u8 8) u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1847,Z5998,Z1847,Z1847⟩,⟨(R u120 Z2666 120),Z6830,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z570,(R (R Z4013 u8 8) u72 72),Z7735,Z570⟩,⟨Z1377,Z5010,Z1377,Z1377⟩,⟨Z2067,Z6214,Z2067,Z2067⟩,⟨Z2942,Z7003,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,Z7249,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),Z5329,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6504,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z290,Z3589,(R Z7441 u80 80),Z290⟩,⟨Z1039,(R (R Z4775 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1735,Z5633,Z1735,Z1735⟩,⟨Z2522,Z6701,Z2522,Z2522⟩⟩,⟨⟨Z505,Z3830,Z7555,Z505⟩,⟨(R u29 Z1255 29),(R (R Z4874 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z1905 109),Z6052,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2763 120),(R Z6862 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z594,(R (R Z4043 u8 8) u72 72),Z7784,Z594⟩,⟨Z1406,Z5071,Z1406,Z1406⟩,⟨Z2146,Z6274,Z2146,Z2146⟩,⟨Z2991,(R Z7053 u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3410,(R Z7303 u80 80),(R u65 Z127 65)⟩,⟨Z936,Z4584,Z936,Z936⟩,⟨(R u93 Z1532 93),Z5377,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z6552,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3641,(R Z7464 u80 80),(R Z347 u72 72)⟩,⟨Z1114,(R (R Z4799 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u39 Z1770 39),Z5738,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2554 113),Z6768,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z533,Z3884,Z7618,Z533⟩,⟨Z1328,Z4926,Z1328,Z1328⟩,⟨Z1954,(R Z6110 u80 80),Z1954,Z1954⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6907,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4095,(R Z7836 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1422 60),Z5146,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2187,(R Z6334 u80 80),Z2187,Z2187⟩,⟨Z3045,Z7089,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3158,Z7159,(R u65 Z28 65)⟩,⟨Z741,Z4206,Z741,Z741⟩,⟨Z1453,Z5236,Z1453,Z1453⟩,⟨(R Z2239 u108 108),Z6386,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3493,Z7362,(R Z188 u72 72)⟩,⟨Z997,(R (R Z4739 u8 8) u72 72),Z997,Z997⟩,⟨(R u93 Z1590 93),Z5474,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u44 Z2448 44),Z6610,(R u44 Z2448 44),(R u44 Z2448 44)⟩⟩,⟨⟨Z466,Z3726,Z7498,Z466⟩,⟨Z1160,(R (R Z4827 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1828,Z5966,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6800,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z558,(R (R Z3996 u8 8) u72 72),Z7709,Z558⟩,⟨Z1356,Z4970,Z1356,Z1356⟩,⟨(R u39 Z1993 39),Z6162,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6965,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7205,(R u1 Z45 1)⟩,⟨Z787,Z4331,Z787,Z787⟩,⟨(R u93 Z1487 93),Z5266,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6432,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨Z247,Z3540,(R Z7409 u80 80),Z247⟩,⟨Z1024,(R (R Z4759 u8 8) u72 72),Z1024,Z1024⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5593,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6674,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z491,Z3767,Z7535,Z491⟩,⟨Z1200,(R (R Z4852 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1854,Z6010,Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z6839,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4022 u8 8) u72 72),(R Z7747 u64 64),(R u44 Z574 44)⟩,⟨Z1384,Z5022,Z1384,Z1384⟩,⟨(R (R Z2078 u72 72) u103 103),Z6224,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2953,Z7022,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,Z7255,(R u1 Z99 1)⟩,⟨Z905,Z4506,Z905,Z905⟩,⟨(R u29 Z1503 29),Z5343,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z6516,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3613,(R Z7445 u80 80),(R Z294 u72 72)⟩,⟨(R u93 Z1070 93),(R (R Z4782 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1750,Z5656,Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z6725,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z509,Z3868,(R Z7565 u64 64),Z509⟩,⟨(R u93 Z1286 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1924,Z6068,Z1924,Z1924⟩,⟨(R u120 Z2771 120),(R Z6873 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4054,Z7803,(R (R Z613 u80 80) u108 108)⟩,⟨Z1410,Z5081,Z1410,Z1410⟩,⟨(R u44 Z2152 44),Z6286,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2995 u124 124),(R Z7071 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3418,Z7307,Z139⟩,⟨Z957,Z4599,Z957,Z957⟩,⟨(R u93 Z1536 93),Z5388,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),Z6562,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3649,(R Z7474 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1119 u24 24),(R (R Z4803 u8 8) u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1801,Z5768,Z1801,Z1801⟩,⟨(R u113 Z2558 113),Z6774,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z537,(R (R Z3975 u8 8) u72 72),Z7625,Z537⟩,⟨Z1335,Z4937,Z1335,Z1335⟩,⟨Z1961,Z6126,Z1961,Z1961⟩,⟨(R u120 Z2867 120),Z6922,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z684,Z4115,Z7843,Z684⟩,⟨(R u60 Z1426 60),Z5196,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2193 44),(R Z6344 u80 80),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3049 u124 124),(R Z7094 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39460 ok39460)
